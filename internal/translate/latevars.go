package translate

import (
	"go/ast"
	"go/types"
	"strings"
)

// Package-level variables with a value of an error type of the package (issue #1767):
//
//	var ErrV error = VE{1}
//
// The definition of such a variable uses the ErrType instance of VE, which uses the Error and
// Unwrap methods of VE. So it comes after the instance and not with the other variables. The
// Error and Unwrap methods, with the functions that they call, come before every other
// function (order), so each other function can use the variable. One of these methods cannot,
// and neither can an init function or a variable that changes: that is an error.

// lateVars are the variables that wait for an instance.
type lateVars struct {
	t    *translator
	wait []lateVar
	// needs gives the error types that each variable that has waited needs.
	needs map[types.Object]map[*types.TypeName]bool
}

type lateVar struct {
	vs    *ast.ValueSpec
	text  string
	needs map[*types.TypeName]bool
}

// makesError tells if text, a part of the model, makes an error of a value with an ErrType.
func makesError(text string) bool {
	return strings.Contains(text, "toErr") || strings.Contains(text, ".errType")
}

// needed gives the error types whose instance n, with the Lean text text, needs: the ones of
// its values, if the text makes an error, and the ones of the variables that wait.
func (l *lateVars) needed(n ast.Node, text string, pending map[*types.TypeName][]*types.Func) map[*types.TypeName]bool {
	out := map[*types.TypeName]bool{}
	makes := makesError(text)
	ast.Inspect(n, func(n ast.Node) bool {
		e, ok := n.(ast.Expr)
		if !ok {
			return true
		}
		if id, ok := e.(*ast.Ident); ok {
			for tn := range l.needs[l.t.info.Uses[id]] {
				out[tn] = true
			}
		}
		ty := l.t.info.TypeOf(e)
		if !makes || ty == nil {
			return true
		}
		if p, ok := types.Unalias(ty).(*types.Pointer); ok {
			ty = p.Elem()
		}
		if tn := l.t.errTypeOf(ty); tn != nil {
			if _, ok := pending[tn]; ok {
				out[tn] = true
			}
		}
		return true
	})
	return out
}

// add tells if the variables of vs, with the definitions text, wait for an instance.
func (l *lateVars) add(vs *ast.ValueSpec, text string, pending map[*types.TypeName][]*types.Func) bool {
	needs := l.needed(vs, text, pending)
	if len(needs) == 0 {
		return false
	}
	for _, n := range vs.Names {
		l.needs[l.t.info.Defs[n]] = needs
	}
	l.wait = append(l.wait, lateVar{vs, text, needs})
	return true
}

// ready gives the definitions of the variables whose instances are all written, in the order
// of the variables.
func (l *lateVars) ready(pending map[*types.TypeName][]*types.Func) string {
	var b strings.Builder
	var wait []lateVar
	for _, v := range l.wait {
		left := false
		for tn := range v.needs {
			_, p := pending[tn]
			left = left || p
		}
		if left {
			wait = append(wait, v)
			continue
		}
		b.WriteString("\n")
		b.WriteString(v.text)
	}
	l.wait = wait
	return b.String()
}

// names gives a variable that waits and that text, a part of the model, can name, or "".
func (l *lateVars) names(text string) string {
	for _, v := range l.wait {
		for _, n := range v.vs.Names {
			if (&leanDef{text: []string{text}}).names(leanName(n.Name)) {
				return n.Name
			}
		}
	}
	return ""
}

const lateVarWhat = "a package-level variable with a value of an error type of the package, where the model needs the variable before the Error and Unwrap methods of the type"

// reject records the error for at, which needs the variable v, or a value of an error type,
// too early.
func (l *lateVars) reject(at ast.Node, what string) {
	l.t.unsupportedFix(at, lateVarWhat, what+" before the Error and Unwrap methods of the error type: the model has the methods first, then the variables with a value of the type",
		"Do not use the variable in the Error and Unwrap methods, in the functions that they call, in an init function or in a //lean:def, and do not change it")
}

// check rejects fd, whose definition is text, if it uses a variable that still waits: then fd
// is an Error or Unwrap method, or such a method calls it.
func (l *lateVars) check(fd *ast.FuncDecl, text string) {
	if v := l.names(text); v != "" {
		l.reject(fd, "the use of the variable "+v+", which has a value of an error type,")
	}
}

// checkEarly rejects an init function, a variable that changes and a //lean:def that need an
// instance: text has their definitions, which come before the functions.
func (l *lateVars) checkEarly(inits []*ast.FuncDecl, text string, pending map[*types.TypeName][]*types.Func) {
	if name := l.names(text); name != "" {
		for _, v := range l.wait {
			for _, n := range v.vs.Names {
				if n.Name == name {
					l.reject(n, "the use of the variable "+name+" in an init function, a variable that changes or a //lean:def,")
				}
			}
		}
	}
	for _, vs := range l.t.initSpecs {
		if len(l.needed(vs, text, pending)) > 0 {
			l.reject(vs, "the variable "+vs.Names[0].Name+", which changes, with a value of an error type of the package")
		}
	}
	for _, fd := range inits {
		if !l.t.scope.dropped[l.t.info.Defs[fd.Name]] && len(l.needed(fd, text, pending)) > 0 {
			l.reject(fd, "an init function with a value of an error type of the package")
		}
	}
}

// checkLeft rejects the variables that still wait after all functions: a method of their type
// is not in the model. If nothing that the model needs uses one, it is left out.
func (l *lateVars) checkLeft() {
	for _, v := range l.wait {
		l.t.report(l.t.objOf(v.vs), v.vs, "a package-level variable with a value of an error type whose Error or Unwrap method is not in the model")
	}
}
