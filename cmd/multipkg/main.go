// Command multipkg measures how much of the code that crosses a package boundary
// go2lean has a model for: scripts/multipkg-count.sh runs it on the survey
// modules. For the module in the current directory it prints a line for each use
// of a declaration of another package of the module: position, kind, name, the
// verdict (ok, left-out or refused) and the reason.
//
// It fails if the translator says that a declaration is left out at the place of a
// use that CrossUses calls ok: then the count is wrong.
package main

import (
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// boundary tells if name, the name of an error of the translator, is a rule about
// a use of a declaration that the model of the other package has. The errors for a
// declaration that it does not have are not here: CrossUses gives those, for the use
// and not for its line.
func boundary(name string) bool {
	for _, s := range []string{
		"a cross-package heap ",
		"defer of a cross-package heap call",
		"a method of another package as a value",
		"a method or a function of another package as a value",
		"calls of methods of interfaces of other packages",
		"a package-level variable that another package of the module writes",
	} {
		if strings.HasPrefix(name, s) {
			return true
		}
	}
	return strings.HasPrefix(name, "a value ") && strings.HasSuffix(name, " of another package")
}

func main() {
	list := exec.Command("go", "list", "-f", "{{if .GoFiles}}{{.Dir}}{{end}}", "./...")
	list.Stderr = os.Stderr
	out, err := list.Output()
	if err != nil {
		fmt.Fprintln(os.Stderr, "multipkg: go list:", err)
		os.Exit(1)
	}
	wd, err := os.Getwd()
	if err != nil {
		fmt.Fprintln(os.Stderr, "multipkg:", err)
		os.Exit(1)
	}
	funcs := io.Discard
	if len(os.Args) == 3 && os.Args[1] == "-funcs" {
		f, err := os.Create(os.Args[2])
		if err != nil {
			fmt.Fprintln(os.Stderr, "multipkg:", err)
			os.Exit(1)
		}
		defer f.Close()
		funcs = f
	}
	failed := false
	session := translate.NewSession()
	for _, dir := range strings.Fields(string(out)) {
		if rel, err := filepath.Rel(wd, dir); err == nil {
			dir = rel
		}
		opts := translate.Options{All: true, Session: session}
		uses, err := translate.CrossUses(dir, opts)
		if err != nil {
			fmt.Fprintf(os.Stderr, "multipkg: %s: %v\n", dir, err)
			failed = true
			continue
		}
		if len(uses) == 0 {
			continue
		}
		res, err := translate.NeedsPackage(dir, opts)
		if err != nil {
			fmt.Fprintf(os.Stderr, "multipkg: %s: %v\n", dir, err)
			failed = true
			continue
		}
		fns, err := translate.CrossFuncs(dir, translate.Options{Session: session}, uses)
		if err != nil {
			fmt.Fprintf(os.Stderr, "multipkg: %s: %v\n", dir, err)
			failed = true
			continue
		}
		for _, f := range fns {
			verdict := "in-model"
			if !f.InModel {
				verdict = "no"
				if f.Lost > 0 {
					verdict = "no-lost" // and a declaration that it uses has no model
				}
			}
			fmt.Fprintf(funcs, "%s\t%s\t%d\t%d\t%s\t%s\n", dir, f.Name, f.Uses, f.Lost, verdict, strings.ReplaceAll(f.Why, "\t", " "))
		}
		refused, leftOut := map[string]string{}, map[string]bool{}
		at := func(file string, l, c int) string { return fmt.Sprintf("%s:%d:%d", filepath.Base(file), l, c) }
		line := func(file string, n int) string { return fmt.Sprintf("%s:%d", filepath.Base(file), n) }
		for _, e := range res.Errors {
			if e.Name == "a type or a function that the model of another package leaves out" || e.Name == "a variable of another package that is not a constant of its model" {
				leftOut[at(e.Pos.Filename, e.Pos.Line, e.Pos.Column)] = true
			}
			if boundary(e.Name) {
				refused[line(e.Pos.Filename, e.Pos.Line)] = e.Name
			}
		}
		for _, u := range uses {
			verdict, why := "ok", ""
			if u.Why != "" {
				verdict, why = "left-out", u.Why
			} else if r := refused[line(u.Pos.Filename, u.Pos.Line)]; r != "" {
				verdict, why = "refused", r
			}
			if u.Why == "" && leftOut[at(u.Pos.Filename, u.Pos.Line, u.Pos.Column)] {
				fmt.Fprintf(os.Stderr, "multipkg: %s: %s is ok here, and left out for the translator\n", u.Pos, u.Name)
				failed = true
			}
			fmt.Printf("%s:%d:%d\t%s\t%s\t%s\t%s\n", u.Pos.Filename, u.Pos.Line, u.Pos.Column, u.Kind, u.Name, verdict, strings.ReplaceAll(why, "\t", " "))
		}
	}
	if failed {
		os.Exit(1)
	}
}
