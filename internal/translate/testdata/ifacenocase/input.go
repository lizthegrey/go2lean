// Package ifacenocase has functions that are left out of the model, as they use a
// channel. Each one gives its interface a value that the sum type has no case for, so
// the contract of a function that takes the interface can be false (issue #1768).
package ifacenocase

import (
	"errors"
	"reflect"
)

type K struct{}

func (K) Do() int { return 1 }

type L []int

func (l L) Do() int { return 2 }

type P struct{ n int }

func (p *P) Do() int { return 2 }

type G[T any] struct{ x T }

func (g G[T]) Do() int { return 2 }

func wait() {
	c := make(chan int, 1)
	c <- 1
	<-c
}

func two() (L, int) { return L{1}, 1 }

type ISlice interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FSlice(d ISlice) int { return d.Do() }

func Slice() int {
	wait()
	return FSlice(L{1})
}

type IPointer interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FPointer(d IPointer) int { return d.Do() }

func Pointer() int {
	wait()
	return FPointer(&P{})
}

type IGeneric interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FGeneric(d IGeneric) int { return d.Do() }

func Generic() int {
	wait()
	return FGeneric(G[int]{})
}

type IPointerCase interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FPointerCase(d IPointerCase) int { return d.Do() }

func PointerCase() int {
	wait()
	return FPointerCase(&K{})
}

type ILocal interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FLocal(d ILocal) int { return d.Do() }

func Local() int {
	wait()
	return FLocal(struct{ K }{})
}

type IAssert interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FAssert(d IAssert) int { return d.Do() }

func Assert() int {
	wait()
	x := any(L{1})
	return FAssert(x.(IAssert))
}

type ISwitch interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FSwitch(d ISwitch) int { return d.Do() }

func Switch() int {
	wait()
	switch y := any(L{1}).(type) {
	case ISwitch:
		return FSwitch(y)
	}
	return 0
}

type IVar interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FVar(d IVar) int { return d.Do() }

func Var() int {
	wait()
	var d IVar = L{1}
	return FVar(d)
}

type IAssign interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FAssign(d IAssign) int { return d.Do() }

func Assign() int {
	wait()
	var d IAssign
	d = L{1}
	return FAssign(d)
}

type ITuple interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FTuple(d ITuple) int { return d.Do() }

func Tuple() int {
	wait()
	var d ITuple
	d, _ = two()
	return FTuple(d)
}

type IElem interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FElem(d IElem) int { return d.Do() }

func Elem() int {
	wait()
	ds := []IElem{L{1}}
	return FElem(ds[0])
}

type IAppend interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FAppend(d IAppend) int { return d.Do() }

func Append() int {
	wait()
	var ds []IAppend
	ds = append(ds, L{1})
	return FAppend(ds[0])
}

type IValue interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FValue(d IValue) int { return d.Do() }

func Value() int {
	wait()
	ds := map[int]IValue{1: L{1}}
	return FValue(ds[1])
}

type IKey interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FKey(d IKey) int { return d.Do() }

func Key() int {
	wait()
	for d := range map[IKey]int{&P{}: 1} {
		return FKey(d)
	}
	return 0
}

type IIndex interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FIndex(d IIndex) int { return d.Do() }

func Index() int {
	wait()
	ds := map[IIndex]int{}
	ds[&P{}] = 1
	for d := range ds {
		return FIndex(d)
	}
	return 0
}

type ISend interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FSend(d ISend) int { return d.Do() }

func Send() int {
	wait()
	c := make(chan ISend, 1)
	c <- L{1}
	return FSend(<-c)
}

type IRange interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FRange(d IRange) int { return d.Do() }

func Range() int {
	wait()
	var d IRange
	for _, d = range []L{{1}} {
	}
	return FRange(d)
}

type ILiteral interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FLiteral(d ILiteral) int { return d.Do() }

func Literal() int {
	wait()
	f := func() ILiteral { return L{1} }
	return FLiteral(f())
}

type IField interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FField(d IField) int { return d.Do() }

func Field() int {
	wait()
	s := struct{ d IField }{d: L{1}}
	return FField(s.d)
}

type IOrder interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FOrder(d IOrder) int { return d.Do() }

func Order() int {
	wait()
	s := struct {
		n int
		d IOrder
	}{1, L{1}}
	return FOrder(s.d)
}

type IVariadic interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FVariadic(d IVariadic) int { return d.Do() }

func Variadic() int {
	wait()
	f := func(ds ...IVariadic) int { return FVariadic(ds[0]) }
	return f(L{1}, L{2})
}

type IConvert interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FConvert(d IConvert) int { return d.Do() }

func Convert() int {
	wait()
	d := IConvert(L{1})
	return FConvert(d)
}

type IDeferred interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FDeferred(d IDeferred) int { return d.Do() }

func Deferred() int {
	wait()
	defer FDeferred(L{1})
	return 1
}

type INamed interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FNamed(d INamed) int { return d.Do() }

func Named() int {
	wait()
	type local struct{ K }
	return FNamed(local{})
}

// A value of another interface, which gets such a value, and of a type parameter.
type IOther interface{ Do() int }

type IFrom interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FFrom(d IFrom) int { return d.Do() }

func From() int {
	wait()
	var d IOther = L{1}
	return FFrom(d)
}

type IParam interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FParam(d IParam) int { return d.Do() }

func Param[T IParam](x T) int {
	wait()
	return FParam(x)
}

// A package-level variable, and a //lean:trusted function.
type ITable interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FTable(d ITable) int { return d.Do() }

var table = map[string]ITable{"a": &P{}}

func Table() int {
	wait()
	return FTable(table["a"])
}

type ITrusted interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FTrusted(d ITrusted) int { return d.Do() }

//lean:trusted
//lean:ensures result >= 0
func Trusted() int { return FTrusted(L{1}) }

// The conversion is in generic code, and the interface is the type argument.
func to[T any](x any) T { return x.(T) }

func through[P any](x any) P { return to[P](x) }

func store[T any](p *T, x any) {
	switch x := x.(type) {
	case T:
		*p = x
	}
}

type box[T any] struct{ x any }

func newBox[T any](x any) *box[T] { return &box[T]{x} }

func (b *box[E]) get() E { return b.x.(E) }

func find[T any](err error) T {
	var d T
	errors.As(err, &d)
	return d
}

func (l L) Error() string { return "" }

type IArg interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FArg(d IArg) int { return d.Do() }

func Arg() int {
	wait()
	return FArg(to[IArg](L{1}))
}

type IArgFar interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FArgFar(d IArgFar) int { return d.Do() }

func ArgFar() int {
	wait()
	return FArgFar(through[IArgFar](L{1}))
}

type IArgStore interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FArgStore(d IArgStore) int { return d.Do() }

func ArgStore() int {
	wait()
	var d IArgStore
	store(&d, L{1})
	return FArgStore(d)
}

type IArgBox interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FArgBox(d IArgBox) int { return d.Do() }

func ArgBox() int {
	wait()
	return FArgBox(newBox[IArgBox](L{1}).get())
}

type IArgFind interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FArgFind(d IArgFind) int { return d.Do() }

func ArgFind() int {
	wait()
	return FArgFind(find[IArgFind](L{1}))
}

// The library writes the interface through a pointer.
type IAs interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FAs(d IAs) int { return d.Do() }

func As() int {
	wait()
	var d IAs
	errors.As(error(L{1}), &d)
	return FAs(d)
}

type IReflect interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FReflect(d IReflect) int { return d.Do() }

func Reflect() int {
	wait()
	var d IReflect
	reflect.ValueOf(&d).Elem().Set(reflect.ValueOf(L{1}))
	return FReflect(d)
}

// A pointer to the interface with a name, and in generic code.
type ptrNamed *INamedPtr

type INamedPtr interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FNamedPtr(d INamedPtr) int { return d.Do() }

func NamedPtr() int {
	wait()
	var d INamedPtr
	errors.As(error(L{1}), ptrNamed(&d))
	return FNamedPtr(d)
}

func as[P any](p P) { errors.As(error(L{1}), p) }

func asNew[T any]() T {
	var d T
	as(&d)
	return d
}

type IBoxedPtr interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FBoxedPtr(d IBoxedPtr) int { return d.Do() }

func BoxedPtr() int {
	wait()
	var d IBoxedPtr
	as(&d)
	return FBoxedPtr(d)
}

type IBoxedNew interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FBoxedNew(d IBoxedNew) int { return d.Do() }

func BoxedNew() int {
	wait()
	return FBoxedNew(asNew[IBoxedNew]())
}

func asCore[P ~*ICorePtr](p P) { errors.As(error(L{1}), p) }

type ICorePtr interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FCorePtr(d ICorePtr) int { return d.Do() }

func CorePtr() int {
	wait()
	var d ICorePtr
	asCore(&d)
	return FCorePtr(d)
}

// Type parameters whose constraint says what they are.
func coreSlice[S ~[]ICoreSlice]() S { return S{L{1}} }

type ICoreSlice interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FCoreSlice(d ICoreSlice) int { return d.Do() }

func CoreSlice() int {
	wait()
	return FCoreSlice(coreSlice[[]ICoreSlice]()[0])
}

func coreMap[M ~map[int]ICoreMap]() M { return M{1: L{1}} }

type ICoreMap interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FCoreMap(d ICoreMap) int { return d.Do() }

func CoreMap() int {
	wait()
	return FCoreMap(coreMap[map[int]ICoreMap]()[1])
}

func coreKey[M ~map[ICoreKey]int]() M { return M{&P{}: 1} }

type ICoreKey interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FCoreKey(d ICoreKey) int { return d.Do() }

func CoreKey() int {
	wait()
	for d := range coreKey[map[ICoreKey]int]() {
		return FCoreKey(d)
	}
	return 0
}

func coreIndex[M ~map[ICoreIndex]int](m M) { m[&P{}] = 1 }

type ICoreIndex interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FCoreIndex(d ICoreIndex) int { return d.Do() }

func CoreIndex() int {
	wait()
	m := map[ICoreIndex]int{}
	coreIndex(m)
	for d := range m {
		return FCoreIndex(d)
	}
	return 0
}

func coreRange[S ~[]L](s S) ICoreRange {
	var d ICoreRange
	for _, d = range s {
	}
	return d
}

type ICoreRange interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FCoreRange(d ICoreRange) int { return d.Do() }

func CoreRange() int {
	wait()
	return FCoreRange(coreRange([]L{{1}}))
}

func coreStruct[S ~struct{ X ICoreStruct }]() S { return S{X: L{1}} }

type ICoreStruct interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FCoreStruct(d ICoreStruct) int { return d.Do() }

func CoreStruct() int {
	wait()
	return FCoreStruct(struct{ X ICoreStruct }(coreStruct[struct{ X ICoreStruct }]()).X)
}

// The pointer goes through two generic functions.
func asFar[Q any](q Q) { as(q) }

type IBoxedFar interface{ Do() int }

//lean:requires d != nil
//lean:ensures result == 1
func FBoxedFar(d IBoxedFar) int { return d.Do() }

func BoxedFar() int {
	wait()
	var d IBoxedFar
	asFar(&d)
	return FBoxedFar(d)
}
