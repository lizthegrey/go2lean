// Package anyforms puts a value of each kind of type in an any and takes it out
// again: TestAnyForms compares the model with Go (issue #1618).
package anyforms

type Kind int

type Code int

type Tags []string

type Grid [2]int

type Inner struct {
	K Kind
	F float64
}

type Box struct {
	Name  string
	Inner Inner
	Tags  Tags
	Kinds []Kind
	Next  *Num
	Err   error
	Grid  Grid
}

// Twin has the fields of Inner, and another name.
type Twin struct {
	K Kind
	F float64
}

type Num struct{ N int }

type Named interface{ Name() string }

func (t Twin) Name() string { return "twin" }

func (n Num) Name() string { return "num" }

// Is tells which type an any has.
func Is(x any) string {
	switch x.(type) {
	case nil:
		return "nil"
	case int:
		return "int"
	case Kind:
		return "Kind"
	case Code:
		return "Code"
	case Tags:
		return "Tags"
	case Inner:
		return "Inner"
	case Twin:
		return "Twin"
	case Box:
		return "Box"
	case error:
		return "error"
	}
	return "other"
}

// All gives the types of values that have the same Lean type, or the same fields.
//
//lean:ensures true
func All(n int, s string) (string, string, string, string, string) {
	return Is(n) + Is(Kind(n)), Is(Code(n)), Is(Inner{K: 1}) + Is(Twin{K: 1}), Is(Tags{s}), Is(Num{n}) + Is(s)
}

// NotInt gives false: a Kind is not an int, and an int is not a Kind.
//
//lean:ensures true
func NotInt(n int) (int, bool, bool) {
	var x any = Kind(n)
	v, ok := x.(int)
	var y any = n
	_, ok2 := y.(Kind)
	return v, ok, ok2
}

// Round gives the fields back.
//
//lean:ensures true
func Round(b, n int, s string) (string, int, bool, int, string, int, bool, int) {
	box := Box{Name: s, Inner: Inner{Kind(b), 1.5}, Tags: Tags{s, "x"}, Kinds: []Kind{1, Kind(n)}, Next: &Num{n}, Grid: Grid{b, n}}
	var x any = box
	y := x.(Box)
	return y.Name, int(y.Inner.K), y.Inner.F == 1.5, len(y.Tags), y.Tags[0], int(y.Kinds[1]), y.Err == nil, y.Grid[1]
}

// Ptr reads through a pointer in a field.
//
//lean:ensures true
func Ptr(n int) int {
	var x any = Box{Next: &Num{n}}
	y := x.(Box)
	return y.Next.N
}

// Empty has the zero values: a nil pointer, nil slices, and an array with elements.
//
//lean:ensures true
func Empty() (bool, int, int, int) {
	var x any = Box{}
	y := x.(Box)
	return y.Next == nil, len(y.Tags), len(y.Kinds), y.Grid[0] + len(y.Grid)
}

// Must panics if the type is another one.
//
//lean:ensures true
func Must(k bool, n int) int {
	var x any = n
	if k {
		x = Kind(n)
	}
	return int(x.(Kind))
}

// HasName finds the types of the package that have the method.
//
//lean:ensures true
func HasName(n int) (bool, bool, bool, bool) {
	var a, b, c, d any = Twin{K: Kind(n)}, Num{n}, Code(n), Inner{}
	_, w := a.(Named)
	_, x := b.(Named)
	_, y := c.(Named)
	_, z := d.(Named)
	return w, x, y, z
}

// List has values of many types.
//
//lean:ensures true
func List(n int, i uint8) string {
	xs := []any{n, Kind(n), Code(n), nil, Num{n}, Twin{}}
	return Is(xs[int(i)%len(xs)])
}

// Param takes each type.
//
//lean:ensures true
func Param(x any) string { return Is(x) }
