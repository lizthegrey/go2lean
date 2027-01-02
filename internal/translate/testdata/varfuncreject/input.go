package varfuncreject

// A package-level variable cannot hold a function or a method of the package
// (issues #781, #917 and #1377), or a literal that uses the heap (issue #1132).

var n int

func Inc() int { n++; return n }

var Hook = Inc

//lean:ensures result == 2
func Twice() int { Hook(); return Hook() }

func each(x int) int { return x }

var inSlice = []func(int) int{each}

//lean:ensures true
func Slice() int { return inSlice[0](1) }

var inMap = map[string]func(int) int{"a": each}

//lean:ensures true
func Map() bool { return inMap["a"] == nil }

type T struct{ f func(int) int }

var inStruct = T{f: each}

//lean:ensures true
func Struct() int { return inStruct.f(1) }

type A struct{ n int }

func (a A) get() int { return a.n }

var a0 = A{2}

var method = a0.get

//lean:ensures true
func Method() int { return method() }

//lean:heap
type P struct{ n int }

var addr = func(p *P) *int { return &p.n }

//lean:may_panic
//lean:ensures true
func Addr(p *P) int { return *addr(p) }

var read = func(p *P) int { return p.n }

//lean:may_panic
//lean:ensures true
func Read(p *P) int { return read(p) }

// Of a type that is not in the heap.

type V struct{ n int }

var addrV = func(v *V) *int { return &v.n }

//lean:may_panic
//lean:ensures true
func AddrV(v *V) int { return *addrV(v) }
