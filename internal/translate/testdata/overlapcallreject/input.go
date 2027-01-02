// Package overlapcallreject has calls that write one argument, where another
// argument has the same memory through a call or a literal (issue #1545).
package overlapcallreject

type T struct{ s []int }

type IDs []int

func id(a []int) []int { return a }

func part(a []int) []int { return a[0:] }

func second(a, b []int) []int { return b }

func same[E any](a []E) []E { return a }

func row(a [][]int) []int { return a[0] }

func idP(p *T) *T { return p }

func idM(m map[int]int) map[int]int { return m }

func (t T) get() []int { return t.s }

func set(a, b []int) int { a[0] = 5; return b[0] }

func setT(a []int, t T) int { a[0] = 5; return t.s[0] }

func setPT(a []int, t *T) int { a[0] = 5; return t.s[0] }

func setIDs(a []int, b IDs) int { a[0] = 5; return b[0] }

func setRow(a [][]int, b []int) int { a[0][0] = 5; return b[0] }

func setP(p, q *T) int { p.s = nil; return len(q.s) }

func setM(m, n map[int]int) int { m[1] = 5; return n[1] }

func setV(a []int, b ...[]int) int { a[0] = 5; return b[0][0] }

func (t *T) set(b []int) int { t.s[0] = 5; return b[0] }

func Call(a []int) int { return set(a, id(a)) }

func Nested(a []int) int { return set(a, id(id(a))) }

func Part(a []int) int { return set(a, part(a)) }

func PartOf(a []int) int { return set(a[1:], id(a)) }

func Second(a, b []int) int { return set(a, second(b, a)) }

func Generic(a []int) int { return set(a, same(a)) }

func Value(a []int) int { f := id; return set(a, f(a)) }

func Literal(a []int) int { return setT(a, T{s: id(a)}) }

func Pointer(a []int) int { return setPT(a, &T{s: id(a)}) }

func Conversion(a []int) int { return setIDs(a, IDs(a)) }

func Row(a [][]int) int { return setRow(a, row(a)) }

func PointerCall(p *T) int { return setP(p, idP(p)) }

func Map(m map[int]int) int { return setM(m, idM(m)) }

func Variadic(a []int) int { return setV(a, id(a)) }

func Method(t *T) int { return t.set(id(t.s)) }

func Getter(t *T) int { return t.set(t.get()) }
