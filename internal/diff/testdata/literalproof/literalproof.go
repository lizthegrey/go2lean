// Package literalproof has contracts about the elements of slice literals. Each has the default
// proof, and the false ones, whose names start with Bad, do not.
package literalproof

type M struct{ k int }
type P struct{ k int }

type Node struct {
	kids []*M
	sub  []P
	k    int
}

//lean:ensures len(result.kids) == 2 && result.kids[1].k == 0 && result.kids[0].k == a
func Make(a int) Node { return Node{kids: []*M{&M{k: a}, &M{}}, k: a} }

//lean:ensures result[1].k == 0 && result[0].k == a
func Make2(a int) []M { return []M{M{k: a}, M{}} }

//lean:ensures len(result.sub) == 3 && result.sub[2].k == 7
func Make3(a int) Node { return Node{sub: []P{{}, {k: a}, {k: 7}}} }

//lean:ensures result == b
func Second(a, b int) int { xs := []int{a, b}; return xs[1] }

//lean:requires 0 <= i && i < 2
//lean:ensures result == a || result == b
func Pick(a, b, i int) int { xs := []int{a, b}; return xs[i] }

//lean:ensures result == "b"
func Str() string { xs := []string{"a", "b"}; return xs[1] }

//lean:ensures result[0] == a && result[1] == 9 && len(result) == 2
func Set(a int) []int { xs := []int{a, a}; xs[1] = 9; return xs }

//lean:ensures len(result) == 3 && result[2] == c && result[0] == 1
func App(c int) []int { return append([]int{1, 2}, c) }

//lean:ensures result == 6
func Sum() int { s := 0; xs := []int{1, 2, 3}; return s + xs[0] + xs[1] + xs[2] }

//lean:ensures result[1][0] == 3
func Nest() [][]int { return [][]int{{1}, {3}} }

//lean:ensures forall i int :: 0 <= i && i < len(result) ==> result[i] > 0
func All() []int { return []int{1, 2, 3} }

//lean:ensures result == a
func BadSecond(a, b int) int { xs := []int{a, b}; return xs[1] }

//lean:ensures len(result) == 3 && result[1] == c
func BadApp(c int) []int { return append([]int{1, 2}, c) }

//lean:ensures forall i int :: 0 <= i && i < len(result) ==> result[i] > 1
func BadAll() []int { return []int{1, 2, 3} }

//lean:ensures result[0] == a && result[1] == 9
func BadSet(a int) []int { xs := []int{a, a}; xs[0] = 9; return xs }

//lean:requires 0 <= i && i < 12
//lean:ensures result > 0 && result < 32
func Days(i int) int { d := []int{31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31}; return d[i] }

var days = [...]int{31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31}

//lean:requires 1 <= m && m <= 12
//lean:ensures result >= 28 && result <= 31
func Month(m int) int { return days[m-1] }

//lean:requires 1 <= m && m <= 12
//lean:ensures result >= 29 && result <= 31
func BadMonth(m int) int { return days[m-1] }

var names = []string{"zero", "one", "two"}

//lean:ensures result == "one"
func Name() string { return names[1] }

const hex = "0123456789abcdef"

type Tree struct {
	kids []*Tree
	k    int
}

//lean:ensures len(r.kids) == 3 && r.kids[2].k == 7
func Three() (r Tree) { return Tree{kids: []*Tree{&Tree{}, &Tree{k: 1}, &Tree{k: 7}}} }

//lean:heap
type H struct {
	xs []int
	k  int
}

//lean:ensures result.xs[1] == 5
func Heap() *H { return &H{xs: []int{4, 5}} }

//lean:ensures result.xs[1] == 4
func BadHeap() *H { return &H{xs: []int{4, 5}} }

//lean:requires h != nil
//lean:ensures len(h.xs) == 2 && h.xs[0] == a
func Put(h *H, a int) { h.xs = []int{a, 2} }

var big = [...]int{20, 27, 21, 28, 22, 29, 23, 30, 24, 31, 25, 32, 26, 20, 27, 21, 28, 22, 29, 23, 30, 24, 31, 25, 32, 26, 20, 27, 21, 28, 22, 29, 23, 30, 24, 31, 25, 32, 26, 20, 27, 21, 28, 22, 29, 23, 30, 24, 31, 25, 32, 26, 20, 27, 21, 28, 22, 29, 23, 30}

//lean:requires 0 <= i && i < 60
//lean:ensures result >= 20 && result < 33
func Big(i int) int { return big[i] }

// BadTwo has a case for each pair of elements, which is too many: the error is the one of
// go_verify, and not a timeout.
//
//lean:requires 0 <= i && i < 8 && 0 <= j && j < 8
//lean:ensures result >= 3
func BadTwo(i, j int) int { t := []int{1, 2, 3, 4, 5, 6, 7, 8}; return t[i] + t[j] }

// BadWrites is the same with two writes.
//
//lean:ensures result1 == a
func BadWrites(i, j, a, b uint8) (uint8, uint8) {
	t := []uint8{1, 2, 3, 4, 5, 6, 7, 8}
	t[i&7] = a
	t[j&7] = b
	return t[i&7], (a ^ b) ^ b
}
