// Package sharepairsfirst has the functions whose results share memory before
// each function with a call: go2lean refuses them in each order of the
// declarations (issue #1020). In sharepairsreject they come last.
package sharepairsfirst

type twin interface{ Twin() ([]int, []int) }

type own struct{ n int }

func (o own) Twin() ([]int, []int) {
	s := make([]int, o.n)
	return s, s
}

// Two is the value of a variable of the package.
func Two(n int) ([]int, []int) {
	s := []int{n}
	return s, s
}

var twos = [1]func(int) ([]int, []int){Two}

// Apart is one too, but its results are two slices.
func Apart(n int) ([]int, []int) {
	return []int{n}, []int{n}
}

var aparts = [1]func(int) ([]int, []int){Apart}
