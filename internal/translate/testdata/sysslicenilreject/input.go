package sysslicenilreject

//lean:system
func Mixed() {
	var s []int
	s = []int{}
	_ = s == nil
}

func maybe(b bool) []int {
	if b {
		return make([]int, 0)
	}
	return nil
}

//lean:system
func Result() {
	if s := maybe(true); nil != s {
		panic(1)
	}
}

//lean:system
func Alias() {
	a := []int{}
	b := a
	_ = b == nil
}

//lean:system
func Field() {
	var node struct{ Ports []int }
	_ = node.Ports != nil
}

//lean:system
func Capture() {
	var s []int
	go func() { s = make([]int, 0) }()
	_ = s != nil
}
