package sysclosure

//lean:system
func Run() {
	x := 1
	bump := func() { x++ }
	bump()
	x = 4
	bump()
	if x != 5 {
		panic(1)
	}
}
