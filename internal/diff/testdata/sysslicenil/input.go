package sysslicenil

func findCycle(found bool) []string {
	if found {
		return []string{"a", "b", "a"}
	}
	return nil
}

func validate(found bool) bool {
	if cycle := findCycle(found); cycle != nil {
		return true
	}
	return false
}

//lean:system
func CycleOK() {
	if validate(false) || !validate(true) {
		panic(1)
	}
}

//lean:system
func EmptyOK() {
	var zero []int
	empty := []int{}
	made := make([]int, 0)
	if nil != zero || empty == nil || nil == (made) {
		panic(1)
	}
}

//lean:system
func HeaderRace() {
	s := make([]int, 0)
	done := make(chan int)
	go func() { s = []int{}; done <- 1 }()
	if s == nil {
		panic(1)
	}
	<-done
}

//lean:system
func NilRace() {
	var s []int
	done := make(chan int)
	go func() { s = []int{1}; done <- 1 }()
	_ = nil == s
	<-done
}

//lean:system
func NonNilPanic() {
	s := []int{}
	if s != nil {
		panic(1)
	}
}
