package sysbufferedorderpaths

// A program with more ways to a function than the search of issue #1348
// follows (maxSysPaths): f0 calls f1 two times, and so on.

// Main has a channel with a buffer, so it is an error.
//
//lean:system
func Main() {
	ch := make(chan int, 1)
	f0()
	ch <- 1
	<-ch
}

// NoBuffer has no such channel, so the number of ways does not matter: it has
// no error.
//
//lean:system
func NoBuffer() {
	f0()
}

func f0() {
	f1()
	f1()
}

func f1() {
	f2()
	f2()
}

func f2() {
	f3()
	f3()
}

func f3() {
	f4()
	f4()
}

func f4() {
	f5()
	f5()
}

func f5() {
	f6()
	f6()
}

func f6() {
	f7()
	f7()
}

func f7() {
	f8()
	f8()
}

func f8() {
	f9()
	f9()
}

func f9() {
	f10()
	f10()
}

func f10() {
	f11()
	f11()
}

func f11() {
	f12()
	f12()
}

func f12() {
	f13()
	f13()
}

func f13() {
	f14()
	f14()
}

func f14() {
}
