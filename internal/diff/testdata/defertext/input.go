package sysdefertext

import "fmt"

//lean:system
func SnapshotOK() {
	d := []string{"a", "b"}
	defer fmt.Errorf("%s", fmt.Sprint(d))
	go func() { d[1] = "x" }()
}

//lean:system
func ImmediateRace() {
	d := []string{"a", "b"}
	done := make(chan int)
	go func() { d[1] = "x"; done <- 1 }()
	defer fmt.Errorf("%s", d[1])
	<-done
}
