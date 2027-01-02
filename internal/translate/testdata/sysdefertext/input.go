package sysdefertext

import "fmt"

//lean:system
func SnapshotOK() {
	d := []string{"a", "b"}
	defer fmt.Errorf("%s", fmt.Sprint(d))
	go func() { d[1] = "x" }()
}
