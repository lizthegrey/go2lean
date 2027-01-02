// Package sysstatreject has the uses of os.Stat that stay errors in a concurrent program.
package sysstatreject

import (
	"fmt"
	"io/fs"
	"os"
	"time"
)

type fake struct{ n int }

func (f fake) Name() string       { return "" }
func (f fake) Size() int64        { return 0 }
func (f fake) Mode() fs.FileMode  { return 0 }
func (f fake) ModTime() time.Time { return time.Time{} }
func (f fake) IsDir() bool        { return f.n > 0 }
func (f fake) Sys() any           { return nil }

func isDir(info fs.FileInfo) bool { return info.IsDir() }

//lean:system
func Fake() {
	d := isDir(fake{1})
	_ = d
}

type pair struct {
	a fs.FileInfo
	n int
}

//lean:system
func Compare() {
	a, err := os.Stat("a")
	b, err2 := os.Stat("a")
	if err != nil || err2 != nil {
		return
	}
	same := a == b
	p, q := pair{a, 1}, pair{b, 1}
	equal := p == q
	switch a {
	case b:
		return
	case nil:
	}
	x, y := [1]fs.FileInfo{a}, [1]fs.FileInfo{b}
	_, _, _ = same, equal, x == y
}

//lean:system
//lean:always a == b
func Always() {
	a, _ := os.Stat("a")
	b := a
	_ = b
}

//lean:system
func Methods() {
	info, _ := os.Stat("a")
	n := info.Size()
	s := info.Name()
	f := info.IsDir
	fmt.Println(info)
	go info.IsDir()
	defer info.IsDir()
	_, _, _ = n, s, f
}

//lean:system
func Order() {
	info, _ := os.Stat("a")
	ch := make(chan bool)
	if info.IsDir() == <-ch {
		return
	}
	os.Stat("a")
}
