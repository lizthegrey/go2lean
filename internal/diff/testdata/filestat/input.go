// Package filestat has concurrent programs that ask the disk about files (#928). The end
// of a name is what the program does.
package filestat

import (
	"io/fs"
	"os"
	"path/filepath"
)

const (
	gone = "/go2lean-has-no-such-file"
	dir  = "/"
)

// kind gives 0 for an error, 1 for a file and 2 for a directory.
func kind(path string) int {
	info, err := os.Stat(path)
	if err != nil {
		return 0
	}
	if info.IsDir() {
		return 2
	}
	return 1
}

//lean:system
func KindOK() {
	done := make(chan int)
	go func() { done <- kind(gone) }()
	a := kind(dir)
	b := <-done
	c := kind(filepath.Join(dir, "go2lean-has-no-such-file"))
	_, _, _ = a, b, c
}

// NilPanic does not look at the error.
//
//lean:system
func NilPanic() {
	info, _ := os.Stat(gone)
	d := info.IsDir()
	_ = d
}

// ErrPanic can panic: the disk can have no such file.
//
//lean:system
func ErrPanic() {
	if _, err := os.Lstat(gone); err != nil {
		panic(err)
	}
}

// SameOK: one value gives one answer, and each of the two results is nil exactly when the
// other one is not.
//
//lean:system
func SameOK() {
	info, err := os.Stat(dir)
	if (info == nil) == (err == nil) {
		panic("both or none")
	}
	if info != nil && info.IsDir() != info.IsDir() {
		panic("two answers")
	}
	var none os.FileInfo
	if none != nil {
		panic("not nil")
	}
}

type file struct {
	path string
	info fs.FileInfo
}

func (f *file) look() {
	info, err := os.Stat(f.path)
	if err == nil {
		f.info = info
	}
}

func isDir(info fs.FileInfo) bool { return info != nil && info.IsDir() }

// PassOK gives a value to a field, a function, a channel and a slice.
//
//lean:system
func PassOK() {
	f := &file{path: dir}
	infos := make(chan fs.FileInfo, 2)
	done := make(chan int)
	go func() {
		f.look()
		infos <- f.info
		infos <- nil
		close(done)
	}()
	<-done
	a := <-infos
	b := <-infos
	list := []os.FileInfo{a, b}
	n := 0
	for _, info := range list {
		if isDir(info) {
			n++
		}
	}
	_ = n
}

// InfoRace writes the field with no lock.
//
//lean:system
func InfoRace() {
	f := &file{path: dir}
	done := make(chan int)
	go func() {
		f.look()
		done <- 0
	}()
	d := isDir(f.info)
	<-done
	_ = d
}

// PathRace reads the path with no lock.
//
//lean:system
func PathRace() {
	f := &file{path: dir}
	done := make(chan int)
	go func() {
		f.path = gone
		done <- 0
	}()
	_, err := os.Stat(f.path)
	<-done
	ok := err == nil
	_ = ok
}

// PathPanic has no such path.
//
//lean:system
func PathPanic() {
	paths := []string{dir}
	n := len(paths)
	_, err := os.Stat(paths[n])
	ok := err == nil
	_ = ok
}
