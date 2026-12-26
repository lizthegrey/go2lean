package switchreject

// A case of a switch with a tag is the comparison tag == case, so a type that
// == does not have in the model is rejected in a case too (issue #1142). Each
// function is false in Go, or can be.

import (
	"bufio"
	"bytes"
	"errors"
	"io"
	"io/fs"
	"log"
	"os"
	"reflect"
	"regexp"
	"strings"
	"sync"
	"time"
)

type S struct{ N int }

func Pointer() bool {
	a, b := &S{1}, &S{1}
	switch a {
	case b:
		return true
	}
	return false
}

func Writer(a, b io.Writer) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Reader(a, b io.Reader) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Logger(a, b *log.Logger) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func MultiWriter(w io.Writer) bool {
	switch io.MultiWriter(w) {
	case w:
		return true
	}
	return false
}

func File(a, b *os.File) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Regexp(a, b *regexp.Regexp) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Buffer(a, b *bytes.Buffer) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Scanner(a, b *bufio.Scanner) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func StringsReader(a, b *strings.Reader) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Mutex(a, b *sync.Mutex) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Time(a, b time.Time) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func FileInfo(a, b fs.FileInfo) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Any(a, b any) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func AnyConstant(a any) bool {
	switch a {
	case 3:
		return true
	}
	return false
}

func Error(a, b error) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func NewError() bool {
	switch errors.New("a") {
	case errors.New("a"):
		return true
	}
	return false
}

type Shape interface{ Area() int }

func (s S) Area() int { return s.N }

func Interface(a, b Shape) bool {
	switch a {
	case b:
		return true
	}
	return false
}

type F struct{ X float64 }

func FloatField(a, b F) bool {
	switch a {
	case b:
		return true
	}
	return false
}

type P struct{ Next *S }

func PointerField(a, b P) bool {
	switch a {
	case b:
		return true
	}
	return false
}

type E struct{ Err error }

func ErrorField(a, b E) bool {
	switch a {
	case b:
		return true
	}
	return false
}

type T struct{ At time.Time }

func TimeField(a, b T) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Array(a, b [2]int) bool {
	switch a {
	case b:
		return true
	}
	return false
}

func Reflect(a, b reflect.Value) bool {
	switch a {
	case b:
		return true
	}
	return false
}

// The second expression of a case, and a later case.
func Second(a, b *S, n int) int {
	switch n {
	case 1:
		return 0
	}
	switch a {
	case a, b:
		return 1
	}
	return 2
}

func Nil(a *S) bool {
	switch a {
	case nil:
		return true
	}
	return false
}
