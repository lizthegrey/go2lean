package smallvaluesreject

import (
	"fmt"
	"strings"
	"unicode"
)

type raw []byte

func (raw) String() string { return "raw" }

type unit byte

func (unit) String() string { return "unit" }

func Int(n int) string { return string(n) }

func Uint32(n uint32) string { return string(n) }

func List(b []byte) error { return fmt.Errorf("%v", b) }

func Named(b raw) error { return fmt.Errorf("%s", b) }

func Elements(b []unit) error { return fmt.Errorf("%s", b) }

func Flag(b []byte) error { return fmt.Errorf("%-5s", b) }

func Other(s string) string { return strings.Map(unicode.SimpleFold, s) }
