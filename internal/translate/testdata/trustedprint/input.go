// Package trustedprint has trusted functions that print an address, which the model does not
// have, or that give the result of a write to the standard output (issue #1956). Those are
// inputs (GoIO). The ones below "Same" give the same for the same arguments (GoM).
package trustedprint

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"net/url"
	"os"
	"reflect"
	"time"
)

type N struct{ n int }

type Label struct{ s string }

func (l *Label) String() string { return "label" }

type Tagged struct{ p *N }

func (t Tagged) String() string { return "tagged" }

type Hidden struct{ u *Label }

type Shown struct{ U *Label }

type HiddenErr struct{ err error }

type ShownErr struct{ Err error }

type HiddenTime struct{ t time.Time }

type Ptr struct{ p *N }

// Refl prints what the reflect.Value holds.
//
//lean:trusted
//lean:ensures true
func Refl() string { x := 1; return fmt.Sprint(reflect.ValueOf(&x)) }

// Sharp prints the fields of the error, and not its text.
//
//lean:trusted
//lean:ensures true
func Sharp(err error) string { return fmt.Sprintf("%#v", err) }

//lean:trusted
//lean:ensures true
func Decimal(err error) string { return fmt.Sprintf("%s: %d", "a", err) }

// NoError prints %!w(trustedprint.Tagged={0x…}): a Tagged is not an error.
//
//lean:trusted
//lean:ensures true
func NoError(x Tagged) string { return fmt.Errorf("%w", x).Error() }

//lean:trusted
//lean:ensures true
func NoErrors(xs []*Label) error { return fmt.Errorf("%w", xs) }

//lean:trusted
//lean:ensures true
func AnyVerb(format string, err error) string { return fmt.Sprintf(format, err) }

//lean:trusted
//lean:ensures true
func SharpURL() string { return fmt.Sprintf("%#v", &url.URL{User: url.User("a")}) }

// HiddenField: fmt calls no method of a value in a field that is not exported.
//
//lean:trusted
//lean:ensures true
func HiddenField() string { return fmt.Sprint(Hidden{&Label{"a"}}) }

//lean:trusted
//lean:ensures true
func HiddenError(x HiddenErr) string { return fmt.Sprint(x) }

//lean:trusted
//lean:ensures true
func HiddenZone() string {
	return fmt.Sprint(HiddenTime{time.Unix(1, 0).In(time.FixedZone("a", 3))})
}

//lean:trusted
//lean:ensures true
func Files() string { return fmt.Sprint([]*os.File{os.NewFile(1, "a")}) }

func two() (int, []*N) { return 1, []*N{{1}} }

//lean:trusted
//lean:ensures true
func Results() string { return fmt.Sprintln(two()) }

//lean:trusted
//lean:ensures true
func AnyVerbMap(format string, m map[string]int) string { return fmt.Sprintf(format, m) }

// Inside prints &{0x…}.
//
//lean:trusted
//lean:ensures true
func Inside() string { return fmt.Sprint(&Ptr{&N{1}}) }

//lean:trusted
//lean:ensures true
func Number() string { x := 1; return fmt.Sprint(&x) }

// Show prints an address if x has a pointer in it.
//
//lean:trusted
//lean:ensures true
func Show(x any) string { return fmt.Sprint(x) }

// Same1 is false in Go: the two pointers differ. No proof can have it.
//
//lean:ensures true
func Same1() bool { return Show(Ptr{&N{1}}) == Show(Ptr{&N{1}}) }

// Same2 is false in Go too.
//
//lean:ensures true
func Same2() bool {
	return HiddenError(HiddenErr{errors.New("a")}) == HiddenError(HiddenErr{errors.New("a")})
}

// Printed gives the error of the print: another goroutine can close os.Stdout.
//
//lean:trusted
//lean:ensures true
func Printed() bool { _, err := fmt.Println("x"); return err == nil }

//lean:trusted
//lean:ensures true
func Flushed() bool {
	w := bufio.NewWriter(os.Stdout)
	w.WriteString("a")
	return w.Flush() == nil
}

//lean:trusted
//lean:ensures true
func Encoded() bool { return json.NewEncoder(os.Stderr).Encode(1) == nil }

// Same: the text of a method, and values with no address.

//lean:trusted
//lean:ensures true
func ShownField() string { return fmt.Sprint(Shown{&Label{"a"}}) }

//lean:trusted
//lean:ensures true
func Text(x ShownErr, errs []error, k int) string {
	return fmt.Sprintf("%d %v %+v %q %x %T", k, x, errs, x.Err, x.Err, x.Err)
}

//lean:trusted
//lean:ensures true
func Tag(x Tagged) string { return fmt.Errorf("%v %s", x, x).Error() }

// Around prints &{1}.
//
//lean:trusted
//lean:ensures true
func Around(k int) string { return fmt.Sprint(&N{k}) }

//lean:trusted
//lean:ensures true
func Wrapped(err error) error { return fmt.Errorf("a %d: %w", 1, err) }

//lean:trusted
//lean:ensures true
func Numbers(s string) string {
	x, _ := new(big.Int).SetString(s, 10)
	return fmt.Sprintf("%d %v", x, struct{ A, b int }{1, 2})
}

// Dropped does not use the results of the prints.
//
//lean:trusted
//lean:ensures true
func Dropped(k int) int {
	fmt.Println(&k)
	_, _ = fmt.Printf("%d", k)
	defer fmt.Print("y")
	return k + 1
}
