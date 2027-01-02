package translate

import (
	"strings"
	"testing"
)

func TestNetipValueBoundaries(t *testing.T) {
	files := map[string][]byte{
		"errortext.go": []byte(`package p
import "net/netip"
func Text(s string) string {
	_, err := netip.ParseAddr(s)
	if err != nil { return err.Error() }
	return ""
}
`),
		"errorreturn.go": []byte(`package p
import "net/netip"
func Return(s string) (netip.Addr, error) { return netip.ParseAddr(s) }
`),
		"namedreturn.go": []byte(`package p
import "net/netip"
func NamedReturn(s string) (addr netip.Addr, err error) {
	addr, err = netip.ParseAddr(s)
	return
}
`),
		"capturedreturn.go": []byte(`package p
import "net/netip"
func CapturedReturn(s string) (err error) {
	func() { _, err = netip.ParseAddr(s) }()
	return
}
`),
		"literalreturn.go": []byte(`package p
import "net/netip"
func LiteralReturn(s string) error {
	return func() (err error) { _, err = netip.ParseAddr(s); return }()
}
`),
		"packageerror.go": []byte(`package p
import "net/netip"
var saved error
func Save(s string) { _, saved = netip.ParseAddr(s) }
`),
		"erroraddress.go": []byte(`package p
import "net/netip"
func Address(s string) *error {
	var err error
	_, err = netip.ParseAddr(s)
	return &err
}
`),
		"parsevalue.go": []byte(`package p
import "net/netip"
func ParseValue(s string) bool {
	f := netip.ParseAddr
	_, err := f(s)
	return err == nil
}
`),
		"pointer.go": []byte(`package p
import "net/netip"
func Pointer(ip *netip.Addr) bool { return ip.IsValid() }
`),
		"reflection.go": []byte(`package p
import ("net/netip"; "reflect")
func Reflection(ip netip.Addr) reflect.Kind { return reflect.ValueOf(ip).Kind() }
`),
		"any.go": []byte(`package p
import "net/netip"
func Any(ip any) bool { _, ok := ip.(netip.Addr); return ok }
`),
	}
	_, err := Sources(files, Options{})
	if err == nil {
		t.Fatal("expected boundary diagnostics")
	}
	for file := range files {
		if !strings.Contains(err.Error(), file+":") {
			t.Errorf("missing rejection of %s:\n%v", file, err)
		}
	}
	for _, file := range []string{"namedreturn.go", "capturedreturn.go", "packageerror.go", "erroraddress.go"} {
		var diagnosed bool
		for _, line := range strings.Split(err.Error(), "\n") {
			diagnosed = diagnosed || (strings.Contains(line, file+":") && strings.Contains(line, "the error from netip.ParseAddr"))
		}
		if !diagnosed {
			t.Errorf("missing ParseAddr observation diagnostic for %s:\n%v", file, err)
		}
	}
}

func TestNetipValueLookalike(t *testing.T) {
	res, err := Sources(map[string][]byte{"netip.go": []byte(`package netip
type Addr struct{ Valid bool }
func (a Addr) IsValid() bool { return a.Valid }
func ParseAddr(_ string) Addr { return Addr{Valid: true} }
func Check() bool { return ParseAddr("").IsValid() }
`)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(res.Gen, "Std.netip") || !strings.Contains(res.Gen, "Addr.IsValid") {
		t.Fatalf("wanted local calls:\n%s", res.Gen)
	}
}
