package leanmatrix

import (
	"fmt"
	"math/rand/v2"
	"net/netip"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func TestNetipValues(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	res, err := translate.Sources(map[string][]byte{"netip.go": []byte(`package ipprobe
import ip "net/netip"

func Parse(s string) (string, bool, bool) {
	var err error
	addr, err := ip.ParseAddr(s)
	return addr.String(), err == nil, addr.IsValid()
}
func Unmap(s string) string {
	addr, _ := ip.ParseAddr(s)
	return addr.Unmap().String()
}
func Closure(s string) bool {
	parse := func() bool {
		var err error
		_, err = ip.ParseAddr(s)
		return err == nil
	}
	return parse()
}
func Zone(s, z string) string {
	addr, _ := ip.ParseAddr(s)
	return addr.WithZone(z).String()
}
func Contains(p, s string) bool {
	addr, _ := ip.ParseAddr(s)
	return ip.MustParsePrefix(p).Contains(addr)
}
func Accept(p ip.Prefix, s string) bool {
	addr, _ := ip.ParseAddr(s)
	return p.Contains(addr)
}
func Prefix(p string) ip.Prefix { return ip.MustParsePrefix(p) }
func FromSlice(s string) bool {
	addr, _ := ip.ParseAddr(s)
	prefixes := make([]ip.Prefix, 1)
	prefixes[0] = ip.MustParsePrefix("192.0.2.1/24")
	return prefixes[0].Contains(addr)
}
func Zero() (string, bool) {
	var addr ip.Addr
	return addr.String(), (ip.Prefix{}).Contains(ip.Addr{})
}
`)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var lean strings.Builder
	lean.WriteString(res.Gen)
	lean.WriteString(`
open Go2Lean

private def bytes (b : List UInt8) : GoString := GoString.ofBytes b
private def agreesParse (s : GoString) (out : List UInt8) (nilErr valid : Bool) : Bool :=
  match ipprobe.Parse s with
  | .ok (r, n, v) => (r.data.toList == out) && (n == nilErr) && (v == valid)
  | .error _ => false
private def agreesText (r : GoM GoString) (out : List UInt8) : Bool :=
  match r with
  | .ok v => v.data.toList == out
  | .error _ => false
private def agreesBool (r : GoM Bool) (out : Bool) : Bool :=
  match r with
  | .ok v => v == out
  | .error _ => false
private def panics (r : GoM Bool) : Bool :=
  match r with
  | .error (.panic _) => true
  | _ => false
#guard (match ipprobe.Zero with | .ok (s, false) => s.data.toList == "invalid IP".toUTF8.toList | _ => false)
`)
	leanList := func(s string) string {
		return strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ")
	}
	arg := func(s string) string { return "(bytes " + leanList(s) + ")" }
	native := netip.MustParseAddr("192.0.2.1")
	valid := netip.PrefixFrom(native, 24)
	invalid := netip.PrefixFrom(native, -1)
	fmt.Fprintf(&lean, "#guard (match ipprobe.Prefix %s with | .ok p => p.ip.text == %s | _ => false)\n",
		arg("192.0.2.1/24"), leanList(valid.Addr().String()))
	fmt.Fprintf(&lean, "#guard agreesBool (ipprobe.FromSlice %s) %t\n", arg(native.String()), valid.Contains(native))
	fmt.Fprintf(&lean, "#guard agreesBool (ipprobe.Accept ⟨.v4 [192, 0, 2, 1] rfl, none⟩ %s) %t\n",
		arg(native.String()), invalid.Contains(native))
	inputs := []string{
		"", ".1.2.3", "0.0.0.0", "127.0.0.1", "255.255.255.255", "01.2.3.4", "1.2.3.256", "1.2.3.4%zone",
		"::", "::1", ":::", ":1", "1:", "1::2::3", "1:2:3:4:5:6:7:8", "1:2:3:4:5:6:7:8::", "1:2:3:4:5:6:7:8:9",
		"2001:db8:0:0:1:0:0:1", "2001:0000:db8:0:1:2:3:4", "::ffff:192.0.2.1", "::FFFF:c000:201%scope",
		"1:2:3:4:5:6:192.0.2.1", "1:2:3:4:5:192.0.2.1", "1:2:3:4:5::192.0.2.1", "::192.0.02.1", "[::1]",
		"%zone", "::%", "::%scope%second", "::%\xff\x00", "fe80::1%dev/0", "\xff::", "0x1::", "10000::",
	}
	rng := rand.New(rand.NewPCG(838, 2026))
	for range 48 {
		var address [16]byte
		for i := range address {
			if rng.IntN(2) == 0 {
				address[i] = byte(rng.Uint32())
			}
		}
		inputs = append(inputs, netip.AddrFrom16(address).String())
	}
	for _, input := range inputs {
		addr, err := netip.ParseAddr(input)
		fmt.Fprintf(&lean, "#guard agreesParse %s %s %t %t\n", arg(input), leanList(addr.String()), err == nil, addr.IsValid())
		fmt.Fprintf(&lean, "#guard agreesBool (ipprobe.Closure %s) %t\n", arg(input), err == nil)
		fmt.Fprintf(&lean, "#guard agreesText (ipprobe.Unmap %s) %s\n", arg(input), leanList(addr.Unmap().String()))
		for _, zone := range []string{"", "dev%\x00\xff"} {
			fmt.Fprintf(&lean, "#guard agreesText (ipprobe.Zone %s %s) %s\n", arg(input), arg(zone), leanList(addr.WithZone(zone).String()))
		}
	}
	for _, tc := range []struct{ prefix, addr string }{
		{"0.0.0.0/0", "192.0.2.1"}, {"0.0.0.0/0", "::ffff:192.0.2.1"}, {"192.0.2.1/24", "192.0.2.255"},
		{"192.0.2.1/32", "192.0.2.1"}, {"192.0.2.1/32", "192.0.2.2"}, {"::/0", "::ffff:192.0.2.1"},
		{"::/0", "192.0.2.1"}, {"::/0", "invalid"}, {"::/0", "::%zone"}, {"::ffff:192.0.2.0/120", "::ffff:192.0.2.255"},
		{"2001:db8:4000::/34", "2001:db8:7fff::"}, {"2001:db8:4000::/34", "2001:db8:8000::"},
		{"ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff/128", "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff"},
		{"1234::1/127", "1234::"}, {"1234::1/127", "1234::2"},
	} {
		prefix := netip.MustParsePrefix(tc.prefix)
		addr, _ := netip.ParseAddr(tc.addr)
		fmt.Fprintf(&lean, "#guard agreesBool (ipprobe.Contains %s %s) %t\n", arg(tc.prefix), arg(tc.addr), prefix.Contains(addr))
	}
	for _, input := range []string{"", "::/", "::%dev/0", "::%dev/1/0", "::/01", "::/+1", "::/-1", "::/129", "0.0.0.0/33", "::/18446744073709551616"} {
		if _, err := netip.ParsePrefix(input); err == nil {
			t.Fatalf("oracle unexpectedly accepted prefix %q", input)
		}
		fmt.Fprintf(&lean, "#guard panics (ipprobe.Contains %s %s)\n", arg(input), arg("::"))
	}
	file := filepath.Join(t.TempDir(), "netip.lean")
	if err := os.WriteFile(file, []byte(lean.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = "../../.."
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Lean comparison: %v\n%s", err, out)
	}
}
