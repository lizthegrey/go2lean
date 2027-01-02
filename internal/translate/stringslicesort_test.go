package translate

import (
	"strings"
	"testing"
)

func TestStringSliceSort(t *testing.T) {
	const head = "package p\nimport s \"sort\"\n"
	for _, src := range []string{
		"func F(a,b string)string{x:=make(s.StringSlice,2);x[0]=a;x[1]=b;x.Sort();return x[0]}",
		"func F(n int)int{x:=make(s.StringSlice,n);x.Sort();return len(x)}",
		"func F(a []string)string{x:=make(s.StringSlice,len(a));for i,v:=range a{x[i]=v};x.Sort();out:=\"\";for _,v:=range x{out+=v};return out}",
	} {
		r, err := Sources(map[string][]byte{"p.go": []byte(head + src)}, Options{})
		if err != nil {
			t.Errorf("%s: %v", src, err)
			continue
		}
		if !strings.Contains(r.Gen, "Std.slicesSort x") || !strings.Contains(r.Gen, "x := r") {
			t.Error(r.Gen)
		}
	}
	for _, src := range []string{
		"func F(x s.StringSlice){x.Sort()}",
		"func F(a []string){s.StringSlice(a).Sort()}",
		"func F(){x:=make(s.StringSlice,2);s.StringSlice.Sort(x)}",
		"func F(){x:=make(s.StringSlice,2);defer x.Sort()}",
		"func F(){x:=make(s.StringSlice,2);y:=x;x.Sort();_=y[0]}",
		"func F()*string{x:=make(s.StringSlice,2);y:=&x[0];x.Sort();return y}",
		"func F(){x:=make(s.StringSlice,2);f:=x.Sort;f()}",
		"func F(){x:=make(s.StringSlice,2);for range x{x.Sort()}}",
		"func F(){x:=make(s.StringSlice,2);f:=func(){x.Sort()};f()}",
	} {
		if _, err := Sources(map[string][]byte{"p.go": []byte(head + src)}, Options{}); err == nil {
			t.Errorf("accepted %s", src)
		}
	}
}

func TestLocalStringSliceSort(t *testing.T) {
	const src = `package sort
type StringSlice []string
func (x StringSlice) Sort() int { return len(x) }
func F(x StringSlice) int { return x.Sort() }`
	r, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(r.Gen, "Std.slicesSort") {
		t.Fatal(r.Gen)
	}
}
