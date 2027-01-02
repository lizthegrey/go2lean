// Package errgone has an error type that the model does not take as an error,
// since its Error method has a //lean:requires line: run-diff tests the functions
// that do not print it (issue #719).
package errgone

type G struct{ N int }

//lean:requires g.N != 0
//lean:ensures result == "pos"
func (g G) Error() string {
	x := 10 / g.N
	if x > 0 {
		return "pos"
	}
	return "pos"
}

type H struct {
	In G
	K  int
}

// Text is not in the model: it makes an error of a G.
func Text(n int) string { var e error = G{N: n}; return e.Error() }

func Make(n int) G { return G{n} }

func MakeIn(n int) []H { return []H{{G{n}, 1}} }

func Write(hs []H) {
	if len(hs) > 0 {
		hs[0].K = 1
	}
}

func Get(n int) int { return G{n}.N }

func Take(h H) int { return h.In.N + h.K }
