// Package textswitch is of another module than its user.
package textswitch

type M struct{ n int }

func (m M) Error() string {
	switch new(struct{}) {
	case new(struct{}):
		return "a"
	}
	return "b"
}

func Get() error { return M{1} }

func Set() {}
