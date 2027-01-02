package translate

import (
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// Each program in testdata/errcond has an error type whose Error method has a
// condition, and a way for a value of it to become an error with no check
// (issue #1630). The programs good_… are accepted.
func TestErrCond(t *testing.T) {
	golden.Run(t, "testdata/errcond", func(src []byte) (string, error) {
		res, err := Sources(map[string][]byte{"input.go": src}, Options{})
		if err != nil {
			return "", err
		}
		return res.Gen, nil
	})
}
