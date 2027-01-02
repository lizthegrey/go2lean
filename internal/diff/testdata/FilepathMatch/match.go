package FilepathMatch

import (
	"errors"
	"path/filepath"
)

func Match(pattern, name string) (bool, bool, string) {
	ok, err := filepath.Match(pattern, name)
	if err != nil {
		return ok, err == filepath.ErrBadPattern, err.Error()
	}
	return ok, false, ""
}

func BadPattern(s string) bool {
	if ok, err := filepath.Match("*[a-]", s); err == filepath.ErrBadPattern {
		return !ok
	}
	return false
}

// The generated namespace also contains FilepathMatch.errBadPattern.
var errBadPattern = errors.New("fake")

func Message(local bool) string {
	if local {
		return errBadPattern.Error()
	}
	return filepath.ErrBadPattern.Error()
}
