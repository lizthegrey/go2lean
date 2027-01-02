// Package reflecttreestate writes the value of its caller, which can be a pointer to Config.
package reflecttreestate

import (
	"errors"
	"reflect"
)

// Config does not change in this package. Set(&Config) changes it.
var Config = "a"

var ErrKind = errors.New("kind")

var name = "b"

//lean:may_panic
func Set(spec any) error {
	v := reflect.ValueOf(spec)
	if v.Kind() != reflect.Ptr || v.Elem().Kind() != reflect.String {
		return ErrKind
	}
	v.Elem().SetString(name)
	return nil
}

func Get() string { return Config }

//lean:trusted
func trusted(spec any) {}
