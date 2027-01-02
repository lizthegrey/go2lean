// Package show prints an any in functions that go2lean trusts.
package show

import "fmt"

//lean:trusted
func Show(x any) string { return fmt.Sprint(x) }

//lean:trusted
func All(xs []any) string { return fmt.Sprint(xs...) }

func Pass(x any) string { return Show(x) }

func Call(f func() any) string { return Show(f()) }
