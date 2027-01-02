package runtimefunc

import "runtime"

//lean:ensures true
func Name(pc uintptr) string {
	return runtime.FuncForPC(pc).Name()
}

//lean:ensures true
func Line(pc uintptr) int {
	fn := runtime.FuncForPC(pc)
	if fn == nil {
		return 0
	}
	_, line := fn.FileLine(pc)
	return line
}
