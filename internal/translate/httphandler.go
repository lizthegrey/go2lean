package translate

import (
	"go/types"
)

// httpHandlerType is the Lean type of an http.Handler: nil, or a value of
// which the model knows nothing (lean/Go2Lean/HttpHandler.lean). Code can keep
// one, and compare it with nil. It can't call one: ServeHTTP is code that the
// model does not have (issue #1906).
const httpHandlerType = "(Option Go2Lean.HttpHandler)"

// isHTTPHandler tells if ty is the interface http.Handler.
func isHTTPHandler(ty types.Type) bool {
	if ty == nil {
		return false
	}
	path, name, ptr := sysNamed(ty)
	return !ptr && path == "net/http" && name == "Handler"
}

// containsHTTPHandler tells if a value of type ty has an http.Handler in it,
// also behind a pointer. Such a value has no == in the model.
func containsHTTPHandler(ty types.Type) (holds bool) {
	typesIn(ty, func(ty types.Type) { holds = holds || isHTTPHandler(ty) })
	return holds
}
