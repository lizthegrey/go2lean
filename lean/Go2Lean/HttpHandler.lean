import Go2Lean.Strings

open Std.WP

/-!
The model of an `http.Handler` that code keeps and never calls (issue #1906).
-/
namespace Go2Lean

/-- A value of `http.Handler` that is not nil. The model knows nothing about it: what its dynamic
type is, and what `ServeHTTP` does. An `http.Handler` is an `Option HttpHandler`, and nil is `none`.
Two equal values do not say that the two handlers of Go are equal. So the type has no
`DecidableEq`, and the translator rejects a comparison of two handlers. -/
structure HttpHandler where
  id : Nat := 0
  deriving Repr, Inhabited

instance : GoShow HttpHandler := ⟨fun _ => "{}"⟩

namespace Std

/-- The handler of a redirect: a proof can't learn which value it is. -/
opaque redirectHandlerId : GoString → Int64 → Nat

/-- The handler that replies "not found": a proof can't learn which value it is. -/
opaque notFoundHandlerId : Nat

/-- [Go 1.24.11, net/http.RedirectHandler](https://github.com/golang/go/blob/go1.24.11/src/net/http/server.go).
Status: havoc. The result is not nil, and the model says nothing else of it. -/
def httpRedirectHandler (url : GoString) (code : Int64) : GoM (Option HttpHandler) :=
  pure (some ⟨redirectHandlerId url code⟩)

@[spec] theorem httpRedirectHandler_spec (url : GoString) (code : Int64) :
    ⦃ True ⦄ httpRedirectHandler url code ⦃ fun r => r ≠ none ⦄ := by
  vcgen [httpRedirectHandler]
  simp

/-- [Go 1.24.11, net/http.NotFoundHandler](https://github.com/golang/go/blob/go1.24.11/src/net/http/server.go).
Status: havoc. The result is not nil, and the model says nothing else of it. -/
def httpNotFoundHandler : GoM (Option HttpHandler) := pure (some ⟨notFoundHandlerId⟩)

@[spec] theorem httpNotFoundHandler_spec :
    ⦃ True ⦄ httpNotFoundHandler ⦃ fun r => r ≠ none ⦄ := by
  vcgen [httpNotFoundHandler]
  simp

end Std

end Go2Lean
