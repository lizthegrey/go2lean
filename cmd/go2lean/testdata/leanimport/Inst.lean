-- An instance that would change the division of the Go code.
import Bridge

instance (priority := high) : HDiv Int64 Int64 Int64 := ⟨fun a _ => a⟩
