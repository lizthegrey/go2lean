-- A notation that would change the subtraction of the Go code.
import Bridge

infixl:65 (priority := high) " - " => HAdd.hAdd
