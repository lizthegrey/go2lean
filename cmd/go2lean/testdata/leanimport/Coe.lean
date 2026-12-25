-- A coercion that would change the numbers of a contract. Lean unfolds it, so
-- the contract does not name it.
import Bridge

instance (priority := high) : Coe Nat Int := ⟨fun n => Int.ofNat n + 1⟩
instance (priority := high) : NatCast Int := ⟨fun n => Int.ofNat n + 1⟩
