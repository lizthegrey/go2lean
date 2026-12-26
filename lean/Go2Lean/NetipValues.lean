import Go2Lean.NetCIDR

open Std.WP

namespace Go2Lean

namespace Netip

/-- An immutable `netip.Addr`. IPv4 and IPv6 byte lists are four and sixteen
bytes respectively, in network byte order. A native IPv4 address is distinct
from its IPv4-mapped IPv6 form. An empty zone is an unscoped IPv6 address. -/
inductive Addr where
  | invalid
  | v4 (bytes : List UInt8) (size : bytes.length = 4)
  | v6 (bytes : List UInt8) (size : bytes.length = 16) (zone : GoString)
  deriving Inhabited, Repr, DecidableEq

/-- An immutable `netip.Prefix`. The address retains any bits after the
prefix. An invalid prefix has no width but can still hold an address. -/
structure Prefix where
  ip : Addr := .invalid
  bits : Option Nat := none
  deriving Inhabited, Repr, DecidableEq

def Addr.isValid : Addr → Bool
  | .invalid => false
  | _ => true

def Addr.unmap : Addr → Addr
  | .v6 bytes size zone => match h : NetIP.to4 bytes with
    | some ipv4 => .v4 ipv4 (NetIP.to4_length bytes ipv4 h)
    | none => .v6 bytes size zone
  | ip => ip

def Addr.withZone (ip : Addr) (zone : GoString) : Addr :=
  match ip with
  | .v6 bytes size _ => .v6 bytes size zone
  | _ => ip

def Addr.text : Addr → List UInt8
  | .invalid => "invalid IP".toUTF8.toList
  | .v4 bytes _ => NetIP.text bytes
  | .v6 bytes _ zone =>
    let mapped := if (NetIP.to4 bytes).isSome then "::ffff:".toUTF8.toList else []
    let suffix := if zone.data.isEmpty then [] else 37 :: zone.data.toList
    mapped ++ NetIP.text bytes ++ suffix

/-- Parse `netip.Addr`. The original syntax gives the address family. The
first percent sign ends the IPv6 address, and every following byte belongs
to its nonempty zone. -/
def parseAddr (s : GoString) : Option Addr := do
  let (ip, zone, hasZone) := Strings.cut s (GoString.ofList [37])
  let v6 := ip.data.contains 58
  guard (!hasZone || (v6 && !zone.data.isEmpty))
  match h : NetIP.parse ip with
  | none => none
  | some bytes =>
    have size := NetIP.parse_length ip bytes h
    return if v6 then .v6 bytes size zone else .v4 (bytes.drop 12) (by simp [size])

/-- Parse `netip.Prefix`, retaining host bits. Successful input has one
slash, no zone, and a decimal width without a sign or redundant zero. -/
def parsePrefix (s : GoString) : Option Prefix := do
  let (ip, suffix, found) := Strings.cut s (GoString.ofList [47])
  guard (found && !suffix.data.isEmpty && !ip.data.contains 37)
  let bs := suffix.data.toList
  guard (bs.length = 1 ∨ bs.head? ≠ some 48)
  let addr ← parseAddr ip
  let width ← match addr with
    | .invalid => none
    | .v4 .. => some 32
    | .v6 .. => some 128
  let n ← (Strconv.parseDigits 10 width bs 0).toOption
  return ⟨addr, some n⟩

def Prefix.contains (p : Prefix) (ip : Addr) : Bool :=
  let sameBits := fun left right bits width =>
    let mask := NetCIDR.mask bits width
    List.zipWith (· &&& ·) left mask == List.zipWith (· &&& ·) right mask
  match p.bits, p.ip, ip with
  | some n, .v4 a _, .v4 b _ => sameBits a b n 4
  | some n, .v6 a _ _, .v6 b _ zone => zone.data.isEmpty && sameBits a b n 16
  | _, _, _ => false

end Netip

namespace Std

/-- Go [netip.ParseAddr](https://github.com/golang/go/blob/go1.24.11/src/net/netip/netip.go#L115-L126).
The address and error nilness are exact. The error can only be discarded or
compared with nil. -/
def netipParseAddr (s : GoString) : GoM (Netip.Addr × Option Err) :=
  match Netip.parseAddr s with
  | some ip => pure (ip, none)
  | none => pure (.invalid, Go2Lean.errorsNew (GoString.ofString "invalid IP"))

@[spec] theorem netipParseAddr_spec (s : GoString) :
    ⦃ True ⦄ netipParseAddr s ⦃ fun (ip, err) =>
      ip = (Netip.parseAddr s).getD .invalid ∧ (err = none ↔ (Netip.parseAddr s).isSome) ⦄ := by
  unfold netipParseAddr
  split <;> exact triple_pure (by simp_all [Go2Lean.errorsNew])

/-- Go [netip.MustParsePrefix](https://github.com/golang/go/blob/go1.24.11/src/net/netip/netip.go#L1367-L1410).
The prefix and the occurrence of a panic are exact. The panic payload is
represented by a message for this operation. -/
def netipMustParsePrefix (s : GoString) : GoM Netip.Prefix :=
  match Netip.parsePrefix s with
  | some p => pure p
  | none => throw (.panic "netip.MustParsePrefix: invalid prefix")

@[spec] theorem netipMustParsePrefix_spec (s : GoString) (p : Netip.Prefix) :
    ⦃ Netip.parsePrefix s = some p ⦄ netipMustParsePrefix s ⦃ fun r => r = p ⦄ := by
  vcgen [netipMustParsePrefix]
  all_goals simp_all

theorem netipMustParsePrefix_panic (s : GoString) (h : Netip.parsePrefix s = none) :
    netipMustParsePrefix s = .error (.panic "netip.MustParsePrefix: invalid prefix") := by
  rw [netipMustParsePrefix, h]
  rfl

/-- Go [Addr.IsValid](https://github.com/golang/go/blob/go1.24.11/src/net/netip/netip.go#L387-L391), exact. -/
def netipAddrIsValid (ip : Netip.Addr) : GoM Bool := pure ip.isValid

@[spec] theorem netipAddrIsValid_spec (ip : Netip.Addr) :
    ⦃ True ⦄ netipAddrIsValid ip ⦃ fun r => r = ip.isValid ⦄ :=
  triple_pure rfl

/-- Go [Addr.Unmap](https://github.com/golang/go/blob/go1.24.11/src/net/netip/netip.go#L478-L487), exact. -/
def netipAddrUnmap (ip : Netip.Addr) : GoM Netip.Addr := pure ip.unmap

@[spec] theorem netipAddrUnmap_spec (ip : Netip.Addr) :
    ⦃ True ⦄ netipAddrUnmap ip ⦃ fun r => r = ip.unmap ⦄ :=
  triple_pure rfl

/-- Go [Addr.WithZone](https://github.com/golang/go/blob/go1.24.11/src/net/netip/netip.go#L489-L501), exact. -/
def netipAddrWithZone (ip : Netip.Addr) (zone : GoString) : GoM Netip.Addr := pure (ip.withZone zone)

@[spec] theorem netipAddrWithZone_spec (ip : Netip.Addr) (zone : GoString) :
    ⦃ True ⦄ netipAddrWithZone ip zone ⦃ fun r => r = ip.withZone zone ⦄ :=
  triple_pure rfl

/-- Go [Addr.String](https://github.com/golang/go/blob/go1.24.11/src/net/netip/netip.go#L773-L798),
exact for a representable string. The zone is appended byte for byte. -/
def netipAddrString (ip : Netip.Addr) : GoM GoString :=
  if h : ip.text.length < 2 ^ 63 then pure (GoString.ofList ip.text h)
  else throw (.panic "netip.Addr.String: result too long")

@[spec] theorem netipAddrString_spec (ip : Netip.Addr) :
    ⦃ ip.text.length < 2 ^ 63 ⦄ netipAddrString ip ⦃ fun r => r.data.toList = ip.text ⦄ := by
  vcgen [netipAddrString] <;> simp_all [GoString.ofList]

/-- Go [Prefix.Contains](https://github.com/golang/go/blob/go1.24.11/src/net/netip/netip.go#L1423-L1450), exact. -/
def netipPrefixContains (p : Netip.Prefix) (ip : Netip.Addr) : GoM Bool := pure (p.contains ip)

@[spec] theorem netipPrefixContains_spec (p : Netip.Prefix) (ip : Netip.Addr) :
    ⦃ True ⦄ netipPrefixContains p ip ⦃ fun r => r = p.contains ip ⦄ :=
  triple_pure rfl

end Std

end Go2Lean
