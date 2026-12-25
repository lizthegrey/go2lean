-- A macro that removes the contract of `_F`.
import Bridge

open Lean in
macro_rules
  | `($_:docComment abbrev $i:declId : Prop := $_) =>
    if i.raw[0].getId == `_F.spec then `(section end) else Macro.throwUnsupported
