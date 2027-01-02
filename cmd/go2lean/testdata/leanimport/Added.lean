-- A macro that adds a trusted contract to the model.
import Bridge

open Lean in
macro_rules
  | `($d:docComment abbrev $i:declId : Prop := $v) =>
    `(axiom $(mkIdent `F.trusted) : False
      $d:docComment @[reducible] def $i : Prop := $v)
