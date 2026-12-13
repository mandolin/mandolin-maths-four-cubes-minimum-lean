import Lean

namespace P2MTypeAudit
open Lean

-- Serialize the elaborated kernel expression, not a pretty-printed type.
-- Binder names and source metadata are intentionally ignored (alpha equality).
-- Binder info, constants, projections, literals and levels are retained.
partial def levelJson : Level → Json
  | .zero => .arr #[.str "zero"]
  | .succ l => .arr #[.str "succ", levelJson l]
  | .max l r => .arr #[.str "max", levelJson l, levelJson r]
  | .imax l r => .arr #[.str "imax", levelJson l, levelJson r]
  | .param n => .arr #[.str "param", .str n.toString]
  | .mvar n => .arr #[.str "levelMVar", .str (reprStr n)]

partial def exprJson : Expr → Json
  | .bvar i => .arr #[.str "bvar", toJson i]
  | .fvar i => .arr #[.str "fvar", .str (reprStr i)]
  | .mvar i => .arr #[.str "mvar", .str (reprStr i)]
  | .sort l => .arr #[.str "sort", levelJson l]
  | .const n ls => .arr #[.str "const", .str n.toString, .arr (ls.map levelJson).toArray]
  | .app f a => .arr #[.str "app", exprJson f, exprJson a]
  | .lam _ t b bi => .arr #[.str "lam", .str (reprStr bi), exprJson t, exprJson b]
  | .forallE _ t b bi => .arr #[.str "forall", .str (reprStr bi), exprJson t, exprJson b]
  | .letE _ t v b _ => .arr #[.str "let", exprJson t, exprJson v, exprJson b]
  | .lit l => .arr #[.str "lit", .str (reprStr l)]
  | .mdata _ e => exprJson e
  | .proj n i e => .arr #[.str "proj", .str n.toString, toJson i, exprJson e]

def constTypeJson (ci : ConstantInfo) : Json :=
  Json.mkObj [("levels", toJson (ci.levelParams.map Name.toString)), ("type", exprJson ci.type)]

-- Generated proof constants may be shared or duplicated by elaboration.
-- Record their closed proposition types separately. Do not erase arbitrary
-- subexpressions or treat an unchecked auxiliary name as equivalent.
def constTypeAuditJson (ci : ConstantInfo) : Meta.MetaM Json := do
  let mut aux : List (String × Json) := []
  for n in ci.type.getUsedConstants do
    if (n.toString.splitOn "._proof_").length > 1 then
      let info ← getConstInfo n
      match info with
      | .thmInfo _ =>
        if ← Meta.isProp info.type then
          aux := (n.toString, constTypeJson info) :: aux
      | _ => pure ()
  return Json.mkObj [
    ("levels", toJson (ci.levelParams.map Name.toString)),
    ("type", exprJson ci.type), ("proof_aux", Json.mkObj aux)]

end P2MTypeAudit
