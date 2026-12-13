import Lean

namespace ScopeExportSmoke
namespace Nested
open Nat
universe u
variable {α : Type u}
local notation "ONE" => (1 : Nat)

private theorem helper (n : Nat) : n + ONE = Nat.succ n := rfl

theorem _root_.solution (x : α) (n : Nat) :
    x = x ∧ n + ONE = Nat.succ n := by
  exact ⟨rfl, helper n⟩

end Nested
end ScopeExportSmoke

open Lean Meta in
run_meta do
  let s ← getConstInfo `solution
  unless s.name == `solution do
    throwError "Expected a global solution declaration"
  logInfo "ROOT_SOLUTION_SCOPE_OK"

#check @solution
#print axioms solution
