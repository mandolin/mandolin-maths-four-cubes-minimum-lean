import Lean

namespace P2MScopedInstanceSmoke

class ScopeFlag : Prop where
  witness : True

section Original
local instance namedFlag : ScopeFlag := ⟨True.intro⟩
example : ScopeFlag := inferInstance
end Original

section Restored
attribute [local instance] namedFlag
example : ScopeFlag := inferInstance
end Restored

end P2MScopedInstanceSmoke

open Lean Meta in
run_meta do
  let c ← getConstInfo `P2MScopedInstanceSmoke.namedFlag
  unless ← isProp c.type do
    throwError "Expected a proof-valued instance"
  logInfo "LOCAL_INSTANCE_RESTORE_OK"
