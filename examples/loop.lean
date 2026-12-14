import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 4b166a89b3d4f83e2b6838c767d372468d1d5371587df514a7eba42e31facf52
-- Atoms starting at 0: A, B, Goal
def rules : List Rule := [⟨[], 0⟩,
  ⟨[0, 1], 2⟩,
  ⟨[2], 1⟩]
def assignment (a : Nat) : Bool := ([0] : List Nat).contains a
theorem verdict : ¬ Entails rules 2 :=
  counterexample_sound (v := assignment) (by decide)
#print axioms verdict
end Replay
