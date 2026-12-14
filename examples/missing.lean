import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 735b390d67329739dfbb48eb96617310f01f38b39b4cb4099ee8367187ba5a90
-- Atoms starting at 0: MayRelease, Reviewed, TestsPassed
def rules : List Rule := [⟨[], 2⟩,
  ⟨[2, 1], 0⟩]
def assignment (a : Nat) : Bool := ([2] : List Nat).contains a
theorem verdict : ¬ Entails rules 0 :=
  counterexample_sound (v := assignment) (by decide)
#print axioms verdict
end Replay
