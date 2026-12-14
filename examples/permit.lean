import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 b9dfb6ee71b44327ad0839675b3d2961b055a306897882f3678bf1f1a6b47b67
-- Atoms starting at 0: MayRelease, Reviewed, TestsPassed
def rules : List Rule := [⟨[], 2⟩,
  ⟨[], 1⟩,
  ⟨[2, 1], 0⟩]
def evidence : List Rule := [⟨[], 2⟩,
  ⟨[], 1⟩,
  ⟨[2, 1], 0⟩]
theorem verdict : Entails rules 0 :=
  proof_sound (steps := evidence) (by decide)
#print axioms verdict
end Replay
