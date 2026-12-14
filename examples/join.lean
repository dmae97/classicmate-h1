import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 2ab4ee7368f06dd181c8ea291cecad0843fdc83bed2def4c3b3341f85275bf49
-- Atoms starting at 0: A, B, Goal, X, Y
def rules : List Rule := [⟨[], 0⟩,
  ⟨[], 1⟩,
  ⟨[0], 3⟩,
  ⟨[1], 4⟩,
  ⟨[3, 4], 2⟩]
def evidence : List Rule := [⟨[], 0⟩,
  ⟨[0], 3⟩,
  ⟨[], 1⟩,
  ⟨[1], 4⟩,
  ⟨[3, 4], 2⟩]
theorem verdict : Entails rules 2 :=
  proof_sound (steps := evidence) (by decide)
#print axioms verdict
end Replay
