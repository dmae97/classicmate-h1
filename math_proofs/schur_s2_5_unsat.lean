import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 927c768211c67fc40a7fec40cd7bc63530dfe6c5b2f92815e7f63835cfed6616
-- Atoms starting at 0: B1, B2, B3, B4, B5, R1, R2, R3, R4, R5, SchurContradiction
def rules : List Rule := [⟨[], 5⟩,
  ⟨[5], 1⟩,
  ⟨[0], 6⟩,
  ⟨[5, 6], 10⟩,
  ⟨[0, 1], 10⟩,
  ⟨[5, 6], 2⟩,
  ⟨[5, 7], 1⟩,
  ⟨[6, 7], 0⟩,
  ⟨[0, 1], 7⟩,
  ⟨[0, 2], 6⟩,
  ⟨[1, 2], 5⟩,
  ⟨[5, 7], 3⟩,
  ⟨[5, 8], 2⟩,
  ⟨[7, 8], 0⟩,
  ⟨[0, 2], 8⟩,
  ⟨[0, 3], 7⟩,
  ⟨[2, 3], 5⟩,
  ⟨[5, 8], 4⟩,
  ⟨[5, 9], 3⟩,
  ⟨[8, 9], 0⟩,
  ⟨[0, 3], 9⟩,
  ⟨[0, 4], 8⟩,
  ⟨[3, 4], 5⟩,
  ⟨[6], 3⟩,
  ⟨[1], 8⟩,
  ⟨[6, 8], 10⟩,
  ⟨[1, 3], 10⟩,
  ⟨[6, 7], 4⟩,
  ⟨[6, 9], 2⟩,
  ⟨[7, 9], 1⟩,
  ⟨[1, 2], 9⟩,
  ⟨[1, 4], 7⟩,
  ⟨[2, 4], 6⟩,
  ⟨[5, 0], 10⟩,
  ⟨[6, 1], 10⟩,
  ⟨[7, 2], 10⟩,
  ⟨[8, 3], 10⟩,
  ⟨[9, 4], 10⟩]
def evidence : List Rule := [⟨[], 5⟩,
  ⟨[5], 1⟩,
  ⟨[1], 8⟩,
  ⟨[5, 8], 2⟩,
  ⟨[5, 8], 4⟩,
  ⟨[2, 4], 6⟩,
  ⟨[5, 6], 10⟩]
theorem verdict : Entails rules 10 :=
  proof_sound (steps := evidence) (by decide)
#print axioms verdict
end Replay
