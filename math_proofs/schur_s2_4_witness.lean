import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 b92c1212477a47a6d98b1e31950abed40fa9da85ed5ef35945185d6310524165
-- Atoms starting at 0: B1, B2, B3, B4, R1, R2, R3, R4, SchurContradiction
def rules : List Rule := [⟨[], 4⟩,
  ⟨[4], 1⟩,
  ⟨[0], 5⟩,
  ⟨[4, 5], 8⟩,
  ⟨[0, 1], 8⟩,
  ⟨[4, 5], 2⟩,
  ⟨[4, 6], 1⟩,
  ⟨[5, 6], 0⟩,
  ⟨[0, 1], 6⟩,
  ⟨[0, 2], 5⟩,
  ⟨[1, 2], 4⟩,
  ⟨[4, 6], 3⟩,
  ⟨[4, 7], 2⟩,
  ⟨[6, 7], 0⟩,
  ⟨[0, 2], 7⟩,
  ⟨[0, 3], 6⟩,
  ⟨[2, 3], 4⟩,
  ⟨[5], 3⟩,
  ⟨[1], 7⟩,
  ⟨[5, 7], 8⟩,
  ⟨[1, 3], 8⟩,
  ⟨[4, 0], 8⟩,
  ⟨[5, 1], 8⟩,
  ⟨[6, 2], 8⟩,
  ⟨[7, 3], 8⟩]
def assignment (a : Nat) : Bool := ([1, 2, 4, 7] : List Nat).contains a
theorem verdict : ¬ Entails rules 8 :=
  counterexample_sound (v := assignment) (by decide)
#print axioms verdict
end Replay
