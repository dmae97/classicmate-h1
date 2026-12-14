import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 26ac05a225e4d7bc4d937fee30a1b0b8c685396a42061ad25f9fa0c2e5ea9dd9
-- Atoms starting at 0: Ev02, Ev024, Ev0246, Ev02468, EvenIdeal2, I0, I1, I10, I11, I2, I3, I4, I5, I6, I7, I8, I9
def rules : List Rule := [⟨[], 5⟩,
  ⟨[], 11⟩,
  ⟨[], 13⟩,
  ⟨[5], 11⟩,
  ⟨[5], 13⟩,
  ⟨[6], 12⟩,
  ⟨[6], 14⟩,
  ⟨[9], 13⟩,
  ⟨[9], 15⟩,
  ⟨[10], 14⟩,
  ⟨[10], 16⟩,
  ⟨[11], 15⟩,
  ⟨[11], 7⟩,
  ⟨[12], 16⟩,
  ⟨[12], 8⟩,
  ⟨[13], 7⟩,
  ⟨[13], 5⟩,
  ⟨[14], 8⟩,
  ⟨[14], 6⟩,
  ⟨[15], 5⟩,
  ⟨[15], 9⟩,
  ⟨[16], 6⟩,
  ⟨[16], 10⟩,
  ⟨[7], 9⟩,
  ⟨[7], 11⟩,
  ⟨[8], 10⟩,
  ⟨[8], 12⟩,
  ⟨[5, 9], 0⟩,
  ⟨[0, 11], 1⟩,
  ⟨[1, 13], 2⟩,
  ⟨[2, 15], 3⟩,
  ⟨[3, 7], 4⟩]
def evidence : List Rule := [⟨[], 5⟩,
  ⟨[], 11⟩,
  ⟨[11], 15⟩,
  ⟨[15], 9⟩,
  ⟨[5, 9], 0⟩,
  ⟨[0, 11], 1⟩,
  ⟨[], 13⟩,
  ⟨[1, 13], 2⟩,
  ⟨[2, 15], 3⟩,
  ⟨[11], 7⟩,
  ⟨[3, 7], 4⟩]
theorem verdict : Entails rules 4 :=
  proof_sound (steps := evidence) (by decide)
#print axioms verdict
end Replay
