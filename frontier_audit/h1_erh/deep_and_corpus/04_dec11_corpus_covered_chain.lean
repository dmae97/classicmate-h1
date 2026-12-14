import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 be50b61071ab323198eb01328ba625304dbd51d583107b987d3d20a57eecf44d
-- Atoms starting at 0: ABCVerified, ATG, AllCoveredFamilies, ERHVerified, Family383Done, LeanBuildCompiles, MumfordTateComparatorSpec, MumfordTateSpecAudited, SchanuelVerified, TranscERHDone, VojtaCore, ZilberPinkVerified
def rules : List Rule := [⟨[], 1⟩,
  ⟨[1], 10⟩,
  ⟨[10], 0⟩,
  ⟨[10], 11⟩,
  ⟨[1], 8⟩,
  ⟨[1], 3⟩,
  ⟨[0, 11], 4⟩,
  ⟨[8, 3], 9⟩,
  ⟨[4, 9], 2⟩,
  ⟨[5, 6], 7⟩]
def evidence : List Rule := [⟨[], 1⟩,
  ⟨[1], 10⟩,
  ⟨[10], 0⟩,
  ⟨[10], 11⟩,
  ⟨[0, 11], 4⟩,
  ⟨[1], 8⟩,
  ⟨[1], 3⟩,
  ⟨[8, 3], 9⟩,
  ⟨[4, 9], 2⟩]
theorem verdict : Entails rules 2 :=
  proof_sound (steps := evidence) (by decide)
#print axioms verdict
end Replay
