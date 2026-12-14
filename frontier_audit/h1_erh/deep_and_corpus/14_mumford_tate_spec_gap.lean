import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 a5cb36764fde2d1c8b7f5a53a18357233cf4f3ff50f2656e56655828261f3496
-- Atoms starting at 0: ABCVerified, ATG, AllCoveredFamilies, ERHVerified, Family383Done, LeanBuildCompiles, MumfordTateComparatorSpec, MumfordTateSpecAudited, SchanuelVerified, TranscERHDone, VojtaCore, ZilberPinkVerified
def rules : List Rule := [⟨[], 5⟩,
  ⟨[1], 10⟩,
  ⟨[10], 0⟩,
  ⟨[10], 11⟩,
  ⟨[1], 8⟩,
  ⟨[1], 3⟩,
  ⟨[0, 11], 4⟩,
  ⟨[8, 3], 9⟩,
  ⟨[4, 9], 2⟩,
  ⟨[5, 6], 7⟩]
def assignment (a : Nat) : Bool := ([5] : List Nat).contains a
theorem verdict : ¬ Entails rules 7 :=
  counterexample_sound (v := assignment) (by decide)
#print axioms verdict
end Replay
