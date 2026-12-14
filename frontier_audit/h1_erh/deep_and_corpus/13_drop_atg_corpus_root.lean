import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 a6404ddc7756de4c1658f8fa2babbe4f28c7ac36e7c2c82cd7c1348bf6ec133c
-- Atoms starting at 0: ABCVerified, ATG, AllCoveredFamilies, ERHVerified, Family383Done, LeanBuildCompiles, MumfordTateComparatorSpec, MumfordTateSpecAudited, SchanuelVerified, TranscERHDone, VojtaCore, ZilberPinkVerified
def rules : List Rule := [⟨[1], 10⟩,
  ⟨[10], 0⟩,
  ⟨[10], 11⟩,
  ⟨[1], 8⟩,
  ⟨[1], 3⟩,
  ⟨[0, 11], 4⟩,
  ⟨[8, 3], 9⟩,
  ⟨[4, 9], 2⟩,
  ⟨[5, 6], 7⟩]
def assignment (a : Nat) : Bool := ([] : List Nat).contains a
theorem verdict : ¬ Entails rules 2 :=
  counterexample_sound (v := assignment) (by decide)
#print axioms verdict
end Replay
