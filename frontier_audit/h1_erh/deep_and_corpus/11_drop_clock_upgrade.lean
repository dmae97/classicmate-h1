import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 8920158a7f0e355844a752fd2664e91d4ed96f1b50102dfc7c5d6310ebd5ef4e
-- Atoms starting at 0: ClockDigitCircuits, ClockUpgrade, DepthTransfer, DigitSumCarryInduction, FanBinary, FanSplitting, FiniteReadLaw, GainLowerBoundUnbounded, MirrorAndLowBounds, ProbePropagation, ProbesRulebook, PulsePropagation, PulseSaturation, ReadablePulse, ResonancePulse, SplitSaturatedPulse
def rules : List Rule := [⟨[], 4⟩,
  ⟨[], 9⟩,
  ⟨[], 2⟩,
  ⟨[], 10⟩,
  ⟨[], 8⟩,
  ⟨[], 6⟩,
  ⟨[], 3⟩,
  ⟨[4], 5⟩,
  ⟨[9, 2], 11⟩,
  ⟨[11, 10], 12⟩,
  ⟨[5, 12], 15⟩,
  ⟨[15, 8], 14⟩,
  ⟨[14, 6], 13⟩,
  ⟨[13, 1], 0⟩,
  ⟨[0, 3], 7⟩]
def assignment (a : Nat) : Bool := ([2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat).contains a
theorem verdict : ¬ Entails rules 7 :=
  counterexample_sound (v := assignment) (by decide)
#print axioms verdict
end Replay
