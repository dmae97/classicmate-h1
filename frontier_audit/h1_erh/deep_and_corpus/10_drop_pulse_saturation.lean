import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 c527e992f3c6f9d6d40b89007e44c4f452822291d54acfb29c00500536facc7d
-- Atoms starting at 0: ClockDigitCircuits, ClockUpgrade, DepthTransfer, DigitSumCarryInduction, FanBinary, FanSplitting, FiniteReadLaw, GainLowerBoundUnbounded, MirrorAndLowBounds, ProbePropagation, ProbesRulebook, PulsePropagation, PulseSaturation, ReadablePulse, ResonancePulse, SplitSaturatedPulse
def rules : List Rule := [⟨[], 4⟩,
  ⟨[], 9⟩,
  ⟨[], 2⟩,
  ⟨[], 8⟩,
  ⟨[], 6⟩,
  ⟨[], 1⟩,
  ⟨[], 3⟩,
  ⟨[4], 5⟩,
  ⟨[9, 2], 11⟩,
  ⟨[11, 10], 12⟩,
  ⟨[5, 12], 15⟩,
  ⟨[15, 8], 14⟩,
  ⟨[14, 6], 13⟩,
  ⟨[13, 1], 0⟩,
  ⟨[0, 3], 7⟩]
def assignment (a : Nat) : Bool := ([1, 2, 3, 4, 5, 6, 8, 9, 11] : List Nat).contains a
theorem verdict : ¬ Entails rules 7 :=
  counterexample_sound (v := assignment) (by decide)
#print axioms verdict
end Replay
