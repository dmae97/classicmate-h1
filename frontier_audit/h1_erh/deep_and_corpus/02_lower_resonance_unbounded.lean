import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 4b59d1a9ad08a7ac7a7940ba3ac86c1ea1fed8f03ab45fc9c2f5677de3ac4732
-- Atoms starting at 0: ClockDigitCircuits, ClockUpgrade, DepthTransfer, DigitSumCarryInduction, FanBinary, FanSplitting, FiniteReadLaw, GainLowerBoundUnbounded, MirrorAndLowBounds, ProbePropagation, ProbesRulebook, PulsePropagation, PulseSaturation, ReadablePulse, ResonancePulse, SplitSaturatedPulse
def rules : List Rule := [⟨[], 4⟩,
  ⟨[], 9⟩,
  ⟨[], 2⟩,
  ⟨[], 10⟩,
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
def evidence : List Rule := [⟨[], 4⟩,
  ⟨[4], 5⟩,
  ⟨[], 9⟩,
  ⟨[], 2⟩,
  ⟨[9, 2], 11⟩,
  ⟨[], 10⟩,
  ⟨[11, 10], 12⟩,
  ⟨[5, 12], 15⟩,
  ⟨[], 8⟩,
  ⟨[15, 8], 14⟩,
  ⟨[], 6⟩,
  ⟨[14, 6], 13⟩,
  ⟨[], 1⟩,
  ⟨[13, 1], 0⟩,
  ⟨[], 3⟩,
  ⟨[0, 3], 7⟩]
theorem verdict : Entails rules 7 :=
  proof_sound (steps := evidence) (by decide)
#print axioms verdict
end Replay
