import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 d5bb7cb2b88a3df185ff862900db660ef53e6139c2f7b0fd8a5555e5f58e206e
-- Atoms starting at 0: ArithmeticBoundCap5, ChebyshevPrimeExcess, ComparisonContradiction, DedekindCriticalLine, EventualGainAboveB, EventualUpperCapB, ExcessAtSplitQ, GainLowerBoundUnbounded, HasDigitPrimes1e6, LargeSplitPrimeQ, OffCriticalLineZero, PrimeTarget, ScaleFilterOverlapContradiction
def rules : List Rule := [⟨[], 10⟩,
  ⟨[], 11⟩,
  ⟨[], 8⟩,
  ⟨[], 0⟩,
  ⟨[], 7⟩,
  ⟨[10, 11], 1⟩,
  ⟨[1, 8], 9⟩,
  ⟨[1, 9], 6⟩,
  ⟨[6, 0], 5⟩,
  ⟨[9, 7], 4⟩,
  ⟨[5, 4], 12⟩,
  ⟨[12], 2⟩,
  ⟨[2], 3⟩]
def evidence : List Rule := [⟨[], 10⟩,
  ⟨[], 11⟩,
  ⟨[10, 11], 1⟩,
  ⟨[], 8⟩,
  ⟨[1, 8], 9⟩,
  ⟨[1, 9], 6⟩,
  ⟨[], 0⟩,
  ⟨[6, 0], 5⟩,
  ⟨[], 7⟩,
  ⟨[9, 7], 4⟩,
  ⟨[5, 4], 12⟩,
  ⟨[12], 2⟩]
theorem verdict : Entails rules 2 :=
  proof_sound (steps := evidence) (by decide)
#print axioms verdict
end Replay
