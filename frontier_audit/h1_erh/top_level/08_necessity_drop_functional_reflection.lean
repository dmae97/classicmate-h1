import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 ce562bedb4938cdf9da19f7afd830467fc86541ecc1f8dddf113ad51e26c92b5
-- Atoms starting at 0: AnalyticContinuationUniqueness, ArithmeticBoundCap5, ArtinBrauerBridge, ArtinLCriticalLine, ChebyshevPrimeExcess, ComparisonContradiction, ContinuationQEqRiemannZeta, CyclotomicArtinRep, DedekindCriticalLine, DedekindERH, DirichletGRH, EventualGainAboveB, EventualUpperCapB, ExcessAtSplitQ, FullOpenAIERHResult, FunctionalEquation1MinusS, FunctionalReflNoPoles, FunctionalReflNonZero, GainLowerBoundUnbounded, GammaNoStripPoles, HasDigitPrimes1e6, HeckeEulerFactorBridge, HeckeLCriticalLine, LFunctionCorollaries, LargeSplitPrimeQ, MillenniumRH, NonVanishingReGe1, NontrivialZeroInOpenStrip, OffCriticalLineZero, PrimeTarget, RHAndGRH, ScaleFilterOverlapContradiction, StripLowerGt0, StripUpperLt1, ThreeMillenniumHypotheses, UniqueIdealNormQ, ZetaZeroNeZero
def rules : List Rule := [⟨[], 28⟩,
  ⟨[], 29⟩,
  ⟨[], 20⟩,
  ⟨[], 1⟩,
  ⟨[], 18⟩,
  ⟨[], 35⟩,
  ⟨[], 26⟩,
  ⟨[], 19⟩,
  ⟨[], 36⟩,
  ⟨[], 7⟩,
  ⟨[], 0⟩,
  ⟨[], 21⟩,
  ⟨[], 2⟩,
  ⟨[28, 29], 4⟩,
  ⟨[4, 20], 24⟩,
  ⟨[4, 24], 13⟩,
  ⟨[13, 1], 12⟩,
  ⟨[24, 18], 11⟩,
  ⟨[12, 11], 31⟩,
  ⟨[31], 5⟩,
  ⟨[5], 8⟩,
  ⟨[8, 35], 6⟩,
  ⟨[26], 33⟩,
  ⟨[15, 19], 16⟩,
  ⟨[16, 36], 17⟩,
  ⟨[17, 26], 32⟩,
  ⟨[32, 33], 27⟩,
  ⟨[6, 27], 25⟩,
  ⟨[8, 7], 10⟩,
  ⟨[8, 0], 9⟩,
  ⟨[8, 21], 22⟩,
  ⟨[8, 2], 3⟩,
  ⟨[25, 10], 30⟩,
  ⟨[30, 9], 34⟩,
  ⟨[22, 3], 23⟩,
  ⟨[34, 23], 14⟩]
def assignment (a : Nat) : Bool := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 31, 33, 35, 36] : List Nat).contains a
theorem verdict : ¬ Entails rules 25 :=
  counterexample_sound (v := assignment) (by decide)
#print axioms verdict
end Replay
