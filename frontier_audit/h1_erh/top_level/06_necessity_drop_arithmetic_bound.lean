import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 6262e6415adecdaf6e8a61d954954e66224e745d2c3fecb6755188cd06ede8e1
-- Atoms starting at 0: AnalyticContinuationUniqueness, ArithmeticBoundCap5, ArtinBrauerBridge, ArtinLCriticalLine, ChebyshevPrimeExcess, ComparisonContradiction, ContinuationQEqRiemannZeta, CyclotomicArtinRep, DedekindCriticalLine, DedekindERH, DirichletGRH, EventualGainAboveB, EventualUpperCapB, ExcessAtSplitQ, FullOpenAIERHResult, FunctionalEquation1MinusS, FunctionalReflNoPoles, FunctionalReflNonZero, GainLowerBoundUnbounded, GammaNoStripPoles, HasDigitPrimes1e6, HeckeEulerFactorBridge, HeckeLCriticalLine, LFunctionCorollaries, LargeSplitPrimeQ, MillenniumRH, NonVanishingReGe1, NontrivialZeroInOpenStrip, OffCriticalLineZero, PrimeTarget, RHAndGRH, ScaleFilterOverlapContradiction, StripLowerGt0, StripUpperLt1, ThreeMillenniumHypotheses, UniqueIdealNormQ, ZetaZeroNeZero
def rules : List Rule := [⟨[], 28⟩,
  ⟨[], 29⟩,
  ⟨[], 20⟩,
  ⟨[], 18⟩,
  ⟨[], 35⟩,
  ⟨[], 26⟩,
  ⟨[], 15⟩,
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
def assignment (a : Nat) : Bool := ([0, 2, 4, 7, 11, 13, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 29, 32, 33, 35, 36] : List Nat).contains a
theorem verdict : ¬ Entails rules 25 :=
  counterexample_sound (v := assignment) (by decide)
#print axioms verdict
end Replay
