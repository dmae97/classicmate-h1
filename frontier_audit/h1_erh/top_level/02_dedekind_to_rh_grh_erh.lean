import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 b5323a9fbff665a6919323404d3917b412b99055b8e86812ba7035fb2cd4e618
-- Atoms starting at 0: AnalyticContinuationUniqueness, ArtinBrauerBridge, ArtinLCriticalLine, ContinuationQEqRiemannZeta, CyclotomicArtinRep, DedekindCriticalLine, DedekindERH, DirichletGRH, FullOpenAIERHResult, FunctionalEquation1MinusS, FunctionalReflNoPoles, FunctionalReflNonZero, GammaNoStripPoles, HeckeEulerFactorBridge, HeckeLCriticalLine, LFunctionCorollaries, MillenniumRH, NonVanishingReGe1, NontrivialZeroInOpenStrip, RHAndGRH, StripLowerGt0, StripUpperLt1, ThreeMillenniumHypotheses, UniqueIdealNormQ, ZetaZeroNeZero
def rules : List Rule := [⟨[], 23⟩,
  ⟨[], 17⟩,
  ⟨[], 9⟩,
  ⟨[], 12⟩,
  ⟨[], 24⟩,
  ⟨[], 4⟩,
  ⟨[], 0⟩,
  ⟨[], 13⟩,
  ⟨[], 1⟩,
  ⟨[], 5⟩,
  ⟨[5, 23], 3⟩,
  ⟨[17], 21⟩,
  ⟨[9, 12], 10⟩,
  ⟨[10, 24], 11⟩,
  ⟨[11, 17], 20⟩,
  ⟨[20, 21], 18⟩,
  ⟨[3, 18], 16⟩,
  ⟨[5, 4], 7⟩,
  ⟨[5, 0], 6⟩,
  ⟨[5, 13], 14⟩,
  ⟨[5, 1], 2⟩,
  ⟨[16, 7], 19⟩,
  ⟨[19, 6], 22⟩,
  ⟨[14, 2], 15⟩,
  ⟨[22, 15], 8⟩]
def evidence : List Rule := [⟨[], 5⟩,
  ⟨[], 23⟩,
  ⟨[5, 23], 3⟩,
  ⟨[], 9⟩,
  ⟨[], 12⟩,
  ⟨[9, 12], 10⟩,
  ⟨[], 24⟩,
  ⟨[10, 24], 11⟩,
  ⟨[], 17⟩,
  ⟨[11, 17], 20⟩,
  ⟨[17], 21⟩,
  ⟨[20, 21], 18⟩,
  ⟨[3, 18], 16⟩,
  ⟨[], 4⟩,
  ⟨[5, 4], 7⟩,
  ⟨[16, 7], 19⟩,
  ⟨[], 0⟩,
  ⟨[5, 0], 6⟩,
  ⟨[19, 6], 22⟩,
  ⟨[], 13⟩,
  ⟨[5, 13], 14⟩,
  ⟨[], 1⟩,
  ⟨[5, 1], 2⟩,
  ⟨[14, 2], 15⟩,
  ⟨[22, 15], 8⟩]
theorem verdict : Entails rules 8 :=
  proof_sound (steps := evidence) (by decide)
#print axioms verdict
end Replay
