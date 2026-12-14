import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 43cb3c8bda55b0604b88f88972c8103f8e214884205f9e82bd29b99b68d4dfd7
-- Atoms starting at 0: ActivationGainLaw, ArithmeticBoundCap5, EnvelopeLaw, ExtractionLaw, GaloisInvariantLabelBound, GlobalProductFormulaQBar, HighBridgeLaw, HighExtendedSensors, LowSensorsLaw, MaskLaw, ProductFormulaSensors, ResiduePriceJ, ThermalPressureLaw, TransferTheorem, UniformPricePair
def rules : List Rule := [⟨[], 9⟩,
  ⟨[], 2⟩,
  ⟨[], 10⟩,
  ⟨[], 13⟩,
  ⟨[], 6⟩,
  ⟨[], 3⟩,
  ⟨[], 5⟩,
  ⟨[], 11⟩,
  ⟨[9, 2], 12⟩,
  ⟨[12, 10], 0⟩,
  ⟨[0, 13], 8⟩,
  ⟨[8, 6], 7⟩,
  ⟨[7, 3], 4⟩,
  ⟨[5, 11], 14⟩,
  ⟨[4, 14], 1⟩]
def evidence : List Rule := [⟨[], 9⟩,
  ⟨[], 2⟩,
  ⟨[9, 2], 12⟩,
  ⟨[], 10⟩,
  ⟨[12, 10], 0⟩,
  ⟨[], 13⟩,
  ⟨[0, 13], 8⟩,
  ⟨[], 6⟩,
  ⟨[8, 6], 7⟩,
  ⟨[], 3⟩,
  ⟨[7, 3], 4⟩,
  ⟨[], 5⟩,
  ⟨[], 11⟩,
  ⟨[5, 11], 14⟩,
  ⟨[4, 14], 1⟩]
theorem verdict : Entails rules 1 :=
  proof_sound (steps := evidence) (by decide)
#print axioms verdict
end Replay
