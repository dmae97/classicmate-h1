import Horn
open Horn
namespace Replay
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
-- H1.2 12c2ee1a297d273df8a29d7a0783521248d673a711eaf35e1dcc85aae3fb387a
-- Atoms starting at 0: ActivationGainLaw, ArithmeticBoundCap5, EnvelopeLaw, ExtractionLaw, GaloisInvariantLabelBound, GlobalProductFormulaQBar, HighBridgeLaw, HighExtendedSensors, LowSensorsLaw, MaskLaw, ProductFormulaSensors, ResiduePriceJ, ThermalPressureLaw, TransferTheorem, UniformPricePair
def rules : List Rule := [⟨[], 9⟩,
  ⟨[], 2⟩,
  ⟨[], 10⟩,
  ⟨[], 13⟩,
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
def assignment (a : Nat) : Bool := ([0, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14] : List Nat).contains a
theorem verdict : ¬ Entails rules 1 :=
  counterexample_sound (v := assignment) (by decide)
#print axioms verdict
end Replay
