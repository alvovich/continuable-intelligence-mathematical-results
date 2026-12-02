import WignerDilation.Support.TorusMoments
import WignerDilation.Support.PositiveDilation

/-! # Integer frequencies of binary outcomes -/

namespace WignerDilation.Support.BinaryFourierWeights

open scoped BigOperators ComplexOrder
open Matrix TorusFourier TorusMoments

noncomputable section

/-- Integer frequencies corresponding to the finite binary cube. -/
def frequency {d : Type*} (b : d → Bool) : d → ℤ := fun a => if b a then 1 else 0

end

end WignerDilation.Support.BinaryFourierWeights
