import LipSDPExactness.Attained

set_option autoImplicit false

/-!
# The main theorem
-/

namespace LipSDPExactness

/-- LipSDP-Neuron is exact on ReLU networks with balanced weights. -/
theorem main : Statement := fun _ _ W hW =>
  ⟨isGLB_of_balanced hW,
    ⟨lipschitz_of_balanced hW, activeBias W, isLeast_of_le hW (norm_le_active W)⟩,
    fun hn b => isLeast_of_le hW (norm_le_of_nonneg hn b),
    attained_of_balanced hW⟩

end LipSDPExactness
