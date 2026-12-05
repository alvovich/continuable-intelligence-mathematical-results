import Ehrhard.LemmaE
import SubsampledGaussian.Reduction

/-!
# The two conjectures
-/

set_option autoImplicit false

namespace SubsampledGaussian

/-- Conjecture 4.3 of Chua et al.: one crossing for every `σ > 0` and `T > 1`. -/
theorem main_crossing : StatementCrossing :=
  statementCrossing_of_lemmaE Ehrhard.lemmaE

/-- Conjecture 12 of Lebeda et al.: the remove curve dominates the add curve. -/
theorem main_addRemove : StatementAddRemove :=
  statementAddRemove_of_lemmaE Ehrhard.lemmaE

/-- The crossing point is positive and the curves agree there. -/
theorem exists_crossing {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 1 < T) :
    ∃ e, 0 < e ∧ deltaD σ e = deltaP σ T e ∧ Separates σ T e e :=
  exists_crossing_of_lemmaE Ehrhard.lemmaE hσ hT

/-- Exactly one `ε ≥ 0` has `δ_D(ε) = δ_P(ε)`. -/
theorem existsUnique_crossing {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 1 < T) :
    ∃! ε, 0 ≤ ε ∧ deltaD σ ε = deltaP σ T ε :=
  existsUnique_crossing_of_lemmaE Ehrhard.lemmaE hσ hT

end SubsampledGaussian
