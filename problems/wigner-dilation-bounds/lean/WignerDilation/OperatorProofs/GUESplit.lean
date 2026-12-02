import WignerDilation.OperatorProofs.GUESkewProduct

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

/-- Boundary coordinate labels which involve the first row or column. -/
def gueBoundaryPred {n : ℕ} (p : Fin (n + 1) × Fin (n + 1)) : Prop :=
  p.1 = 0 ∨ p.2 = 0

instance gueBoundaryPred_decidable {n : ℕ} : DecidablePred (@gueBoundaryPred n) := fun p ↦
  inferInstanceAs (Decidable (p.1 = 0 ∨ p.2 = 0))

abbrev GUEBoundary (n : ℕ) := {p : Fin (n + 1) × Fin (n + 1) // gueBoundaryPred p}

private def tailIndices (n : ℕ) :
    (Fin n × Fin n) ≃ {p : Fin (n + 1) × Fin (n + 1) // ¬ gueBoundaryPred p} where
  toFun p := ⟨(p.1.succ, p.2.succ), by
    change ¬ (p.1.succ = 0 ∨ p.2.succ = 0)
    exact not_or.mpr ⟨p.1.succ_ne_zero, p.2.succ_ne_zero⟩⟩
  invFun p := (p.1.1.pred fun h ↦ p.2 (Or.inl h), p.1.2.pred fun h ↦ p.2 (Or.inr h))
  left_inv p := Prod.ext (Fin.pred_succ p.1 (h := p.1.succ_ne_zero))
    (Fin.pred_succ p.2 (h := p.2.succ_ne_zero))
  right_inv p := Subtype.ext (Prod.ext (Fin.succ_pred p.1.1 (fun h ↦ p.2 (Or.inl h)))
    (Fin.succ_pred p.1.2 (fun h ↦ p.2 (Or.inr h))))

/-- Literal trailing coordinates after deleting row and column zero. -/
def gueTailCoordinates {n : ℕ} (g : Fin (n + 1) × Fin (n + 1) → ℝ) : Fin n × Fin n → ℝ :=
  fun p ↦ g (p.1.succ, p.2.succ)

/-- Boundary and actual trailing coordinates split the independent product law. -/
theorem measurePreserving_gueBoundary_tail (n : ℕ) :
    MeasurePreserving (fun g : Fin (n + 1) × Fin (n + 1) → ℝ ↦
      ((fun p : GUEBoundary n ↦ g p.val), gueTailCoordinates g))
      (standardGaussianCoordinates (Fin (n + 1) × Fin (n + 1)))
      ((standardGaussianCoordinates (GUEBoundary n)).prod
        (standardGaussianCoordinates (Fin n × Fin n))) := by
  let e := tailIndices n
  let μ : Measure ℝ := gaussianReal 0 1
  unfold standardGaussianCoordinates
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (n + 1) × Fin (n + 1) ↦ μ)
    (gueBoundaryPred (n := n))
  have htail := measurePreserving_piCongrLeft (fun _ : Fin n × Fin n ↦ μ) e.symm
  have h := ((MeasurePreserving.id (Measure.pi fun _ : GUEBoundary n ↦ μ)).prod htail).comp hsplit
  convert h using 1
  funext g
  apply Prod.ext
  · rfl
  · funext p
    change g (p.1.succ, p.2.succ) =
      Equiv.piCongrLeft (fun _ : Fin n × Fin n ↦ ℝ) e.symm
        (fun q : {p : Fin (n + 1) × Fin (n + 1) // ¬ gueBoundaryPred p} ↦ g q.val) p
    simp only [Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
    simp [e, tailIndices]

/-- Deleting the first row and column changes only the explicit dimension normalization. -/
theorem gueMatrix_submatrix_succ {n : ℕ} (hn : 0 < n)
    (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
    (gueMatrix g).submatrix Fin.succ Fin.succ =
      (Real.sqrt (n / (n + 1) : ℝ)) • gueMatrix (gueTailCoordinates g) := by
  have hR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hR
  have hNp : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · apply Complex.ext <;>
      simp [gueMatrix, gueTailCoordinates, hij, hij.ne, Fin.succ_inj, Fin.succ_lt_succ_iff,
        Complex.real_smul, Real.sqrt_div hR.le] <;> field_simp
  · apply Complex.ext
    · simp [gueMatrix, gueTailCoordinates, Complex.real_smul, Real.sqrt_div hR.le]
      field_simp
    · simp [gueMatrix, Complex.real_smul]
  · apply Complex.ext <;>
      simp [gueMatrix, gueTailCoordinates, hji.ne', not_lt.mpr hji.le, Fin.succ_inj,
        Fin.succ_lt_succ_iff, Complex.real_smul, Real.sqrt_div hR.le] <;> field_simp

end

end WignerDilation.OperatorProofs
