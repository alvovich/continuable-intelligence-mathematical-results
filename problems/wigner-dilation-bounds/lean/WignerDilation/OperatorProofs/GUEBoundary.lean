import WignerDilation.OperatorProofs.GUESplit
import WignerDilation.OperatorProofs.GUEColumnElimination
import WignerDilation.OperatorProofs.ChiSquareUpperEdge

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ProbabilityTheory

noncomputable section

/-- The standard real coordinate of the top diagonal of the matrix. -/
def gueDiagonalIndex (n : ℕ) : GUEBoundary n := ⟨(0, 0), Or.inl rfl⟩

/-- Real and imaginary coordinate labels of the strict first column. -/
def gueEdgeIndex {n : ℕ} (p : Fin n × Bool) : GUEBoundary n :=
  ⟨if p.2 then (p.1.succ, 0) else (0, p.1.succ), by
    cases p.2 <;> simp [gueBoundaryPred]⟩

theorem gueEdgeIndex_injective (n : ℕ) : Function.Injective (@gueEdgeIndex n) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hv := congrArg Subtype.val h
  cases a <;> cases b <;> simp_all [gueEdgeIndex, Fin.succ_ne_zero]

/-- The exact sub-column obtained from the boundary coordinates of the input. -/
def gueBoundaryColumn {n : ℕ} (g : GUEBoundary n → ℝ) (i : Fin n) : ℂ :=
  ⟨g (gueEdgeIndex (i, false)) / Real.sqrt (2 * (n + 1 : ℕ)),
    -(g (gueEdgeIndex (i, true)) / Real.sqrt (2 * (n + 1 : ℕ)))⟩

theorem gueBoundaryColumn_eq {n : ℕ} (g : Fin (n + 1) × Fin (n + 1) → ℝ)
    (i : Fin n) :
    gueBoundaryColumn (fun p : GUEBoundary n ↦ g p.val) i = gueMatrix g i.succ 0 := by
  simp [gueBoundaryColumn, gueEdgeIndex, gueMatrix, i.succ_ne_zero,
    not_lt.mpr (Fin.zero_le _), Nat.cast_succ]

theorem gueMatrix_topDiag {n : ℕ} (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
    gueMatrix g 0 0 = ((g (0, 0) / Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) := by
  simp [gueMatrix]

theorem measurable_gueBoundaryColumn (n : ℕ) :
    Measurable (gueBoundaryColumn (n := n)) := by
  apply measurable_pi_lambda
  intro i
  unfold gueBoundaryColumn
  have h : (fun g : GUEBoundary n → ℝ ↦
      Complex.mk (g (gueEdgeIndex (i, false)) / Real.sqrt (2 * (n + 1 : ℕ)))
        (-(g (gueEdgeIndex (i, true)) / Real.sqrt (2 * (n + 1 : ℕ))))) =
      fun g ↦ Complex.ofReal (g (gueEdgeIndex (i, false)) / Real.sqrt (2 * (n + 1 : ℕ))) +
        Complex.ofReal (-(g (gueEdgeIndex (i, true)) / Real.sqrt (2 * (n + 1 : ℕ)))) *
          Complex.I := by
    funext g
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  rw [h]
  fun_prop

/-- The squared Euclidean norm of the boundary column is exactly the sum of
its (2n) independent real coordinate squares divided by (2(n+1)). -/
theorem norm_sq_gueBoundaryColumn {n : ℕ} (g : GUEBoundary n → ℝ) :
    (∑ i, ‖gueBoundaryColumn g i‖ ^ 2) =
      (∑ p : Fin n × Bool, g (gueEdgeIndex p) ^ 2) / (2 * ((n + 1 : ℕ) : ℝ)) := by
  rw [Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm]
  simp only [gueBoundaryColumn, Complex.normSq_apply, ← pow_two, neg_sq, Fintype.sum_bool,
    div_pow, Nat.cast_add, Nat.cast_one, Real.sq_sqrt (by positivity : 0 ≤ 2 * ((n : ℝ) + 1))]
  rw [add_div, add_comm]

/-- The strict first column of the literal Gaussian matrix has independent standard
Gaussian coordinates indexed by the actual (2n) off-diagonal labels. -/
theorem gaussianLaw_gueEdgeCoordinates (n : ℕ) :
    (iIndepFun (fun (p : Fin n × Bool) (g : GUEBoundary n → ℝ) ↦ g (gueEdgeIndex p))
      (standardGaussianCoordinates (GUEBoundary n))) ∧
    ∀ p : Fin n × Bool, HasLaw (fun (g : GUEBoundary n → ℝ) ↦ g (gueEdgeIndex p))
      (gaussianReal 0 1) (standardGaussianCoordinates (GUEBoundary n)) := by
  unfold standardGaussianCoordinates
  constructor
  · have h := iIndepFun_pi (X := fun _ : GUEBoundary n ↦ id)
      (μ := fun _ ↦ gaussianReal 0 1) (fun _ ↦ aemeasurable_id)
    exact h.precomp (gueEdgeIndex_injective n)
  · intro p
    exact ⟨(measurable_pi_apply _).aemeasurable,
      (measurePreserving_eval (fun _ : GUEBoundary n ↦ gaussianReal 0 1) (gueEdgeIndex p)).map_eq⟩

end

end WignerDilation.OperatorProofs
