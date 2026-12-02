import WignerDilation.OperatorProofs.GUEHouseholder
import WignerDilation.OperatorProofs.GUESkewProduct

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix MeasureTheory
open scoped BigOperators

noncomputable section

private def columnPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

private theorem norm_columnPhase (z : ℂ) : ‖columnPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [columnPhase, hz]
  · rw [columnPhase, if_neg hz, Complex.norm_div, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr hz)

private theorem conj_columnPhase_mul (z : ℂ) :
    star (columnPhase z) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [columnPhase, hz]
  · have hr : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
    rw [columnPhase, if_neg hz]
    change (starRingEnd ℂ) (z / (‖z‖ : ℂ)) * z = _
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.sq_norm, Complex.ofReal_pow]
    field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Column phase times the true Euclidean norm. -/
def complexColumnAnchor (j : ι) (b : ι → ℂ) : ℂ :=
  columnPhase (b j) * (Real.sqrt (∑ i, ‖b i‖ ^ 2) : ℂ)

private def complexColumnNormal (j : ι) (b : ι → ℂ) : ι → ℂ :=
  b + Pi.single j (complexColumnAnchor j b)

/-- Measurable choice of complex Householder rotation into the axis of coordinate (j). -/
def complexColumnRotation (j : ι) (b : ι → ℂ) : Matrix ι ι ℂ :=
  complexHouseholder (complexColumnNormal j b)

omit [DecidableEq ι] in
/-- The surviving entry has exactly the original Euclidean norm. -/
theorem norm_complexColumnAnchor (j : ι) (b : ι → ℂ) :
    ‖complexColumnAnchor j b‖ ^ 2 = ∑ i, ‖b i‖ ^ 2 := by
  rw [complexColumnAnchor, norm_mul, norm_columnPhase, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖b i‖)]

private theorem complexColumnNormal_dotProduct (j : ι) (b : ι → ℂ) :
    2 * (star (complexColumnNormal j b) ⬝ᵥ b) =
      star (complexColumnNormal j b) ⬝ᵥ complexColumnNormal j b := by
  let a := complexColumnAnchor j b
  have hA : star a * a = star b ⬝ᵥ b := by
    change (starRingEnd ℂ) a * a = _
    have h := norm_complexColumnAnchor j b
    rw [Complex.sq_norm] at h
    rw [← Complex.normSq_eq_conj_mul_self, star_dotProduct_self, h]
  have hCross : star a * b j = star (b j) * a := by
    let r := Real.sqrt (∑ i, ‖b i‖ ^ 2)
    have h : star a * b j = (r : ℂ) * (‖b j‖ : ℂ) := by
      change star (columnPhase (b j) * (r : ℂ)) * b j = _
      rw [star_mul, mul_assoc, conj_columnPhase_mul]
      change (starRingEnd ℂ) (r : ℂ) * (‖b j‖ : ℂ) = _
      rw [Complex.conj_ofReal]
    have h' := congrArg (starRingEnd ℂ) h
    change (starRingEnd ℂ) ((starRingEnd ℂ) a * b j) =
      (starRingEnd ℂ) ((r : ℂ) * (‖b j‖ : ℂ)) at h'
    rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_ofReal,
      mul_comm a] at h'
    exact h.trans h'.symm
  have hStar : star (complexColumnNormal j b) = star b + Pi.single j (star a) := by
    unfold complexColumnNormal
    rw [star_add, Pi.star_single]
  have hNormal : complexColumnNormal j b = b + Pi.single j a := rfl
  rw [hStar, hNormal]
  simp only [add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same, hCross]
  rw [add_mul, hA]
  simp only [Pi.star_apply]
  ring

/-- Applying the chosen rotation actually eliminates every entry except the first chosen axis. -/
theorem complexColumnRotation_mulVec (j : ι) (b : ι → ℂ) :
    complexColumnRotation j b *ᵥ b = -Pi.single j (complexColumnAnchor j b) := by
  unfold complexColumnRotation
  rw [complexHouseholder_mulVec_of_half _ _ (complexColumnNormal_dotProduct j b)]
  simp [complexColumnNormal]

/-- The chosen column rotation is unitary for every column, including zero. -/
theorem complexColumnRotation_unitary (j : ι) (b : ι → ℂ) :
    (complexColumnRotation j b)ᴴ * complexColumnRotation j b = 1 ∧
      complexColumnRotation j b * (complexColumnRotation j b)ᴴ = 1 :=
  complexHouseholder_unitary (complexColumnNormal j b)

private theorem measurable_columnPhase : Measurable columnPhase := by
  unfold columnPhase
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- The Householder column rotation is Borel measurable in every matrix entry. -/
theorem measurable_complexColumnRotation_entry (j i k : ι) :
    Measurable (fun b : ι → ℂ ↦ complexColumnRotation j b i k) := by
  have hB (l : ι) : Measurable (fun b : ι → ℂ ↦ b l) := measurable_pi_apply l
  have hN : Measurable (fun b : ι → ℂ ↦ Real.sqrt (∑ l, ‖b l‖ ^ 2)) := by fun_prop
  have hP : Measurable (fun b : ι → ℂ ↦ columnPhase (b j)) :=
    measurable_columnPhase.comp (hB j)
  have hA : Measurable (fun b : ι → ℂ ↦ complexColumnAnchor j b) := by
    unfold complexColumnAnchor
    fun_prop
  have hNormal (l : ι) : Measurable (fun b : ι → ℂ ↦ complexColumnNormal j b l) := by
    simp only [complexColumnNormal, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  change Measurable (fun b : ι → ℂ ↦ (1 : Matrix ι ι ℂ) i k -
    (2 / (star (complexColumnNormal j b) ⬝ᵥ complexColumnNormal j b)) *
      (complexColumnNormal j b i * star (complexColumnNormal j b k)))
  simp only [dotProduct, Pi.star_apply]
  fun_prop

end

end WignerDilation.OperatorProofs
