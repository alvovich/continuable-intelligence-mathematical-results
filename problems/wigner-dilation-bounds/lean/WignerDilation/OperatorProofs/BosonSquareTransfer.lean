import WignerDilation.OperatorProofs.BosonCCR
import WignerDilation.OperatorProofs.BosonSquare
import Mathlib.Analysis.CStarAlgebra.Matrix

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The growing recurrence agrees with each containing square truncation -/

namespace WignerDilation.OperatorProofs

open BigOperators Matrix BosonOccupation
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] {p : ℕ}

private theorem mul_inclusion_apply {J : Type*} (M : Matrix J (BosonOccupation ι (p + 1)) ℂ)
    (j : J) (x : BosonOccupation ι p) :
    (M * bosonInclusion (ι := ι) (p := p) : Matrix J (BosonOccupation ι p) ℂ) j x =
      M j x.widen := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x.widen]
  · simp [bosonInclusion]
  · intro y _ hy
    simp [bosonInclusion, hy]
  · simp

private theorem inclusion_adjoint_mul_apply {J : Type*}
    (M : Matrix (BosonOccupation ι (p + 1)) J ℂ) (x : BosonOccupation ι p) (j : J) :
    ((bosonInclusion (p := p) (ι := ι))ᴴ * M) x j = M x.widen j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x.widen]
  · simp [bosonInclusion]
  · intro y _ hy
    simp [bosonInclusion, hy]
  · simp

private theorem raise_widen (q : ι) (x : BosonOccupation ι p) :
    x.widen.raise q = (x.raise q).widen := by
  apply BosonOccupation.ext
  intro k
  rfl

private theorem compressed_create_grow (q : ι) :
    ((bosonInclusion (ι := ι) (p := p + 1))ᴴ * bosonCreate q) * bosonInclusion =
      bosonCreate (p := p) q := by
  ext y x
  rw [mul_inclusion_apply, inclusion_adjoint_mul_apply]
  change (if y.widen = x.widen.raise q then (Real.sqrt (x q + 1) : ℂ) else 0) =
    if y = x.raise q then (Real.sqrt (x q + 1) : ℂ) else 0
  rw [raise_widen]
  simp only [BosonOccupation.widen_injective.eq_iff]

private theorem lower_of_raise_eq {q : ι} {y : BosonOccupation ι (p + 1)}
    {x : BosonOccupation ι p} (he : y.raise q = x.widen.widen) :
    y = x.lower q ∧ y q + 1 = x q := by
  have hq : y q + 1 = x q := by
    simpa only [raise_self, widen_apply] using
      congrArg (fun t : BosonOccupation ι (p + 2) => t q) he
  refine ⟨BosonOccupation.ext (fun k => ?_), hq⟩
  by_cases hk : k = q
  · subst k
    rw [lower_self]
    omega
  simpa only [raise_other hk, lower_other hk, widen_apply] using
    congrArg (fun t : BosonOccupation ι (p + 2) => t k) he

private theorem raise_eq_of_lower {q : ι} {y : BosonOccupation ι (p + 1)}
    {x : BosonOccupation ι p} (hx : 0 < x q) (hy : y = x.lower q) :
    y.raise q = x.widen.widen := by
  subst y
  apply BosonOccupation.ext
  intro k
  by_cases hk : k = q
  · subst k
    rw [raise_self, lower_self, widen_apply, widen_apply]
    omega
  simp only [raise_other hk, lower_other hk, widen_apply]

private theorem compressed_annihilate_grow (q : ι) :
    ((bosonCreate (p := p + 1) q)ᴴ * bosonInclusion) * bosonInclusion =
      bosonAnnihilate (p := p) q := by
  ext y x
  rw [mul_inclusion_apply, mul_inclusion_apply]
  simp only [conjTranspose_apply, bosonCreate, Matrix.of_apply, bosonAnnihilate,
    Complex.star_def]
  by_cases he : x.widen.widen = y.raise q
  · obtain ⟨hy, hz⟩ := lower_of_raise_eq he.symm
    rw [if_pos he, if_pos hy]
    have hzR : (y q : ℝ) + 1 = (x q : ℝ) := by exact_mod_cast hz
    rw [Complex.conj_ofReal, hzR]
  rw [if_neg he]
  by_cases hy : y = x.lower q
  · rw [if_pos hy]
    have hx : x q = 0 := by
      by_contra h
      exact he (raise_eq_of_lower (Nat.pos_of_ne_zero h) hy).symm
    simp [hx]
  · simp only [if_neg hy, map_zero]

/-- The smaller-to-larger step is the containing square compression restricted to the source. -/
theorem bosonSquare_mul_inclusion (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) (p : ℕ) :
    bosonSquare C B (p + 1) * ((1 : Matrix I I ℂ) ⊗ₖ bosonInclusion (ι := ι) (p := p)) =
      bosonStep C B p := by
  simp only [bosonSquare, bosonStep, Matrix.add_mul, Matrix.sum_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, compressed_create_grow, compressed_annihilate_grow,
    Matrix.kronecker_add]

/-- The rectangular step is bounded by the containing square compression. -/
theorem norm_bosonStep_le_square [Nonempty I]
    (C : Matrix I I ℂ) (B : ι → Matrix I I ℂ) (p : ℕ) :
    ‖bosonStep C B p‖ ≤ ‖bosonSquare C B (p + 1)‖ := by
  let J : Matrix (I × BosonOccupation ι (p + 1)) (I × BosonOccupation ι p) ℂ :=
    (1 : Matrix I I ℂ) ⊗ₖ bosonInclusion
  have JJ : Jᴴ * J = 1 := by
    simp [J, Matrix.conjTranspose_kronecker, ← mul_kronecker_mul, bosonInclusion_gram]
  have hJ : ‖J‖ ≤ 1 := by
    let : Nonempty (BosonOccupation ι p) := ⟨BosonOccupation.vacuum p⟩
    have hs := Matrix.l2_opNorm_conjTranspose_mul_self J
    rw [JJ, CStarRing.norm_one] at hs
    nlinarith [norm_nonneg J]
  rw [← bosonSquare_mul_inclusion]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hJ)

end

end WignerDilation.OperatorProofs
