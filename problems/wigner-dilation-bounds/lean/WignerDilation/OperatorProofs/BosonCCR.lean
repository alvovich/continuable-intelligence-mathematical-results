import WignerDilation.OperatorProofs.BosonOccupations

/-! # Exact commutation on the finite occupation cutoff -/

namespace WignerDilation.OperatorProofs

open BigOperators Matrix BosonOccupation
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

private theorem weightedShiftGram {U V : Type*} [Fintype V] [DecidableEq V]
    (f g : U → V) (a b : U → ℂ) (x y : U) :
    ((Matrix.of (fun z w => if z = f w then a w else 0) : Matrix V U ℂ)ᴴ *
      (Matrix.of (fun z w => if z = g w then b w else 0) : Matrix V U ℂ)) x y =
      if f x = g y then star (a x) * b y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · simp only [conjTranspose_apply, of_apply, if_true, eq_self, mul_ite, mul_zero]
  · intro z _ hz
    simp [conjTranspose_apply, hz]
  · simp

/-- The coordinate injection into the next occupation cutoff is an isometry. -/
theorem bosonInclusion_gram :
    ((bosonInclusion : Matrix (BosonOccupation ι (p + 1)) (BosonOccupation ι p) ℂ)ᴴ *
      bosonInclusion (ι := ι) (p := p)) = 1 := by
  ext x y
  unfold bosonInclusion
  rw [weightedShiftGram]
  simp [Matrix.one_apply, BosonOccupation.widen_injective.eq_iff]

private theorem createGram (q r : ι) (x y : BosonOccupation ι p) :
    ((bosonCreate (p := p) q)ᴴ * bosonCreate (p := p) r) x y = if x.raise q = y.raise r then
      (Real.sqrt (x q + 1) : ℂ) * (Real.sqrt (y r + 1) : ℂ) else 0 := by
  unfold bosonCreate
  rw [weightedShiftGram]
  simp only [Complex.star_def, Complex.conj_ofReal]

private theorem annihilateGram (q r : ι) (x y : BosonOccupation ι p) :
    ((bosonAnnihilate (p := p) q)ᴴ * bosonAnnihilate (p := p) r) x y = if x.lower q = y.lower r then
      (Real.sqrt (x q) : ℂ) * (Real.sqrt (y r) : ℂ) else 0 := by
  unfold bosonAnnihilate
  rw [weightedShiftGram]
  simp only [Complex.star_def, Complex.conj_ofReal]

private theorem lower_eq_of_raise_eq_ne {q r : ι} (hqr : q ≠ r) {x y : BosonOccupation ι p}
    (h : x.raise q = y.raise r) : x.lower r = y.lower q := by
  apply BosonOccupation.ext
  intro k
  have hk := congrArg (fun n : BosonOccupation ι (p + 1) => n k) h
  by_cases hq : k = q
  · subst k
    rw [lower_other hqr, lower_self]
    rw [raise_self, raise_other hqr] at hk
    omega
  by_cases hr : k = r
  · subst k
    rw [lower_self, lower_other hqr.symm]
    rw [raise_other hqr.symm, raise_self] at hk
    omega
  simpa only [lower_other hq, lower_other hr, raise_other hq, raise_other hr] using hk

private theorem raise_eq_of_lower_eq_ne {q r : ι} (hqr : q ≠ r) {x y : BosonOccupation ι p}
    (hx : 0 < x r) (hy : 0 < y q) (h : x.lower r = y.lower q) : x.raise q = y.raise r := by
  apply BosonOccupation.ext
  intro k
  have hk := congrArg (fun n : BosonOccupation ι (p + 1) => n k) h
  by_cases hq : k = q
  · subst k
    rw [raise_self, raise_other hqr]
    rw [lower_other hqr, lower_self] at hk
    omega
  by_cases hr : k = r
  · subst k
    rw [raise_other hqr.symm, raise_self]
    rw [lower_self, lower_other hqr.symm] at hk
    omega
  simpa only [lower_other hq, lower_other hr, raise_other hq, raise_other hr] using hk

private theorem annihilateGram_self (q : ι) :
    ((bosonAnnihilate (p := p) q)ᴴ * bosonAnnihilate (p := p) q :
      Matrix (BosonOccupation ι p) _ ℂ) =
      diagonal (fun x => (x q : ℂ)) := by
  ext x y
  rw [annihilateGram, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst y
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg (x q))]
  rw [if_neg hxy]
  by_cases h : x.lower q = y.lower q
  · rw [if_pos h]
    by_cases hx : x q = 0
    · simp [hx]
    by_cases hy : y q = 0
    · simp [hy]
    exfalso
    apply hxy
    apply BosonOccupation.ext
    intro k
    have hk := congrArg (fun n : BosonOccupation ι (p + 1) => n k) h
    by_cases heq : k = q
    · subst k
      rw [lower_self, lower_self] at hk
      omega
    · simpa only [lower_other heq] using hk
  · exact if_neg h

/-- The exact CCR on the source, with each product taken through the larger cutoff. -/
theorem boson_create_annihilate_ccr (q r : ι) :
    ((bosonCreate (p := p) q)ᴴ * bosonCreate (p := p) r : Matrix (BosonOccupation ι p) _ ℂ) =
      (bosonAnnihilate (p := p) r)ᴴ * bosonAnnihilate (p := p) q + if q = r then 1 else 0 := by
  ext x y
  by_cases hqr : q = r
  · subst r
    rw [if_pos rfl, annihilateGram_self, createGram, Matrix.add_apply]
    by_cases hxy : x = y
    · subst y
      simp [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : 0 ≤ (x q : ℝ) + 1)]
    · have hn : x.raise q ≠ y.raise q := fun h => hxy (BosonOccupation.raise_injective q h)
      simp only [if_neg hn, Matrix.diagonal_apply, Matrix.one_apply, if_neg hxy, zero_add]
  rw [if_neg hqr, add_zero, createGram, annihilateGram]
  by_cases hc : x.raise q = y.raise r
  · rw [if_pos hc, if_pos (lower_eq_of_raise_eq_ne hqr hc)]
    have hx := congrArg (fun z : BosonOccupation ι (p + 1) => z r) hc
    have hy := congrArg (fun z : BosonOccupation ι (p + 1) => z q) hc
    rw [raise_other (Ne.symm hqr), raise_self] at hx
    rw [raise_self, raise_other hqr] at hy
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, ← hx, hy, mul_comm]
  rw [if_neg hc]
  by_cases hl : x.lower r = y.lower q
  · rw [if_pos hl]
    by_cases hx : x r = 0
    · simp [hx]
    by_cases hy : y q = 0
    · simp [hy]
    exact False.elim (hc (raise_eq_of_lower_eq_ne hqr (Nat.pos_of_ne_zero hx)
      (Nat.pos_of_ne_zero hy) hl))
  · exact (if_neg hl).symm

/-- The number operator is diagonal with entry equal to total occupation degree. -/
theorem boson_annihilate_sum_gram_eq :
    (∑ q : ι, (bosonAnnihilate (p := p) q)ᴴ * bosonAnnihilate (p := p) q :
      Matrix (BosonOccupation ι p) _ ℂ) =
      diagonal (fun x : BosonOccupation ι p => ((∑ q, x q : ℕ) : ℂ)) := by
  ext x y
  simp only [annihilateGram_self, Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs with h
  · simp
  · simp

/-- The finite number operator is bounded by the cutoff. -/
theorem boson_annihilate_sum_gram_le :
    (∑ q : ι, (bosonAnnihilate (p := p) q)ᴴ * bosonAnnihilate (p := p) q :
      Matrix (BosonOccupation ι p) _ ℂ) ≤
      (p : ℂ) • 1 := by
  rw [boson_annihilate_sum_gram_eq, ← sub_nonneg, smul_one_eq_diagonal, diagonal_sub,
    Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
  intro x
  change (0 : ℂ) ≤ (p : ℂ) - ((∑ q, x q : ℕ) : ℂ)
  exact sub_nonneg.mpr (by exact_mod_cast x.sum_le_cutoff)

end

end WignerDilation.OperatorProofs
