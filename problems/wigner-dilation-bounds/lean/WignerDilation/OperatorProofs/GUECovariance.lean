import WignerDilation.OperatorProofs.GUEColumn

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix

private theorem sum_indicator_mul_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (c d : ℂ) :
    ∑ p, (if p = a then c else 0) * (if p = b then d else 0) =
      if a = b then c * d else 0 := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_zero]
  by_cases h : a = b <;> simp [h, eq_comm (a := b)]

/-- Entries of a literal GUE coefficient in the normalized real Gaussian coordinates. -/
noncomputable def gueEntryCoeff {N : ℕ} (p : Fin N × Fin N) (i j : Fin N) : ℂ :=
  if i = j then
    if p = (i, i) then (Real.sqrt N : ℂ)⁻¹ else 0
  else if i < j then
    (if p = (i, j) then (Real.sqrt (2 * N) : ℂ)⁻¹ else 0) +
      (if p = (j, i) then Complex.I * (Real.sqrt (2 * N) : ℂ)⁻¹ else 0)
  else
    (if p = (j, i) then (Real.sqrt (2 * N) : ℂ)⁻¹ else 0) +
      (if p = (i, j) then -Complex.I * (Real.sqrt (2 * N) : ℂ)⁻¹ else 0)

/-- The coefficient formula retains the literal normalization and both triangular cases. -/
theorem gueMatrix_entry_eq_sum_coeff {N : ℕ} (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    gueMatrix g i j = ∑ p, (g p : ℂ) * gueEntryCoeff p i j := by
  have split {u v : Fin N} (c d : ℂ) :
      (∑ p, (g p : ℂ) *
        ((if p = (u, v) then c else 0) + if p = (v, u) then d else 0)) =
        (g (u, v) : ℂ) * c + (g (v, u) : ℂ) * d := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [gueMatrix, gueEntryCoeff, if_neg h.ne, if_pos h, split]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] <;> ring
  · simp only [gueMatrix, gueEntryCoeff, if_true, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_mul_inv]
  · simp only [gueMatrix, gueEntryCoeff, if_neg h.ne', if_neg (not_lt.mpr h.le), split]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.neg_re, Complex.neg_im] <;> ring

private theorem gueEntryCoeff_support {N : ℕ} (p : Fin N × Fin N) (i j : Fin N)
    (h₁ : p ≠ (i, j)) (h₂ : p ≠ (j, i)) :
    gueEntryCoeff p i j = 0 := by
  by_cases h : i = j
  · subst j
    simp [gueEntryCoeff, h₁]
  · by_cases hij : i < j <;> simp [gueEntryCoeff, h, hij, h₁, h₂]

private theorem coeff_scale_mul_self {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ)⁻¹ * (Real.sqrt x : ℂ)⁻¹ = (x : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hx]

private theorem coeff_I_mul_self (z : ℂ) : (Complex.I * z) * (Complex.I * z) = -(z * z) := by
  calc
    _ = Complex.I ^ 2 * (z * z) := by ring
    _ = _ := by simp

private theorem coeff_offdiag_self {N : ℕ} (i j : Fin N) (hn : i ≠ j) :
    ∑ p, gueEntryCoeff p i j * gueEntryCoeff p i j = 0 := by
  have h₁ : (i, j) ≠ (j, i) := by simp [hn]
  have h₂ : (j, i) ≠ (i, j) := h₁.symm
  by_cases h : i < j
  · simp only [gueEntryCoeff, if_neg hn, if_pos h, add_mul, mul_add,
      Finset.sum_add_distrib, sum_indicator_mul_indicator, if_true, if_neg h₁, if_neg h₂,
      add_zero, zero_add, coeff_I_mul_self, add_neg_cancel]
  · simp only [gueEntryCoeff, if_neg hn, if_neg h, add_mul, mul_add,
      Finset.sum_add_distrib, sum_indicator_mul_indicator, if_true, if_neg h₁, if_neg h₂,
      add_zero, zero_add, neg_mul, mul_neg, neg_neg, coeff_I_mul_self, add_neg_cancel]

private theorem coeff_offdiag_reverse {N : ℕ} (i j : Fin N) (hn : i ≠ j) :
    ∑ p, gueEntryCoeff p i j * gueEntryCoeff p j i = (N : ℂ)⁻¹ := by
  have h₁ : (i, j) ≠ (j, i) := by simp [hn]
  have h₂ : (j, i) ≠ (i, j) := h₁.symm
  have scale : 2 * ((2 * N : ℝ) : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    push_cast
    rw [mul_inv, ← mul_assoc]
    norm_num
  by_cases h : i < j
  · have h' := not_lt.mpr h.le
    simp only [gueEntryCoeff, if_neg hn, if_neg hn.symm, if_pos h, if_neg h', add_mul, mul_add,
      Finset.sum_add_distrib, sum_indicator_mul_indicator, if_true, if_neg h₁, if_neg h₂,
      add_zero, zero_add, neg_mul, mul_neg, coeff_I_mul_self, neg_neg]
    rw [coeff_scale_mul_self (by positivity), ← two_mul, scale]
  · have h' := lt_of_le_of_ne (le_of_not_gt h) hn.symm
    simp only [gueEntryCoeff, if_neg hn, if_neg hn.symm, if_pos h', if_neg h, add_mul, mul_add,
      Finset.sum_add_distrib, sum_indicator_mul_indicator, if_true, if_neg h₁, if_neg h₂,
      add_zero, zero_add, neg_mul, coeff_I_mul_self, neg_neg]
    rw [coeff_scale_mul_self (by positivity), ← two_mul, scale]

/-- The exact unconjugated Wick coefficient of two entries of the same GUE matrix. -/
theorem sum_gueEntryCoeff_mul {N : ℕ} (i j k l : Fin N) :
    ∑ p, gueEntryCoeff p i j * gueEntryCoeff p k l =
      if i = l ∧ j = k then (N : ℂ)⁻¹ else 0 := by
  by_cases hs : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := hs
    by_cases h : i = j
    · subst j
      simp only [gueEntryCoeff, if_true, sum_indicator_mul_indicator, and_self,
        coeff_scale_mul_self (by positivity : 0 ≤ (N : ℝ)), Complex.ofReal_natCast]
    · rw [coeff_offdiag_self i j h, if_neg (fun p ↦ h p.1)]
  · by_cases ht : i = l ∧ j = k
    · obtain ⟨rfl, rfl⟩ := ht
      rw [if_pos ⟨rfl, rfl⟩]
      exact coeff_offdiag_reverse i j (fun h ↦ hs ⟨h, h.symm⟩)
    · rw [if_neg ht]
      apply Finset.sum_eq_zero
      intro p _
      by_cases hp : p = (i, j) ∨ p = (j, i)
      · have hkl : p ≠ (k, l) := by
          rintro rfl
          rcases hp with hp | hp
          · exact hs ⟨congrArg Prod.fst hp.symm, congrArg Prod.snd hp.symm⟩
          · exact ht ⟨congrArg Prod.snd hp.symm, congrArg Prod.fst hp.symm⟩
        have hlk : p ≠ (l, k) := by
          rintro rfl
          rcases hp with hp | hp
          · exact ht ⟨congrArg Prod.fst hp.symm, congrArg Prod.snd hp.symm⟩
          · exact hs ⟨congrArg Prod.snd hp.symm, congrArg Prod.fst hp.symm⟩
        rw [gueEntryCoeff_support p k l hkl hlk, mul_zero]
      · exact mul_eq_zero_of_left (gueEntryCoeff_support p i j (not_or.mp hp).1 (not_or.mp hp).2) _

end WignerDilation.OperatorProofs
