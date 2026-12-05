import CyclicSignPPT.Core
import CyclicSignPPT.Psd

/-! # Covariant maps: the first rows -/

set_option autoImplicit false

namespace CyclicSignPPT

open Matrix
open scoped ComplexOrder ComplexConjugate

variable {Φ Ψ : Mat →ₗ[ℂ] Mat}

/-- The entries of the images of the matrix units. -/
def ent (Φ : Mat →ₗ[ℂ] Mat) (i j k l : ZMod 4) : ℂ := Φ (Matrix.single i j 1) k l

theorem choi_apply (Φ : Mat →ₗ[ℂ] Mat) (i j k l : ZMod 4) :
    choi Φ (i, k) (j, l) = ent Φ i j k l := rfl

theorem signedShift_apply (s : ZMod 4) (ε : ZMod 4 → ℤˣ) (i j : ZMod 4) :
    signedShift s ε i j = if j = i - s then ((ε i : ℤ) : ℂ) else 0 := by
  simp only [signedShift, Matrix.of_apply, eq_sub_iff_add_eq, eq_comm]

theorem conj_apply (s : ZMod 4) (ε : ZMod 4 → ℤˣ) (X : Mat) (i j : ZMod 4) :
    (signedShift s ε * X * (signedShift s ε)ᵀ) i j =
      ((ε i : ℤ) : ℂ) * ((ε j : ℤ) : ℂ) * X (i - s) (j - s) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedShift_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem conj_single (s : ZMod 4) (ε : ZMod 4 → ℤˣ) (a b : ZMod 4) :
    signedShift s ε * Matrix.single a b 1 * (signedShift s ε)ᵀ =
      (((ε (a + s) : ℤ) : ℂ) * ((ε (b + s) : ℤ) : ℂ)) • Matrix.single (a + s) (b + s) (1 : ℂ) := by
  ext i j
  rw [conj_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h : a = i - s ∧ b = j - s
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h, if_neg, mul_zero, mul_zero]
    rintro ⟨h1, h2⟩
    exact h ⟨by rw [← h1, add_sub_cancel_right], by rw [← h2, add_sub_cancel_right]⟩

theorem ent_covariant (h : CyclicSignCovariant Φ) (s : ZMod 4) (ε : ZMod 4 → ℤˣ)
    (a b k l : ZMod 4) :
    ((ε (a + s) : ℤ) : ℂ) * ((ε (b + s) : ℤ) : ℂ) * ent Φ (a + s) (b + s) k l =
      ((ε k : ℤ) : ℂ) * ((ε l : ℤ) : ℂ) * ent Φ a b (k - s) (l - s) := by
  have h1 := congrFun (congrFun (h s ε (Matrix.single a b 1)) k) l
  rw [conj_single, map_smul, Matrix.smul_apply, smul_eq_mul, conj_apply] at h1
  exact h1

/-- The Choi matrix of a covariant map is invariant under `U ⊗ U` for every `U` of `CDO(4)`
(Definition IV.3 of arXiv:2501.04786v2), entry by entry. -/
theorem choi_invariant (h : CyclicSignCovariant Φ) (s : ZMod 4) (ε : ZMod 4 → ℤˣ)
    (a b c d : ZMod 4) :
    ((ε (a + s) : ℤ) : ℂ) * ((ε (c + s) : ℤ) : ℂ) * choi Φ (a + s, b + s) (c + s, d + s) =
      ((ε (b + s) : ℤ) : ℂ) * ((ε (d + s) : ℤ) : ℂ) * choi Φ (a, b) (c, d) := by
  have h1 := ent_covariant h s ε a c (b + s) (d + s)
  rw [add_sub_cancel_right, add_sub_cancel_right] at h1
  exact h1

theorem ent_shift (h : CyclicSignCovariant Φ) (s a b k l : ZMod 4) :
    ent Φ (a + s) (b + s) (k + s) (l + s) = ent Φ a b k l := by
  have h1 := ent_covariant h s 1 a b (k + s) (l + s)
  simpa using h1

theorem signs_pair : ∀ a b k l : ZMod 4,
    (∀ ε : ZMod 4 → ℤˣ, ε a * ε b = ε k * ε l) →
      (a = b ∧ k = l) ∨ (a = k ∧ b = l) ∨ (a = l ∧ b = k) := by
  decide +kernel

theorem ent_eq_zero (h : CyclicSignCovariant Φ) {a b k l : ZMod 4}
    (hn : ¬ ((a = b ∧ k = l) ∨ (a = k ∧ b = l) ∨ (a = l ∧ b = k))) : ent Φ a b k l = 0 := by
  by_contra hne
  refine hn (signs_pair a b k l fun ε => ?_)
  have h1 := ent_covariant h 0 ε a b k l
  simp only [add_zero, sub_zero] at h1
  have h2 := mul_right_cancel₀ hne h1
  have h3 : (((ε a * ε b : ℤˣ) : ℤ) : ℂ) = (((ε k * ε l : ℤˣ) : ℤ) : ℂ) := by
    push_cast
    exact h2
  exact Units.ext (by exact_mod_cast h3)

/-- The first rows of the three circulant matrices. -/
def rowA (Φ : Mat →ₗ[ℂ] Mat) (m : ZMod 4) : ℂ := ent Φ 0 0 m m

/-- The second row. -/
def rowB (Φ : Mat →ₗ[ℂ] Mat) (m : ZMod 4) : ℂ := ent Φ m 0 m 0

/-- The third row. -/
def rowC (Φ : Mat →ₗ[ℂ] Mat) (m : ZMod 4) : ℂ := ent Φ m 0 0 m

theorem ent_a (h : CyclicSignCovariant Φ) (i k : ZMod 4) : ent Φ i i k k = rowA Φ (k - i) := by
  have h1 := ent_shift h i 0 0 (k - i) (k - i)
  rwa [zero_add, sub_add_cancel] at h1

theorem ent_b (h : CyclicSignCovariant Φ) (i j : ZMod 4) : ent Φ i j i j = rowB Φ (i - j) := by
  have h1 := ent_shift h j (i - j) 0 (i - j) 0
  rwa [zero_add, sub_add_cancel] at h1

theorem ent_c (h : CyclicSignCovariant Φ) (i j : ZMod 4) : ent Φ i j j i = rowC Φ (i - j) := by
  have h1 := ent_shift h j (i - j) 0 0 (i - j)
  rwa [zero_add, sub_add_cancel] at h1

theorem choi_eq (h : CyclicSignCovariant Φ) : choi Φ = tri (rowA Φ) (rowB Φ) (rowC Φ) := by
  ext x y
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := y
  rw [choi_apply]
  simp only [tri, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · obtain ⟨rfl, rfl⟩ := h1
    exact ent_a h i k
  · obtain ⟨rfl, rfl⟩ := h2
    exact ent_b h i j
  · obtain ⟨rfl, rfl⟩ := h3
    exact ent_c h i k
  · refine ent_eq_zero h ?_
    rintro (e | e | e)
    · exact h1 e
    · exact h2 e
    · exact h3 ⟨e.1, e.2.symm⟩

/-! ### Compositions -/

theorem covariant_comp (h : CyclicSignCovariant Φ) (h' : CyclicSignCovariant Ψ) :
    CyclicSignCovariant (Φ ∘ₗ Ψ) := by
  intro s ε X
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h' s ε X, h s ε]

theorem ent_comp (Φ Ψ : Mat →ₗ[ℂ] Mat) (i j k l : ZMod 4) :
    ent (Φ ∘ₗ Ψ) i j k l = ∑ x : ZMod 4 × ZMod 4, ent Ψ i j x.1 x.2 * ent Φ x.1 x.2 k l := by
  have h1 : Ψ (Matrix.single i j 1) =
      ∑ x : ZMod 4 × ZMod 4, ent Ψ i j x.1 x.2 • Matrix.single x.1 x.2 (1 : ℂ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Ψ (Matrix.single i j 1))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rfl
  rw [ent, LinearMap.comp_apply, h1, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem rowA_comp (h : CyclicSignCovariant Φ) (h' : CyclicSignCovariant Ψ) (m : ZMod 4) :
    rowA (Φ ∘ₗ Ψ) m = ∑ p, rowA Ψ p * rowA Φ (m - p) := by
  rw [rowA, ent_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p, ent_a h, ent_a h', sub_zero]
  · intro q _ hq
    rw [ent_eq_zero h', zero_mul]
    rintro (e | e | e)
    · exact hq e.2.symm
    · exact hq (e.2.symm.trans e.1)
    · exact hq (e.1.symm.trans e.2)
  · exact fun hp => absurd (Finset.mem_univ p) hp

theorem sum_pair (h' : CyclicSignCovariant Ψ) {m : ZMod 4} (hm : m ≠ 0)
    (f : ZMod 4 × ZMod 4 → ℂ) :
    ∑ x : ZMod 4 × ZMod 4, ent Ψ m 0 x.1 x.2 * f x =
      rowB Ψ m * f (m, 0) + rowC Ψ m * f (0, m) := by
  rw [Fintype.sum_eq_add (m, 0) (0, m)]
  · rfl
  · intro e
    exact hm (Prod.mk.inj e).1
  · rintro ⟨p, q⟩ ⟨h1, h2⟩
    rw [ent_eq_zero h', zero_mul]
    rintro (e | e | e)
    · exact hm e.1
    · exact h1 (Prod.ext e.1.symm e.2.symm)
    · exact h2 (Prod.ext e.2.symm e.1.symm)

theorem rowB_comp (h : CyclicSignCovariant Φ) (h' : CyclicSignCovariant Ψ) {m : ZMod 4}
    (hm : m ≠ 0) :
    rowB (Φ ∘ₗ Ψ) m = rowB Ψ m * rowB Φ m + rowC Ψ m * rowC Φ (-m) := by
  rw [rowB, ent_comp, sum_pair h' hm fun x => ent Φ x.1 x.2 m 0]
  simp only
  rw [ent_c h 0 m, zero_sub]
  rfl

theorem rowC_comp (h : CyclicSignCovariant Φ) (h' : CyclicSignCovariant Ψ) {m : ZMod 4}
    (hm : m ≠ 0) :
    rowC (Φ ∘ₗ Ψ) m = rowB Ψ m * rowC Φ m + rowC Ψ m * rowB Φ (-m) := by
  rw [rowC, ent_comp, sum_pair h' hm fun x => ent Φ x.1 x.2 0 m]
  simp only
  rw [ent_b h 0 m, zero_sub]
  rfl

/-! ### The inequalities of PPT maps -/

/-- A positive semidefinite circulant matrix. -/
theorem psd_circulant {M : Mat} (hM : M.PosSemidef) {d : ZMod 4 → ℂ}
    (hd : ∀ i j, M i j = d (i - j)) :
    d 0 = ((d 0).re : ℂ) ∧ d 2 = ((d 2).re : ℂ) ∧ d 3 = star (d 1) ∧
      |(d 1).re| ≤ ((d 0).re + (d 2).re) / 2 ∧ |(d 1).im| ≤ ((d 0).re - (d 2).re) / 2 := by
  have e0 : d 0 = ((d 0).re : ℂ) := by
    have := (psd_diag hM 0).2
    rwa [hd, sub_zero] at this
  have e2 : d 2 = ((d 2).re : ℂ) := by
    have := psd_symm hM 0 2
    rw [hd, hd] at this
    change d 2 = star (d 2) at this
    rw [Complex.star_def, eq_comm, Complex.conj_eq_iff_re] at this
    exact this.symm
  have e3 : d 3 = star (d 1) := by
    have := psd_symm hM 1 0
    rw [hd, hd] at this
    exact this
  have r3 : (d 3).re = (d 1).re := by rw [e3, Complex.star_def, Complex.conj_re]
  have i3 : (d 3).im = -(d 1).im := by rw [e3, Complex.star_def, Complex.conj_im]
  have i0 : (d 0).im = 0 := by rw [e0, Complex.ofReal_im]
  have i2 : (d 2).im = 0 := by rw [e2, Complex.ofReal_im]
  have s01 : (0 : ZMod 4) - 1 = 3 := rfl
  have s02 : (0 : ZMod 4) - 2 = 2 := rfl
  have s03 : (0 : ZMod 4) - 3 = 1 := rfl
  have s12 : (1 : ZMod 4) - 2 = 3 := rfl
  have s13 : (1 : ZMod 4) - 3 = 2 := rfl
  have s21 : (2 : ZMod 4) - 1 = 1 := rfl
  have s23 : (2 : ZMod 4) - 3 = 3 := rfl
  have s31 : (3 : ZMod 4) - 1 = 2 := rfl
  have s32 : (3 : ZMod 4) - 2 = 1 := rfl
  have form : ∀ x0 x1 x2 x3 : ℂ, 0 ≤ (conj x0 * (d 0 * x0 + d 3 * x1 + d 2 * x2 + d 1 * x3) +
      conj x1 * (d 1 * x0 + d 0 * x1 + d 3 * x2 + d 2 * x3) +
      conj x2 * (d 2 * x0 + d 1 * x1 + d 0 * x2 + d 3 * x3) +
      conj x3 * (d 3 * x0 + d 2 * x1 + d 1 * x2 + d 0 * x3)).re := by
    intro x0 x1 x2 x3
    have q := (Complex.le_def.1 (hM.dotProduct_mulVec_nonneg (four x0 x1 x2 x3))).1
    simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, sum_four, four_zero, four_one, four_two,
      four_three, hd, sub_self, sub_zero, s01, s02, s03, s12, s13, s21, s23, s31, s32,
      Complex.star_def, Complex.zero_re] using q
  have f1 := form 1 1 1 1
  have f2 := form 1 (-1) 1 (-1)
  have f3 := form 1 Complex.I (-1) (-Complex.I)
  have f4 := form 1 (-Complex.I) (-1) Complex.I
  simp only [map_one, map_neg, Complex.conj_I, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, r3, i3, i0, i2] at f1 f2 f3 f4
  refine ⟨e0, e2, e3, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **The first rows of a PPT map.** -/
theorem ppt_row (h : CyclicSignCovariant Φ) (hP : IsPPT Φ) :
    ∃ (a0 a1 a2 a3 : ℝ) (b1 : ℂ) (b2 : ℝ) (c1 : ℂ) (c2 : ℝ),
      PptRow a0 a1 a2 a3 b1 b2 c1 c2 ∧ rowA Φ = four a0 a1 a2 a3 ∧
        (rowB Φ 1 = b1 ∧ rowB Φ 2 = b2 ∧ rowB Φ 3 = star b1) ∧
        (rowC Φ 1 = c1 ∧ rowC Φ 2 = c2 ∧ rowC Φ 3 = star c1) := by
  obtain ⟨hJ, hT⟩ := hP
  have dB := psd_circulant (hJ.submatrix fun i : ZMod 4 => (i, i)) (d := rowB Φ)
    fun i j => ent_b h i j
  have dC := psd_circulant (hT.submatrix fun i : ZMod 4 => (i, i)) (d := rowC Φ)
    fun i j => ent_c h i j
  have hB0 : rowB Φ 0 = rowA Φ 0 := rfl
  have hC0 : rowC Φ 0 = rowA Φ 0 := rfl
  rw [hB0] at dB
  rw [hC0] at dC
  obtain ⟨b0, b2, b3, bre, bim⟩ := dB
  obtain ⟨-, c2, c3, cre, cim⟩ := dC
  have dA : ∀ m, 0 ≤ (rowA Φ m).re ∧ rowA Φ m = ((rowA Φ m).re : ℂ) := fun m =>
    psd_diag hJ (0, m)
  have mA : ∀ m, (choi Φ (m, 0) (m, 0)) = rowA Φ (-m) := by
    intro m
    rw [choi_apply, ent_a h, zero_sub]
  have mB : ∀ m, ‖rowB Φ m‖ ^ 2 ≤ (rowA Φ (-m)).re * (rowA Φ m).re := by
    intro m
    have := psd_minor hT (m, 0) (0, m)
    change ‖rowB Φ m‖ ^ 2 ≤ (choi Φ (m, 0) (m, 0)).re * (rowA Φ m).re at this
    rwa [mA] at this
  have mC : ∀ m, ‖rowC Φ m‖ ^ 2 ≤ (rowA Φ (-m)).re * (rowA Φ m).re := by
    intro m
    have := psd_minor hJ (m, 0) (0, m)
    change ‖rowC Φ m‖ ^ 2 ≤ (choi Φ (m, 0) (m, 0)).re * (rowA Φ m).re at this
    rwa [mA] at this
  have n1 : (-1 : ZMod 4) = 3 := rfl
  have n2 : (-2 : ZMod 4) = 2 := rfl
  have B1 := mB 1
  have B2 := mB 2
  have C1 := mC 1
  have C2 := mC 2
  rw [n1] at B1 C1
  rw [n2] at B2 C2
  rw [b2, Complex.norm_real, Real.norm_eq_abs] at B2
  rw [c2, Complex.norm_real, Real.norm_eq_abs] at C2
  have ab : ∀ x y : ℝ, 0 ≤ y → |x| ^ 2 ≤ y * y → |x| ≤ y := fun x y hy hxy =>
    (abs_le_of_sq_le_sq' (by linarith [sq y]) hy).2
  refine ⟨(rowA Φ 0).re, (rowA Φ 1).re, (rowA Φ 2).re, (rowA Φ 3).re, rowB Φ 1, (rowB Φ 2).re,
    rowC Φ 1, (rowC Φ 2).re, ⟨(dA 0).1, (dA 1).1, (dA 3).1, bre, bim, cre, cim, by linarith,
    by linarith, ab _ _ (dA 2).1 B2, ab _ _ (dA 2).1 C2⟩,
    funext (forall_four (dA 0).2 (dA 1).2 (dA 2).2 (dA 3).2), ⟨rfl, b2, b3⟩, ⟨rfl, c2, c3⟩⟩

end CyclicSignPPT
