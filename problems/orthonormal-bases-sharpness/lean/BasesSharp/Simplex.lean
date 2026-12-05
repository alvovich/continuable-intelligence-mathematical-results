import BasesSharp.Rotate

set_option autoImplicit false

/-!
# The regular simplex and the complex form of real bases
-/

namespace BasesSharp

open scoped InnerProductSpace

section Simplex

/-- The coordinates of a regular simplex with `L` vertices, of norm one. -/
noncomputable def coef (L : ℕ) (l i : Fin L) : ℝ :=
  √((L : ℝ) / (L - 1)) * ((if l = i then 1 else 0) - 1 / L)

variable {L : ℕ}

theorem sum_coef_mul (hL : 3 ≤ L) (l l' : Fin L) : ∑ i, coef L l i * coef L l' i =
    (L : ℝ) / (L - 1) * ((if l = l' then 1 else 0) - 1 / L) := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hK : √((L : ℝ) / (L - 1)) ^ 2 = (L : ℝ) / (L - 1) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have h1 : ∀ i, coef L l i * coef L l' i = (L : ℝ) / (L - 1) *
      ((if l = i then 1 else 0) * (if l' = i then 1 else 0) - 1 / L * (if l = i then 1 else 0) -
        1 / L * (if l' = i then 1 else 0) + 1 / L * (1 / L)) := fun i => by
    rw [coef, coef]
    linear_combination (((if l = i then (1 : ℝ) else 0) - 1 / L) *
      ((if l' = i then (1 : ℝ) else 0) - 1 / L)) * hK
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (L : ℝ) ≠ 0 := by linarith
  congr 1
  by_cases h : l = l'
  · subst h
    simp only [if_true]
    field_simp
    ring
  · rw [if_neg h]
    field_simp
    ring

theorem sum_coef (hL : 3 ≤ L) (i : Fin L) : ∑ l, coef L l i = 0 := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have : (L : ℝ) ≠ 0 := by linarith
  simp only [coef]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [this]

theorem sum_abs_coef (hL : 3 ≤ L) (l : Fin L) : ∑ i, |coef L l i| ≤ 2 := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have h0 : (0 : ℝ) < L := by linarith
  have h1 : (0 : ℝ) < L - 1 := by linarith
  have hK : √((L : ℝ) / (L - 1)) ^ 2 = (L : ℝ) / (L - 1) :=
    Real.sq_sqrt (div_nonneg h0.le h1.le)
  have hK0 : 0 ≤ √((L : ℝ) / (L - 1)) := Real.sqrt_nonneg _
  have hge : (1 : ℝ) ≤ (L : ℝ) / (L - 1) := by
    rw [le_div_iff₀ h1]; linarith
  have hKle : √((L : ℝ) / (L - 1)) ≤ (L : ℝ) / (L - 1) := by nlinarith
  have hterm : ∀ i, |coef L l i| ≤ (L : ℝ) / (L - 1) *
      ((if l = i then (1 - 1 / (L : ℝ)) - 1 / L else 0) + 1 / L) := fun i => by
    rw [coef, abs_mul, abs_of_nonneg hK0]
    refine mul_le_mul hKle ?_ (abs_nonneg _) (by positivity)
    have h2 : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one h0]; linarith
    have h3 : 0 < 1 / (L : ℝ) := by positivity
    split_ifs
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [zero_sub, abs_neg, abs_of_pos h3, zero_add]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Simplex

section Transfer

variable {ι : Type} [Fintype ι]

/-- A real vector as a complex vector. -/
noncomputable def cvec (v : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => (v i : ℂ)

theorem inner_cvec (v w : EuclideanSpace ℝ ι) :
    ⟪cvec v, cvec w⟫_ℂ = ((⟪v, w⟫_ℝ : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cvec]

theorem exists_complex_basis (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    ∃ B : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι), ∀ i, B i = cvec (b i) := by
  classical
  have h1 : Orthonormal ℂ fun i => cvec (b i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_cvec, orthonormal_iff_ite.1 b.orthonormal]
    split_ifs <;> simp
  have hv : Orthonormal ℂ ((Set.univ : Set ι).domRestrict fun i => cvec (b i)) :=
    h1.comp (fun i : (Set.univ : Set ι) => (i : ι)) Subtype.val_injective
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨B, fun i => hB i (Set.mem_univ i)⟩

end Transfer

end BasesSharp
