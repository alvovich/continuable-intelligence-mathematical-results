import AndersonCeiling.Main

/-!
# The definitions on simple objects

* The open example of the source, `B ⊕ (-B)` with `B = [[0.36, 0.72], [0, 0.36]]`, has numerical
  radius `0.72` and spectral radius at most `0.36`, so `main` applies to it for every memory.
* Runs of `AA(m)` exist for every matrix, every `b`, every memory and every starting point.
* `AA(0)` is the fixed-point iteration.
-/

set_option autoImplicit false

namespace AndersonCeiling

open Finset
open scoped InnerProductSpace ComplexConjugate

/-- The matrix `B ⊕ (-B)`, `B = [[0.36, 0.72], [0, 0.36]]`. -/
noncomputable def exampleW : Matrix (Fin 4) (Fin 4) ℝ :=
  !![9 / 25, 18 / 25, 0, 0; 0, 9 / 25, 0, 0; 0, 0, -9 / 25, -18 / 25; 0, 0, 0, -9 / 25]

theorem inner_exampleW (z : EuclideanSpace ℂ (Fin 4)) :
    ⟪z, complexOp exampleW z⟫_ℂ =
      conj (z 0) * ((9 / 25 : ℝ) * z 0 + (18 / 25 : ℝ) * z 1) + conj (z 1) * ((9 / 25 : ℝ) * z 1) +
      conj (z 2) * ((-9 / 25 : ℝ) * z 2 + (-18 / 25 : ℝ) * z 3) +
      conj (z 3) * ((-9 / 25 : ℝ) * z 3) := by
  rw [PiLp.inner_apply]
  simp only [complexOp_apply, Fin.sum_univ_four, RCLike.inner_apply, exampleW]
  simp
  ring

theorem numericalRadius_exampleW : numericalRadius exampleW = 18 / 25 := by
  apply le_antisymm
  · refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq z
      rw [hz, Fin.sum_univ_four] at h
      linarith
    rw [inner_exampleW]
    have b0 : ‖conj (z 0) * ((9 / 25 : ℝ) * z 0 + (18 / 25 : ℝ) * z 1)‖ ≤
        ‖z 0‖ * (9 / 25 * ‖z 0‖ + 18 / 25 * ‖z 1‖) := by
      rw [norm_mul, RCLike.norm_conj]
      gcongr
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      norm_num
    have b1 : ‖conj (z 1) * ((9 / 25 : ℝ) * z 1)‖ ≤ ‖z 1‖ * (9 / 25 * ‖z 1‖) := by
      rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real]
      norm_num
    have b2 : ‖conj (z 2) * ((-9 / 25 : ℝ) * z 2 + (-18 / 25 : ℝ) * z 3)‖ ≤
        ‖z 2‖ * (9 / 25 * ‖z 2‖ + 18 / 25 * ‖z 3‖) := by
      rw [norm_mul, RCLike.norm_conj]
      gcongr
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      norm_num
    have b3 : ‖conj (z 3) * ((-9 / 25 : ℝ) * z 3)‖ ≤ ‖z 3‖ * (9 / 25 * ‖z 3‖) := by
      rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real]
      norm_num
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
    nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖), sq_nonneg (‖z 2‖ - ‖z 3‖)]
  · set z : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 1, 0, 0] with hz
    have h := norm_inner_complexOp_le exampleW z
    have h1 : ‖z‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [hz]
      norm_num
    have h2 : ⟪z, complexOp exampleW z⟫_ℂ = ((36 / 25 : ℝ) : ℂ) := by
      rw [inner_exampleW]
      simp [hz]
      norm_num
    rw [h1, h2, Complex.norm_real] at h
    norm_num at h
    linarith

theorem spectralRadius_exampleW_le : spectralRadius exampleW ≤ 9 / 25 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨μ, hμ, rfl⟩
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  have hdet : (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) μ - exampleW.map (algebraMap ℝ ℂ)).det =
      (μ - 9 / 25) ^ 2 * (μ + 9 / 25) ^ 2 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_four, exampleW, Matrix.algebraMap_matrix_apply]
      ring
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [exampleW, Matrix.algebraMap_matrix_apply]
  rw [hdet] at hμ
  rcases mul_eq_zero.1 hμ with h | h
  · have h1 : μ = ((9 / 25 : ℝ) : ℂ) := by
      have := pow_eq_zero_iff two_ne_zero |>.1 h
      push_cast
      linear_combination this
    rw [h1, Complex.norm_real]
    norm_num
  · have h1 : μ = ((-9 / 25 : ℝ) : ℂ) := by
      have := pow_eq_zero_iff two_ne_zero |>.1 h
      push_cast
      linear_combination this
    rw [h1, Complex.norm_real]
    norm_num

/-- The open example of the source: for every memory the factor is uniformly below `0.72`. -/
theorem example_uniformlyBelow (m : ℕ) : UniformlyBelow exampleW m (18 / 25) := by
  have h := main 4 m exampleW
    (by rw [numericalRadius_exampleW]; linarith [spectralRadius_exampleW_le])
    (by rw [numericalRadius_exampleW]; norm_num)
  rwa [numericalRadius_exampleW] at h

/-- The hypotheses of `Statement` hold for a matrix. -/
theorem main_witness : ∃ (n : ℕ) (_ : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (_ : spectralRadius W < numericalRadius W) (_ : numericalRadius W < 1), True :=
  ⟨4, 1, exampleW, by rw [numericalRadius_exampleW]; linarith [spectralRadius_exampleW_le],
    by rw [numericalRadius_exampleW]; norm_num, trivial⟩

/-- The hypotheses of `StatementCeiling` hold for a matrix. -/
theorem main_ceiling_witness : ∃ (n : ℕ) (_ : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (_ : 0 < numericalRadius W) (_ : numericalRadius W < 1), True :=
  ⟨4, 1, exampleW, by rw [numericalRadius_exampleW]; norm_num,
    by rw [numericalRadius_exampleW]; norm_num, trivial⟩

/-! ### Runs exist -/

/-- Every finite family has an affine combination of least norm. -/
theorem exists_minimal_combination {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Finset ℕ) (k : ℕ) (hk : k ∈ s) (r : ℕ → V) :
    ∃ α : ℕ → ℝ, ∑ j ∈ s, α j = 1 ∧ ∀ β : ℕ → ℝ, ∑ j ∈ s, β j = 1 →
      ‖∑ j ∈ s, α j • r j‖ ≤ ‖∑ j ∈ s, β j • r j‖ := by
  classical
  set D : Submodule ℝ V := Submodule.span ℝ (Set.range fun j : s => r j - r k) with hD
  have hfin : FiniteDimensional ℝ D := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  set p : V := D.starProjection (r k) with hp
  have hpD : p ∈ D := D.starProjection_apply_mem (r k)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hpD
  set c' : ℕ → ℝ := fun j => if hj : j ∈ s then c ⟨j, hj⟩ else 0 with hc'
  have hcs : ∑ j ∈ s, c' j • (r j - r k) = p := by
    rw [← hc, ← Finset.sum_coe_sort s]
    refine sum_congr rfl fun j _ => ?_
    simp only [hc']
    rw [dif_pos j.2]
  have hcomb : ∀ β : ℕ → ℝ, ∑ j ∈ s, β j = 1 →
      ∑ j ∈ s, β j • r j = r k + ∑ j ∈ s, β j • (r j - r k) := by
    intro β hβ
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hβ, one_smul]
    abel
  set α : ℕ → ℝ := fun j => (if j = k then 1 else 0) - (c' j - (if j = k then ∑ i ∈ s, c' i else 0))
    with hα
  have hα1 : ∑ j ∈ s, α j = 1 := by
    simp only [hα]
    rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq' s k, sum_ite_eq' s k, if_pos hk, if_pos hk]
    ring
  have hα2 : ∑ j ∈ s, α j • r j = r k - p := by
    rw [hcomb α hα1, ← hcs, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [hα]
    split_ifs with h
    · rw [h, sub_self, smul_zero, smul_zero, neg_zero]
    · rw [sub_zero, zero_sub, neg_smul]
  refine ⟨α, hα1, fun β hβ => ?_⟩
  rw [hα2, hcomb β hβ]
  set d := ∑ j ∈ s, β j • (r j - r k) with hd
  have hdD : d ∈ D := Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  have horth : ⟪r k - p, p + d⟫_ℝ = 0 :=
    D.starProjection_inner_eq_zero (r k) (p + d) (D.add_mem hpD hdD)
  have e : r k + d = (r k - p) + (p + d) := by abel
  have h1 : ‖r k + d‖ ^ 2 = ‖r k - p‖ ^ 2 + ‖p + d‖ ^ 2 := by
    rw [e, norm_add_sq_real, horth]; ring
  have h2 : ‖r k - p‖ ^ 2 ≤ ‖r k + d‖ ^ 2 := by rw [h1]; nlinarith [norm_nonneg (p + d)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- Runs exist from every starting point. -/
theorem exists_run {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (b : E n) (m : ℕ) (x₀ : E n) :
    ∃ x : ℕ → E n, x 0 = x₀ ∧ IsRun W b m x := by
  classical
  choose α hα1 hα2 using fun (h : ℕ → E n) (k : ℕ) =>
    exists_minimal_combination (Icc (k - m) k) k (mem_Icc.2 ⟨by omega, le_rfl⟩)
      fun j => residual W b (h j)
  set next : (ℕ → E n) → ℕ → E n := fun h k =>
    ∑ j ∈ Icc (k - m) k, α h k j • (realOp W (h j) + b) with hnext
  set F : ℕ → ℕ → E n := fun k => Nat.rec (fun _ => x₀)
    (fun k h => Function.update h (k + 1) (next h k)) k with hF
  have hF0 : F 0 = fun _ => x₀ := rfl
  have hFs : ∀ k, F (k + 1) = Function.update (F k) (k + 1) (next (F k) k) := fun _ => rfl
  have hstable : ∀ k i j, j ≤ k → F (k + i) j = F k j := by
    intro k i j hj
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← add_assoc, hFs, Function.update_of_ne (by omega), ih]
  have hx : ∀ k j, j ≤ k → F k j = F j j := by
    intro k j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hstable j i j le_rfl
  refine ⟨fun k => F k k, rfl, fun k => ⟨α (F k) k, hα1 _ _, fun β hβ => ?_, ?_⟩⟩
  · have h := hα2 (F k) k β hβ
    have e : ∀ γ : ℕ → ℝ, ∑ j ∈ Icc (k - m) k, γ j • residual W b (F j j) =
        ∑ j ∈ Icc (k - m) k, γ j • residual W b (F k j) := fun γ =>
      sum_congr rfl fun j hj => by rw [hx k j (mem_Icc.1 hj).2]
    rw [e, e]
    exact h
  · simp only
    rw [hFs, Function.update_self]
    simp only [hnext]
    exact sum_congr rfl fun j hj => by rw [hx k j (mem_Icc.1 hj).2]

/-- `AA(0)` is the fixed-point iteration. -/
theorem isRun_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {b : E n} {x : ℕ → E n}
    (h : IsRun W b 0 x) (k : ℕ) : x (k + 1) = realOp W (x k) + b := by
  obtain ⟨α, h1, _, h3⟩ := h k
  simp only [Nat.sub_zero, Icc_self, sum_singleton] at h1 h3
  rw [h3, h1, one_smul]

end AndersonCeiling
