import CopositiveHierarchy.Statement

/-!
# Elementary facts about the cones

Monotonicity, inclusion in the copositive cone, a member of `K^{(0)}`, the Horn matrix in `K^{(1)}`
(with a certificate for all weights satisfying the pentagon condition), hence copositive.
-/

set_option autoImplicit false

namespace CopositiveHierarchy

open MvPolynomial Matrix

theorem isSumSq_sq {R : Type*} [CommSemiring R] (a : R) : IsSumSq (a ^ 2) := by
  rw [pow_two]; exact IsSumSq.mul_self a

theorem isSumSq_C {σ : Type*} {c : ℝ} (hc : 0 ≤ c) : IsSumSq (C c : MvPolynomial σ ℝ) := by
  have h : (C c : MvPolynomial σ ℝ) = C (Real.sqrt c) * C (Real.sqrt c) := by
    rw [← C_mul, Real.mul_self_sqrt hc]
  rw [h]; exact IsSumSq.mul_self _

theorem isSumSq_sqNorm (n : ℕ) : IsSumSq (sqNorm n) := IsSumSq.sum_sq _ _

theorem isSumSq_eval {σ : Type*} {F : MvPolynomial σ ℝ} (h : IsSumSq F) (x : σ → ℝ) :
    0 ≤ eval x F := by
  induction h with
  | zero => simp
  | sq_add a _ ih => simpa using add_nonneg (mul_self_nonneg (eval x a)) ih

/-- `K_n^{(r)} ⊆ K_n^{(r+1)}`. -/
theorem parrilo_subset_succ (n r : ℕ) : parrilo n r ⊆ parrilo n (r + 1) := by
  rintro M ⟨hs, hM⟩
  refine ⟨hs, ?_⟩
  rw [pow_succ', mul_assoc]
  exact (isSumSq_sqNorm n).mul hM

theorem parrilo_mono (n : ℕ) : Monotone (parrilo n) :=
  monotone_nat_of_le_succ (parrilo_subset_succ n)

/-- The witness form of strictness is strict inclusion. -/
theorem ssubset_iff (n r : ℕ) :
    parrilo n r ⊂ parrilo n (r + 1) ↔ ∃ M, M ∈ parrilo n (r + 1) ∧ M ∉ parrilo n r := by
  rw [Set.ssubset_iff_exists]
  exact ⟨fun h => h.2, fun h => ⟨parrilo_subset_succ n r, h⟩⟩

theorem eval_biquadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (biquadratic M) = (fun i => x i ^ 2) ⬝ᵥ M *ᵥ (fun i => x i ^ 2) := by
  simp only [biquadratic, map_sum, map_mul, eval_C, map_pow, eval_X, dotProduct, mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem eval_sqNorm (n : ℕ) (x : Fin n → ℝ) : eval x (sqNorm n) = ∑ i, x i ^ 2 := by
  simp [sqNorm]

/-- `K_n^{(r)} ⊆ COP_n`. -/
theorem parrilo_subset_copositive (n r : ℕ) : parrilo n r ⊆ copositive n := by
  rintro M ⟨hs, hM⟩
  refine ⟨hs, fun x hx => ?_⟩
  have h := isSumSq_eval hM fun i => Real.sqrt (x i)
  rw [map_mul, map_pow, eval_biquadratic, eval_sqNorm] at h
  simp only [Real.sq_sqrt (hx _)] at h
  rcases (Finset.sum_nonneg fun i _ => hx i : 0 ≤ ∑ i, x i).eq_or_lt with h0 | h0
  · have : x = 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 h0.symm i (Finset.mem_univ i)
    simp [this]
  · exact nonneg_of_mul_nonneg_right h (pow_pos h0 r)

/-- The identity matrix lies in `K_n^{(0)}`. -/
theorem one_mem (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ parrilo n 0 := by
  refine ⟨isSymm_one, ?_⟩
  have h : sqNorm n ^ 0 * biquadratic (1 : Matrix (Fin n) (Fin n) ℝ) = ∑ i, (X i ^ 2) ^ 2 := by
    simp only [pow_zero, one_mul, biquadratic, one_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (by intro j _ h; simp [h.symm]) (by simp)]
    simp [pow_two]
  rw [h]
  exact IsSumSq.sum_sq _ _

/-- The case `n = 0` is degenerate: every level is everything. -/
theorem parrilo_zero (r : ℕ) : parrilo 0 r = Set.univ := by
  ext M
  refine ⟨fun _ => trivial, fun _ => ⟨Subsingleton.elim _ _, ?_⟩⟩
  simp [biquadratic]

/-! ### The Horn matrix -/

theorem horn_isSymm : horn.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [horn]

/-- The weighted form `∑ wᵢ xᵢ²`. -/
noncomputable def weight (w : Fin 5 → ℝ) : MvPolynomial (Fin 5) ℝ := ∑ i, C (w i) * X i ^ 2

theorem isSumSq_weight {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i) : IsSumSq (weight w) :=
  IsSumSq.sum fun i _ => (isSumSq_C (hw i)).mul (isSumSq_sq _)

/-- The linear forms `∑ⱼ Hᵢⱼ xⱼ²`. -/
noncomputable def row (i : Fin 5) : MvPolynomial (Fin 5) ℝ := ∑ j, C (horn i j) * X j ^ 2

/-- The identity `P_w Q_H = ∑ wᵢ xᵢ² (Hᵢ·x²)² + 4 ∑ (wᵢ₋₁ + wᵢ₊₁ - wᵢ) xᵢ₋₁² xᵢ² xᵢ₊₁²`. -/
theorem weight_mul_horn (w : Fin 5 → ℝ) :
    weight w * biquadratic horn = ∑ i, C (w i) * (X i * row i) ^ 2 +
      ∑ i, C (4 * (w (i - 1) + w (i + 1) - w i)) * (X (i - 1) * X i * X (i + 1)) ^ 2 := by
  have h1 : ∀ i : Fin 5, i + 1 = ![1, 2, 3, 4, 0] i := by decide
  have h2 : ∀ i : Fin 5, i - 1 = ![4, 0, 1, 2, 3] i := by decide
  simp only [h1, h2, weight, biquadratic, row, Fin.sum_univ_five, horn, of_apply, cons_val',
    cons_val, cons_val_fin_one, cons_val_zero, cons_val_one, map_one, map_neg, map_mul, map_add,
    map_sub, map_ofNat]
  ring

/-- The level-one criterion, sufficient half: `wᵢ ≤ wᵢ₋₁ + wᵢ₊₁`. -/
theorem isSumSq_weight_mul_horn {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, w i ≤ w (i - 1) + w (i + 1)) : IsSumSq (weight w * biquadratic horn) := by
  rw [weight_mul_horn]
  refine (IsSumSq.sum fun i _ => (isSumSq_C (hw i)).mul (isSumSq_sq _)).add
    (IsSumSq.sum fun i _ => (isSumSq_C ?_).mul (isSumSq_sq _))
  have := h i
  linarith

theorem weight_one : weight (fun _ => 1) = sqNorm 5 := by simp [weight, sqNorm]

/-- The Horn matrix lies in `K_5^{(1)}`. -/
theorem horn_mem : horn ∈ parrilo 5 1 := by
  refine ⟨horn_isSymm, ?_⟩
  rw [pow_one, ← weight_one]
  exact isSumSq_weight_mul_horn (fun _ => zero_le_one) fun _ => by norm_num

theorem horn_copositive : horn ∈ copositive 5 := parrilo_subset_copositive 5 1 horn_mem

end CopositiveHierarchy
