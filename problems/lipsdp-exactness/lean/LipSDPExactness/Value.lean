import LipSDPExactness.Upper

set_option autoImplicit false

/-!
# The optimal value

The lower bound holds for all weights; a change of signs of neurons changes neither the set of
feasible pairs nor the norm of the product.
-/

namespace LipSDPExactness

open Matrix
open scoped NNReal Matrix.Norms.L2Operator

variable {ℓ : ℕ} {n : Fin (ℓ + 2) → ℕ}

/-- The operator norm from a bound on vectors. -/
lemma norm_le_of_mulVec {a c : ℕ} {A : Matrix (Fin c) (Fin a) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : EuclideanSpace ℝ (Fin a), ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ K * ‖x‖) : ‖A‖ ≤ K := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hK h

/-- The lower bound, for all weights: linear trajectories. -/
theorem norm_le_sqrt {W : Weights n} {ρ : ℝ} {t : Neuron n → ℝ} (h : Feasible W ρ t) :
    ‖product W‖ ≤ √ρ := by
  obtain ⟨hρ, -, hq⟩ := (feasible_iff W ρ t).1 h
  refine norm_le_of_mulVec (Real.sqrt_nonneg _) fun x => ?_
  have hx := hq fun k => partialProduct W k.castSucc *ᵥ x.ofLp
  have e1 : ∀ k : Fin ℓ, W k.castSucc *ᵥ (partialProduct W k.castSucc.castSucc *ᵥ x.ofLp) =
      partialProduct W k.succ.castSucc *ᵥ x.ofLp := fun k => mulVec_mulVec ..
  have e2 : W (Fin.last ℓ) *ᵥ (partialProduct W (Fin.last ℓ).castSucc *ᵥ x.ofLp) =
      product W *ᵥ x.ofLp := mulVec_mulVec ..
  have e3 : ∑ i, (partialProduct W (Fin.castSucc 0) *ᵥ x.ofLp) i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have : (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) *ᵥ x.ofLp = x.ofLp := one_mulVec _
    exact congrArg (fun v : Fin (n 0) → ℝ => ∑ i, v i ^ 2) this
  unfold quadForm at hx
  simp only [e1, sub_self, mul_zero, Finset.sum_const_zero, zero_sub] at hx
  rw [e2, e3] at hx
  have hle : ‖WithLp.toLp 2 (product W *ᵥ x.ofLp)‖ ^ 2 ≤ ρ * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact neg_add_nonpos_iff.1 hx
  calc ‖WithLp.toLp 2 (product W *ᵥ x.ofLp)‖ ≤ √(ρ * ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le hle
    _ = √ρ * ‖x‖ := by rw [Real.sqrt_mul hρ, Real.sqrt_sq (norm_nonneg _)]

theorem isGLB_of_nonneg {W : Weights n} (hW : Nonneg W) :
    IsGLB (certifiedBounds W) ‖product W‖ := by
  refine ⟨?_, fun L hL => le_of_forall_gt_imp_ge_of_dense fun c hc => ?_⟩
  · rintro L ⟨ρ, t, h, rfl⟩
    exact norm_le_sqrt h
  · have hc0 : 0 < c := (norm_nonneg _).trans_lt hc
    obtain ⟨t, ht⟩ := feasible_of_gt hW (ρ := c ^ 2)
      (pow_lt_pow_left₀ hc (norm_nonneg _) two_ne_zero)
    exact hL ⟨c ^ 2, t, ht, (Real.sqrt_sq hc0.le).symm⟩

/-! ## Signs -/

/-- The weights after a change of signs. -/
def signed (W : Weights n) (s : ∀ k : Fin (ℓ + 2), Fin (n k) → ℝ) : Weights n :=
  fun k => diagonal (s k.succ) * W k * diagonal (s k.castSucc)

section Signs

variable {W : Weights n} {s : ∀ k : Fin (ℓ + 2), Fin (n k) → ℝ}

lemma signed_apply (k i j) : signed W s k i j = s k.succ i * W k i j * s k.castSucc j := by
  rw [signed, mul_diagonal, diagonal_mul]

lemma signed_mulVec (k : Fin (ℓ + 1)) (x : Fin (n k.castSucc) → ℝ) (i) :
    (signed W s k *ᵥ x) i = s k.succ i * (W k *ᵥ fun j => s k.castSucc j * x j) i := by
  rw [signed, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  congr 2
  ext j
  rw [mulVec_diagonal]

lemma quadForm_signed (hs : ∀ k i, s k i ^ 2 = 1) (ρ : ℝ) (t : Neuron n → ℝ) (x : Layers n) :
    quadForm (signed W s) ρ t x = quadForm W ρ t fun k j => s k.castSucc j * x k j := by
  unfold quadForm
  simp only [signed_mulVec]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      have h := hs k.castSucc.succ i
      change t ⟨k, i⟩ * (x k.succ i * (s k.castSucc.succ i * _ - x k.succ i)) =
        t ⟨k, i⟩ * (s k.castSucc.succ i * x k.succ i * (_ - s k.castSucc.succ i * x k.succ i))
      linear_combination t ⟨k, i⟩ * x k.succ i ^ 2 * h
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, hs, one_mul]
  · exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, hs, one_mul]

lemma feasible_signed (hs : ∀ k i, s k i ^ 2 = 1) (ρ : ℝ) (t : Neuron n → ℝ) :
    Feasible (signed W s) ρ t ↔ Feasible W ρ t := by
  rw [feasible_iff, feasible_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h x => ?_, fun h x => ?_⟩
  · have := h fun k j => s k.castSucc j * x k j
    rw [quadForm_signed hs] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    ext k j
    rw [← mul_assoc, ← sq, hs, one_mul]
  · rw [quadForm_signed hs]
    exact h _

lemma certifiedBounds_signed (hs : ∀ k i, s k i ^ 2 = 1) :
    certifiedBounds (signed W s) = certifiedBounds W := by
  simp only [certifiedBounds, feasible_signed hs]

lemma diagonal_sq {d : ℕ} {u : Fin d → ℝ} (hu : ∀ i, u i ^ 2 = 1) :
    (diagonal u * diagonal u : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  rw [← sq, hu]

lemma partialProduct_signed (hs : ∀ k i, s k i ^ 2 = 1) :
    ∀ k, partialProduct (signed W s) k = diagonal (s k) * partialProduct W k * diagonal (s 0) := by
  intro k
  induction k using Fin.induction with
  | zero => rw [partialProduct_zero, partialProduct_zero, Matrix.mul_one, diagonal_sq (hs 0)]
  | succ k ih =>
    rw [partialProduct_succ, partialProduct_succ, ih, signed]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal (s k.castSucc)) (diagonal (s k.castSucc)),
      diagonal_sq (hs _), Matrix.one_mul]

lemma norm_diagonal_le {d : ℕ} {u : Fin d → ℝ} (hu : ∀ i, u i ^ 2 = 1) :
    ‖(diagonal u : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_le_one_iff_mul_self_le_one).2 (by rw [← sq, hu])

lemma norm_sign_mul_le {a c : ℕ} {u : Fin c → ℝ} {w : Fin a → ℝ} (hu : ∀ i, u i ^ 2 = 1)
    (hw : ∀ i, w i ^ 2 = 1) (A : Matrix (Fin c) (Fin a) ℝ) :
    ‖diagonal u * A * diagonal w‖ ≤ ‖A‖ := by
  calc ‖diagonal u * A * diagonal w‖ ≤ ‖diagonal u * A‖ * ‖diagonal w‖ := l2_opNorm_mul _ _
    _ ≤ (‖diagonal u‖ * ‖A‖) * ‖diagonal w‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 := by
        gcongr
        · exact norm_diagonal_le hu
        · exact norm_diagonal_le hw
    _ = ‖A‖ := by ring

lemma norm_product_signed (hs : ∀ k i, s k i ^ 2 = 1) : ‖product (signed W s)‖ = ‖product W‖ := by
  have h : product (signed W s) =
      diagonal (s (Fin.last (ℓ + 1))) * product W * diagonal (s 0) := partialProduct_signed hs _
  refine le_antisymm ?_ ?_
  · rw [h]
    exact norm_sign_mul_le (hs _) (hs _) _
  · have h' : product W = diagonal (s (Fin.last (ℓ + 1))) * product (signed W s) *
        diagonal (s 0) := by
      rw [h]
      simp only [Matrix.mul_assoc]
      rw [diagonal_sq (hs _), Matrix.mul_one, ← Matrix.mul_assoc, diagonal_sq (hs _),
        Matrix.one_mul]
    rw [h']
    exact norm_sign_mul_le (hs _) (hs _) _

end Signs

/-- Balanced weights become nonnegative after a change of signs. -/
lemma Balanced.exists_signed {W : Weights n} (h : Balanced W) :
    ∃ s : ∀ k : Fin (ℓ + 2), Fin (n k) → ℝ, (∀ k i, s k i ^ 2 = 1) ∧ Nonneg (signed W s) := by
  obtain ⟨s, hs, hn⟩ := h
  refine ⟨s, fun k i => ?_, fun k i j => by rw [signed_apply]; exact hn k i j⟩
  rcases hs k i with h | h <;> rw [h] <;> norm_num

/-- The optimal value of LipSDP-Neuron for balanced weights. -/
theorem isGLB_of_balanced {W : Weights n} (hW : Balanced W) :
    IsGLB (certifiedBounds W) ‖product W‖ := by
  obtain ⟨s, hs, hn⟩ := hW.exists_signed
  have := isGLB_of_nonneg hn
  rwa [certifiedBounds_signed hs, norm_product_signed hs] at this

end LipSDPExactness
