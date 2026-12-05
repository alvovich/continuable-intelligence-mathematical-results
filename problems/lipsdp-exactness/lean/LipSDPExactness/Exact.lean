import LipSDPExactness.Value

set_option autoImplicit false

/-!
# The Lipschitz constant of the network

* For balanced weights and all biases it is at most the norm of the product.
* For all weights it is at least the norm of the product for some biases.
* For nonnegative weights it is at least the norm of the product for all biases.
-/

namespace LipSDPExactness

open Matrix
open scoped NNReal Matrix.Norms.L2Operator

variable {ℓ : ℕ} {n : Fin (ℓ + 2) → ℕ}

theorem lipschitz_of_balanced {W : Weights n} (hW : Balanced W) (b : Biases n) :
    LipschitzWith ‖product W‖₊ (network W b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [coe_nnnorm]
  have h : ∀ L ∈ certifiedBounds W, dist (network W b x) (network W b y) ≤ L * dist x y := by
    rintro L ⟨ρ, t, ht, rfl⟩
    have := (feasible_lipschitz ht b).dist_le_mul x y
    rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at this
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · obtain ⟨L, hL⟩ := (isGLB_of_balanced hW).nonempty
    have := h L hL
    rw [← h0, mul_zero] at this ⊢
    exact this
  · refine (div_le_iff₀ h0).1 ((isGLB_of_balanced hW).2 fun L hL => ?_)
    exact (div_le_iff₀ h0).2 (h L hL)

lemma isLeast_of_le {W : Weights n} (hW : Balanced W) {b : Biases n}
    (h : ∀ K : ℝ≥0, LipschitzWith K (network W b) → ‖product W‖ ≤ K) :
    IsLeast (lipschitzBounds W b) ‖product W‖₊ :=
  ⟨lipschitz_of_balanced hW b, fun K hK => h K hK⟩

/-! ## Biases for which all the neurons are active near the origin -/

section Active

variable (W : Weights n)

/-- A common bound of the norms of the partial products. -/
noncomputable def level : ℝ := ∑ k, ‖partialProduct W k‖

lemma norm_le_level (k) : ‖partialProduct W k‖ ≤ level W :=
  Finset.single_le_sum (f := fun k => ‖partialProduct W k‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ k)

/-- The activation values at the origin: `0` at the input, `level` at the hidden neurons. -/
noncomputable def base : Layers n := fun k _ => if k = 0 then 0 else level W

/-- Biases which put the activation values at the origin at `base`. -/
noncomputable def activeBias : Biases n :=
  Fin.lastCases (motive := fun k : Fin (ℓ + 1) => Fin (n k.succ) → ℝ) (fun _ => 0)
    fun k => (fun _ => level W) - W k.castSucc *ᵥ base W k.castSucc

lemma activeBias_castSucc (k : Fin ℓ) :
    activeBias W k.castSucc = (fun _ => level W) - W k.castSucc *ᵥ base W k.castSucc :=
  Fin.lastCases_castSucc ..

lemma abs_mulVec_le {a c : ℕ} (A : Matrix (Fin c) (Fin a) ℝ) (x : EuclideanSpace ℝ (Fin a))
    (i : Fin c) : |(A *ᵥ x.ofLp) i| ≤ ‖A‖ * ‖x‖ := by
  have h1 := PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin c)) i
  exact h1.trans (l2_opNorm_mulVec A x)

lemma activation_active (x : EuclideanSpace ℝ (Fin (n 0))) (hx : ‖x‖ ≤ 1) :
    ∀ k, activation W (activeBias W) x.ofLp k =
      partialProduct W k.castSucc *ᵥ x.ofLp + base W k := by
  intro k
  induction k using Fin.induction with
  | zero =>
    have h1 : ∀ u : Fin (n 0) → ℝ, u = (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) *ᵥ u + fun _ => 0 :=
      fun u => by rw [one_mulVec]; exact (add_zero u).symm
    have h2 : base W 0 = fun _ => 0 := by ext; simp [base]
    rw [h2]
    exact h1 x.ofLp
  | succ k ih =>
    have e : W k.castSucc *ᵥ (partialProduct W k.castSucc.castSucc *ᵥ x.ofLp +
        base W k.castSucc) + activeBias W k.castSucc =
        partialProduct W k.succ.castSucc *ᵥ x.ofLp + fun _ => level W := by
      rw [activeBias_castSucc, mulVec_add, mulVec_mulVec]
      exact add_add_sub_cancel _ _ _
    have h3 : base W k.succ = fun _ => level W := by ext; simp [base, Fin.succ_ne_zero]
    rw [activation_succ, ih, e, h3]
    ext i
    refine max_eq_left ?_
    have h1 := abs_mulVec_le (partialProduct W k.succ.castSucc) x i
    have h2 : ‖partialProduct W k.succ.castSucc‖ * ‖x‖ ≤ level W :=
      (mul_le_of_le_one_right (norm_nonneg _) hx).trans (norm_le_level W _)
    change 0 ≤ (partialProduct W k.succ.castSucc *ᵥ x.ofLp) i + level W
    linarith [neg_abs_le ((partialProduct W k.succ.castSucc *ᵥ x.ofLp) i)]

theorem norm_le_active (K : ℝ≥0) (hK : LipschitzWith K (network W (activeBias W))) :
    ‖product W‖ ≤ K := by
  have h1 : ∀ x : EuclideanSpace ℝ (Fin (n 0)), ‖x‖ ≤ 1 →
      ‖(WithLp.toLp 2 (product W *ᵥ x.ofLp) : EuclideanSpace ℝ _)‖ ≤ K * ‖x‖ := by
    intro x hx
    have h := hK.dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
    refine le_of_eq_of_le (congrArg _ ?_) h
    rw [network, network, activation_active W x hx,
      activation_active W 0 (by rw [norm_zero]; exact zero_le_one), ← WithLp.toLp_sub]
    congr 1
    rw [add_sub_add_right_eq_sub, ← mulVec_sub, add_sub_add_right_eq_sub, ← mulVec_sub,
      mulVec_mulVec]
    rw [WithLp.ofLp_zero, sub_zero]
    rfl
  refine norm_le_of_mulVec K.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have := h1 0 (by rw [norm_zero]; exact zero_le_one)
    exact this
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h := h1 (‖x‖⁻¹ • x) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne'])
    rw [WithLp.ofLp_smul, mulVec_smul, WithLp.toLp_smul, norm_smul, norm_smul, norm_inv, norm_norm,
      mul_left_comm] at h
    exact le_of_mul_le_mul_left h (inv_pos.2 hx0)

end Active

/-! ## Nonnegative weights: large inputs -/

section Nonnegative

variable {W : Weights n}

lemma abs_relu_sub_le (a c : ℝ) : |max a 0 - max c 0| ≤ |a - c| :=
  abs_max_sub_max_le_abs a c 0

lemma abs_affine_sub_le {a c : ℕ} (A : Matrix (Fin c) (Fin a) ℝ) (β : Fin c → ℝ) {u z : Fin a → ℝ}
    {r C : ℝ} (h : ∀ j, |u j - r * z j| ≤ C) (i : Fin c) :
    |(A *ᵥ u) i + β i - r * (A *ᵥ z) i| ≤ ∑ j, |A i j| * C + |β i| := by
  have h2 : (A *ᵥ u) i + β i - r * (A *ᵥ z) i = ∑ j, A i j * (u j - r * z j) + β i := by
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    have : ∀ j, r * (A i j * z j) = A i j * (r * z j) := fun j => by ring
    simp only [this]
    ring
  rw [h2]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)) le_rfl)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

/-- On a nonnegative ray the activation values differ from the linear ones by a bounded vector. -/
lemma activation_ray (hW : Nonneg W) (b : Biases n) {x : Fin (n 0) → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∀ k, ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → ∀ i,
      |activation W b (r • x) k i - r * (partialProduct W k.castSucc *ᵥ x) i| ≤ C := by
  intro k
  induction k using Fin.induction with
  | zero =>
    refine ⟨0, fun r _ i => le_of_eq ?_⟩
    have h1 : ∀ i : Fin (n 0), |(r • x) i - r * ((1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) *ᵥ x) i| =
        0 := fun i => by simp
    exact h1 i
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨∑ i, (∑ j, |W k.castSucc i j| * C + |b k.castSucc i|), fun r hr i => ?_⟩
    set a := activation W b (r • x) k.castSucc with ha
    set z := partialProduct W k.castSucc.castSucc *ᵥ x with hz
    have hz0 : ∀ j, 0 ≤ z j := fun j => mulVec_nonneg' (partialProduct_nonneg hW _) hx j
    have e : partialProduct W k.succ.castSucc *ᵥ x = W k.castSucc *ᵥ z := (mulVec_mulVec ..).symm
    have h0 : r * (W k.castSucc *ᵥ z) i = max (r * (W k.castSucc *ᵥ z) i) 0 :=
      (max_eq_left (mul_nonneg hr (mulVec_nonneg' (hW _) hz0 i))).symm
    have h1 : |activation W b (r • x) k.succ i - r * (W k.castSucc *ᵥ z) i| ≤
        |(W k.castSucc *ᵥ a) i + b k.castSucc i - r * (W k.castSucc *ᵥ z) i| := by
      have h5 := abs_relu_sub_le ((W k.castSucc *ᵥ a) i + b k.castSucc i)
        (r * (W k.castSucc *ᵥ z) i)
      rw [← h0] at h5
      exact h5
    have h4 : ∑ j, |W k.castSucc i j| * C + |b k.castSucc i| ≤
        ∑ i, (∑ j, |W k.castSucc i j| * C + |b k.castSucc i|) := by
      refine Finset.single_le_sum (f := fun i => ∑ j, |W k.castSucc i j| * C + |b k.castSucc i|)
        (fun i _ => add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) ?_)
          (abs_nonneg _)) (Finset.mem_univ i)
      exact (abs_nonneg _).trans (hC r hr j)
    rw [e]
    exact h1.trans ((abs_affine_sub_le _ _ (hC r hr) i).trans h4)

/-- For nonnegative weights, every Lipschitz constant of the network bounds the norm of the
product. -/
theorem norm_le_of_nonneg (hW : Nonneg W) (b : Biases n) (K : ℝ≥0)
    (hK : LipschitzWith K (network W b)) : ‖product W‖ ≤ K := by
  have hnn : ∀ x : EuclideanSpace ℝ (Fin (n 0)), (∀ i, 0 ≤ x.ofLp i) →
      ‖(WithLp.toLp 2 (product W *ᵥ x.ofLp) : EuclideanSpace ℝ _)‖ ≤ K * ‖x‖ := by
    intro x hx
    obtain ⟨C, hC⟩ := activation_ray hW b hx (Fin.last ℓ)
    set y : EuclideanSpace ℝ (Fin (n (Fin.last (ℓ + 1)))) := WithLp.toLp 2 (product W *ᵥ x.ofLp)
    have hdiff : ∃ D : ℝ, ∀ r : ℝ, 0 ≤ r → ‖network W b (r • x) - r • y‖ ≤ D := by
      refine ⟨√(∑ i, (∑ j, |W (Fin.last ℓ) i j| * C + |b (Fin.last ℓ) i|) ^ 2), fun r hr => ?_⟩
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Real.norm_eq_abs]
      have h := abs_affine_sub_le (W (Fin.last ℓ)) (b (Fin.last ℓ)) (hC r hr) i
      rw [mulVec_mulVec] at h
      exact h
    obtain ⟨D, hD⟩ := hdiff
    have hr : ∀ r : ℝ, 0 ≤ r → r * ‖y‖ ≤ r * (K * ‖x‖) + (D + ‖network W b 0‖) := by
      intro r hr
      have h1 := hK.dist_le_mul (r • x) 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_smul, Real.norm_of_nonneg hr] at h1
      have h2 : r * ‖y‖ = ‖r • y‖ := by rw [norm_smul, Real.norm_of_nonneg hr]
      have h3 : ‖r • y‖ ≤ ‖network W b (r • x) - r • y‖ + ‖network W b (r • x) - network W b 0‖ +
          ‖network W b 0‖ := by
        have : r • y = -(network W b (r • x) - r • y) +
          (network W b (r • x) - network W b 0) + network W b 0 := by abel
        calc ‖r • y‖ = ‖-(network W b (r • x) - r • y) +
              (network W b (r • x) - network W b 0) + network W b 0‖ := congrArg _ this
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans_eq
              (by rw [norm_neg])) _)
      have h4 := hD r hr
      rw [h2]
      linarith
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖y‖ - K * ‖x‖ := sub_pos.2 hlt
    have hM : 0 ≤ D + ‖network W b 0‖ :=
      add_nonneg ((norm_nonneg _).trans (hD 0 le_rfl)) (norm_nonneg _)
    have := hr ((D + ‖network W b 0‖ + 1) / (‖y‖ - K * ‖x‖))
      (div_nonneg (by linarith) hpos.le)
    have e : (D + ‖network W b 0‖ + 1) / (‖y‖ - K * ‖x‖) * (‖y‖ - K * ‖x‖) =
      D + ‖network W b 0‖ + 1 := div_mul_cancel₀ _ hpos.ne'
    rw [mul_sub] at e
    linarith
  refine norm_le_of_mulVec K.2 fun x => ?_
  let z : EuclideanSpace ℝ (Fin (n 0)) := WithLp.toLp 2 fun i => |x.ofLp i|
  have hz : ‖z‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [z]
  have h := hnn z fun i => abs_nonneg _
  rw [hz] at h
  refine le_trans ?_ h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  simp only [mulVec, dotProduct, z]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact le_of_eq (congrArg (· * |x.ofLp j|) (abs_of_nonneg (partialProduct_nonneg hW _ i j)))

end Nonnegative

end LipSDPExactness
