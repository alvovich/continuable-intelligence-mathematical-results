import LipSDPExactness.Layers

set_option autoImplicit false

/-!
# Every `ρ` above the squared norm of the product is feasible

For nonnegative weights.
-/

namespace LipSDPExactness

open Matrix Filter Topology
open scoped NNReal Matrix.Norms.L2Operator

variable {ℓ : ℕ} {n : Fin (ℓ + 2) → ℕ}

lemma mulVec_nonneg' {a c : ℕ} {A : Matrix (Fin c) (Fin a) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {v : Fin a → ℝ} (hv : ∀ j, 0 ≤ v j) (i : Fin c) : 0 ≤ (A *ᵥ v) i := by
  simp only [mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hv j)

/-- A strict positive supersolution for a nonnegative matrix of norm less than `ρ`. -/
lemma exists_pos_mulVec_lt {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    {ρ : ℝ} (hρ : ‖G‖ < ρ) : ∃ v : Fin d → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (G *ᵥ v) i < ρ * v i := by
  have hρ0 : 0 < ρ := (norm_nonneg G).trans_lt hρ
  set H : Matrix (Fin d) (Fin d) ℝ := ρ⁻¹ • G with hH
  have hHn : ‖H‖ < 1 := by
    rw [hH, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ0.le), inv_mul_lt_iff₀ hρ0, mul_one]
    exact hρ
  have hH0 : ∀ i j, 0 ≤ H i j := fun i j => mul_nonneg (inv_nonneg.2 hρ0.le) (hG i j)
  have hw : ∀ N i, 0 ≤ ((H ^ N) *ᵥ (fun _ => 1 : Fin d → ℝ)) i := by
    intro N
    induction N with
    | zero => intro i; simp
    | succ N ih =>
      intro i
      rw [pow_succ', ← mulVec_mulVec]
      exact mulVec_nonneg' hH0 ih i
  have hlim : Tendsto (fun N => (H ^ N) *ᵥ (fun _ => 1 : Fin d → ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => H ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hHn
    have h2 : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => M *ᵥ (fun _ => 1 : Fin d → ℝ) :=
      continuous_id.matrix_mulVec continuous_const
    have h3 := (h2.tendsto 0).comp h1
    rw [zero_mulVec] at h3
    exact h3
  have hev : ∀ᶠ N in atTop, ∀ i, ((H ^ N) *ᵥ (fun _ => 1 : Fin d → ℝ)) i < 1 :=
    eventually_all.2 fun i => (tendsto_pi_nhds.1 hlim i).eventually (gt_mem_nhds (by simp))
  obtain ⟨N, hN, hN1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  refine ⟨∑ k ∈ Finset.range N, (H ^ k) *ᵥ (fun _ => 1 : Fin d → ℝ), fun i => ?_, fun i => ?_⟩
  · rw [Finset.sum_apply]
    refine Finset.sum_pos' (fun k _ => hw k i) ⟨0, Finset.mem_range.2 hN1, by simp⟩
  · have e : H *ᵥ (∑ k ∈ Finset.range N, (H ^ k) *ᵥ (fun _ => 1 : Fin d → ℝ)) + (fun _ => 1) =
        ∑ k ∈ Finset.range N, (H ^ k) *ᵥ (fun _ => 1 : Fin d → ℝ) + (H ^ N) *ᵥ fun _ => 1 := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ', mulVec_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by rw [pow_succ', mulVec_mulVec]
      · simp
    have hi := congrFun e i
    simp only [Pi.add_apply] at hi
    have hG' : G = ρ • H := by rw [hH, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
    rw [hG', smul_mulVec, Pi.smul_apply, smul_eq_mul]
    refine mul_lt_mul_of_pos_left ?_ hρ0
    linarith [hN i]

lemma partialProduct_succ (W : Weights n) (k : Fin (ℓ + 1)) :
    partialProduct W k.succ = W k * partialProduct W k.castSucc := rfl

lemma partialProduct_zero (W : Weights n) : partialProduct W 0 = 1 := rfl

lemma product_eq (W : Weights n) :
    product W = W (Fin.last ℓ) * partialProduct W (Fin.last ℓ).castSucc := rfl

lemma partialProduct_nonneg {W : Weights n} (hW : Nonneg W) :
    ∀ k i j, 0 ≤ partialProduct W k i j := by
  intro k
  induction k using Fin.induction with
  | zero =>
    intro i j
    rw [partialProduct_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [partialProduct_succ, mul_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (hW k i c) (ih c j)

/-- The forward recursion with a constant `ε` added at every layer. -/
noncomputable def forward (W : Weights n) (v₀ : Fin (n 0) → ℝ) (ε : ℝ) : Layers n :=
  Fin.induction v₀ fun k vk => W k.castSucc *ᵥ vk + fun _ => ε

/-- The backward recursion started from the gradient of the last layer. -/
noncomputable def backward (W : Weights n) (q : Fin (n (Fin.last ℓ).castSucc) → ℝ) : Layers n :=
  Fin.reverseInduction (motive := fun k : Fin (ℓ + 1) => Fin (n k.castSucc) → ℝ) q
    fun k pk => (W k.castSucc)ᵀ *ᵥ pk

lemma forward_succ (W : Weights n) (v₀ : Fin (n 0) → ℝ) (ε : ℝ) (k : Fin ℓ) :
    forward W v₀ ε k.succ = W k.castSucc *ᵥ forward W v₀ ε k.castSucc + fun _ => ε := rfl

lemma backward_last (W : Weights n) (q : Fin (n (Fin.last ℓ).castSucc) → ℝ) :
    backward W q (Fin.last ℓ) = q := Fin.reverseInduction_last ..

lemma backward_castSucc (W : Weights n) (q : Fin (n (Fin.last ℓ).castSucc) → ℝ) (k : Fin ℓ) :
    backward W q k.castSucc = (W k.castSucc)ᵀ *ᵥ backward W q k.succ :=
  Fin.reverseInduction_castSucc ..

lemma forward_pos {W : Weights n} (hW : Nonneg W) {v₀ : Fin (n 0) → ℝ} (hv : ∀ i, 0 < v₀ i)
    {ε : ℝ} (hε : 0 < ε) : ∀ k i, 0 < forward W v₀ ε k i := by
  intro k
  induction k using Fin.induction with
  | zero => exact hv
  | succ k ih =>
    intro i
    rw [forward_succ]
    exact add_pos_of_nonneg_of_pos (mulVec_nonneg' (hW _) (fun j => (ih j).le) i) hε

lemma backward_nonneg {W : Weights n} (hW : Nonneg W) {q : Fin (n (Fin.last ℓ).castSucc) → ℝ}
    (hq : ∀ i, 0 ≤ q i) : ∀ k i, 0 ≤ backward W q k i := by
  intro k
  induction k using Fin.reverseInduction with
  | last => rw [backward_last]; exact hq
  | cast k ih =>
    rw [backward_castSucc]
    exact fun i => mulVec_nonneg' (fun a c => hW k.castSucc c a) ih i

lemma forward_zero (W : Weights n) (v₀ : Fin (n 0) → ℝ) :
    ∀ k, forward W v₀ 0 k = partialProduct W k.castSucc *ᵥ v₀ := by
  intro k
  induction k using Fin.induction with
  | zero => exact (one_mulVec v₀).symm
  | succ k ih =>
    rw [forward_succ, ih]
    have h : partialProduct W k.succ.castSucc =
      W k.castSucc * partialProduct W k.castSucc.castSucc := rfl
    rw [h, ← mulVec_mulVec]
    exact add_zero _

/-- The backward recursion is the transposed product. -/
lemma backward_zero (W : Weights n) (q : Fin (n (Fin.last ℓ).castSucc) → ℝ) :
    backward W q 0 = (partialProduct W (Fin.last ℓ).castSucc)ᵀ *ᵥ q := by
  have h : ∀ k, (partialProduct W k.castSucc)ᵀ *ᵥ backward W q k =
      (partialProduct W (Fin.last ℓ).castSucc)ᵀ *ᵥ q := by
    intro k
    induction k using Fin.reverseInduction with
    | last => rw [backward_last]
    | cast k ih =>
      rw [backward_castSucc, mulVec_mulVec, ← transpose_mul]
      exact ih
  have h1 : ∀ u : Fin (n 0) → ℝ, u = (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ)ᵀ *ᵥ u := fun u => by
    rw [transpose_one, one_mulVec]
  exact (h1 (backward W q 0)).trans (h 0)

lemma continuous_forward (W : Weights n) (v₀ : Fin (n 0) → ℝ) :
    ∀ k, Continuous fun ε => forward W v₀ ε k := by
  intro k
  induction k using Fin.induction with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [forward_succ]
    exact (continuous_const.matrix_mulVec ih).add (continuous_pi fun _ => continuous_id)

/-- Every `ρ` above the squared norm of the product is feasible. -/
theorem feasible_of_gt {W : Weights n} (hW : Nonneg W) {ρ : ℝ} (hρ : ‖product W‖ ^ 2 < ρ) :
    ∃ t, Feasible W ρ t := by
  have hP : ∀ i j, 0 ≤ ((product W)ᵀ * product W) i j := fun i j => by
    rw [mul_apply]
    exact Finset.sum_nonneg fun c _ =>
      mul_nonneg (partialProduct_nonneg hW _ c i) (partialProduct_nonneg hW _ c j)
  have hn : ‖(product W)ᵀ * product W‖ < ρ := by
    have := l2_opNorm_conjTranspose_mul_self (product W)
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rw [this, ← sq]
    exact hρ
  obtain ⟨v₀, hv₀, hlt⟩ := exists_pos_mulVec_lt _ hP hn
  let q : ℝ → Fin (n (Fin.last ℓ).castSucc) → ℝ := fun ε =>
    (W (Fin.last ℓ))ᵀ *ᵥ (W (Fin.last ℓ) *ᵥ forward W v₀ ε (Fin.last ℓ))
  have hq : Continuous q :=
    continuous_const.matrix_mulVec (continuous_const.matrix_mulVec (continuous_forward W v₀ _))
  have hc : Continuous fun ε => backward W (q ε) 0 := by
    simp only [backward_zero]
    exact continuous_const.matrix_mulVec hq
  have h0 : backward W (q 0) 0 = ((product W)ᵀ * product W) *ᵥ v₀ := by
    rw [backward_zero, product_eq, transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [q]
    rw [forward_zero, mulVec_mulVec _ (W (Fin.last ℓ)) (partialProduct W _)]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, backward W (q ε) 0 i < ρ * v₀ i := by
    refine eventually_all.2 fun i => ?_
    have hci : Continuous fun ε => backward W (q ε) 0 i := (continuous_apply i).comp hc
    refine (hci.continuousAt.eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    exact (congrFun h0 i).trans_lt (hlt i)
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hfp := forward_pos hW hv₀ hε0
  refine ⟨_, feasible_of_supersolution hW ((sq_nonneg _).trans hρ.le) (forward W v₀ ε)
    (backward W (q ε)) hfp (backward_nonneg hW ?_) ?_ (backward_castSucc W _) (backward_last W _)
    fun i => (hε i).le⟩
  · exact fun i => mulVec_nonneg' (fun a c => hW _ c a)
      (fun j => mulVec_nonneg' (hW _) (fun k => (hfp _ k).le) j) i
  · intro k i
    rw [forward_succ]
    exact le_add_of_nonneg_right (le_of_lt hε0)

end LipSDPExactness
