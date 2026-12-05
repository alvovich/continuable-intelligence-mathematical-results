import LipSDPExactness.Exact

set_option autoImplicit false

/-!
# The infimum is a minimum if no hidden neuron has a zero row

A damped linear trajectory bounds all the multipliers, so the feasible sets are compact.
-/

namespace LipSDPExactness

open Matrix Filter Topology
open scoped NNReal Matrix.Norms.L2Operator

variable {ℓ : ℕ} {n : Fin (ℓ + 2) → ℕ} {W : Weights n}

lemma partialProduct_one_pos (hW : Nonneg W) (hz : NoZeroRow W) :
    ∀ (k : Fin (ℓ + 1)) i, 0 < (partialProduct W k.castSucc *ᵥ fun _ => 1) i := by
  intro k
  induction k using Fin.induction with
  | zero =>
    have h : ∀ i, 0 < ((1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) *ᵥ fun _ => 1) i := fun i => by
      rw [one_mulVec]; exact zero_lt_one
    exact h
  | succ k ih =>
    intro i
    obtain ⟨j, hj⟩ := hz k i
    have e : partialProduct W k.succ.castSucc *ᵥ (fun _ => (1 : ℝ)) =
      W k.castSucc *ᵥ (partialProduct W k.castSucc.castSucc *ᵥ fun _ => 1) :=
    (mulVec_mulVec ..).symm
    rw [e]
    simp only [mulVec, dotProduct] at ih ⊢
    exact Finset.sum_pos' (fun c _ => mul_nonneg (hW _ _ _) (ih c).le)
      ⟨j, Finset.mem_univ j, mul_pos ((hW _ _ _).lt_of_ne' hj) (ih j)⟩

lemma quadForm_rho (ρ : ℝ) (t : Neuron n → ℝ) (x : Layers n) :
    quadForm W ρ t x = quadForm W 0 t x - ρ * ∑ i, x 0 i ^ 2 := by
  unfold quadForm
  ring

lemma continuous_quadForm (ρ : ℝ) (x : Layers n) : Continuous fun t => quadForm W ρ t x := by
  unfold quadForm
  fun_prop

/-- Feasible multipliers are bounded. -/
lemma exists_bound (hW : Nonneg W) (hz : NoZeroRow W) (R : ℝ) :
    ∃ C : Neuron n → ℝ, ∀ ρ t, ρ ≤ R → Feasible W ρ t → t ≤ C := by
  let z : Layers n := fun k => partialProduct W k.castSucc *ᵥ fun _ => 1
  let x : Layers n := fun k => (1 / 2 : ℝ) ^ (k : ℕ) • z k
  have hx : ∀ k i, 0 < x k i := fun k i =>
    mul_pos (pow_pos one_half_pos _) (partialProduct_one_pos hW hz k i)
  refine ⟨fun p => R * (∑ i, x 0 i ^ 2) / (2 * x p.1.succ p.2 ^ 2), fun ρ t hρ h => ?_⟩
  obtain ⟨-, ht, hq⟩ := (feasible_iff W ρ t).1 h
  have hxx := hq x
  have e : ∀ k : Fin ℓ, W k.castSucc *ᵥ x k.castSucc = (2 : ℝ) • x k.succ := by
    intro k
    have e1 : W k.castSucc *ᵥ z k.castSucc = z k.succ := mulVec_mulVec ..
    simp only [x]
    rw [mulVec_smul, e1]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring
  have hterm : ∀ k : Fin ℓ, ∀ i, t ⟨k, i⟩ * (x k.succ i * ((W k.castSucc *ᵥ x k.castSucc) i -
      x k.succ i)) = t ⟨k, i⟩ * x k.succ i ^ 2 := by
    intro k i
    rw [congrFun (e k) i, Pi.smul_apply, smul_eq_mul]
    ring
  unfold quadForm at hxx
  simp only [hterm] at hxx
  have hlast : 0 ≤ ∑ i, (W (Fin.last ℓ) *ᵥ x (Fin.last ℓ)) i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h0 : 0 ≤ ∑ i, x 0 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRρ := mul_le_mul_of_nonneg_right hρ h0
  rintro ⟨k, i⟩
  have hnn : ∀ (l : Fin ℓ) i, 0 ≤ t ⟨l, i⟩ * x l.succ i ^ 2 := fun l i =>
    mul_nonneg (ht _) (sq_nonneg _)
  have hle : t ⟨k, i⟩ * x k.succ i ^ 2 ≤ ∑ l : Fin ℓ, ∑ i, t ⟨l, i⟩ * x l.succ i ^ 2 :=
    (Finset.single_le_sum (f := fun i => t ⟨k, i⟩ * x k.succ i ^ 2) (fun i _ => hnn k i)
      (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun l : Fin ℓ => ∑ i, t ⟨l, i⟩ * x l.succ i ^ 2)
      (fun l _ => Finset.sum_nonneg fun i _ => hnn l i) (Finset.mem_univ k))
  have hpos := hx k.succ i
  refine (le_div_iff₀ (mul_pos two_pos (pow_pos hpos 2))).2 ?_
  have hfin : 2 * (t ⟨k, i⟩ * x k.succ i ^ 2) ≤ R * ∑ i, x 0 i ^ 2 := by linarith
  calc t ⟨k, i⟩ * (2 * x k.succ i ^ 2) = 2 * (t ⟨k, i⟩ * x k.succ i ^ 2) := by ring
    _ ≤ _ := hfin

/-- Attainment, for nonnegative weights. -/
theorem attained_of_nonneg (hW : Nonneg W) (hz : NoZeroRow W) :
    ‖product W‖ ∈ certifiedBounds W := by
  set c : ℝ := ‖product W‖ ^ 2 with hc
  let K : ℕ → Set (Neuron n → ℝ) := fun m => {t | Feasible W (c + 1 / ((m : ℝ) + 1)) t}
  obtain ⟨C, hC⟩ := exists_bound hW hz (c + 1)
  have hpos : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hc0 : 0 ≤ c := sq_nonneg _
  have hclosed : ∀ m, IsClosed (K m) := by
    intro m
    have : K m = {t | 0 ≤ t} ∩
        ⋂ x : Layers n, {t | quadForm W (c + 1 / ((m : ℝ) + 1)) t x ≤ 0} := by
      ext t
      simp only [K, Set.mem_ofPred_eq, feasible_iff, Set.mem_inter_iff, Set.mem_iInter, Pi.le_def,
        Pi.zero_apply]
      exact ⟨fun h => h.2, fun h => ⟨(add_pos_of_nonneg_of_pos hc0 (hpos m)).le, h⟩⟩
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun x =>
      isClosed_le (continuous_quadForm _ x) continuous_const)
  have hsub : ∀ m, K m ⊆ Set.Icc 0 C := by
    intro m t ht
    refine ⟨ht.2.1, hC _ t ?_ ht⟩
    have : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith
  have hmono : ∀ m, K (m + 1) ⊆ K m := by
    intro m t ht
    obtain ⟨-, h1, h2⟩ := (feasible_iff _ _ _).1 ht
    refine (feasible_iff _ _ _).2 ⟨(add_pos_of_nonneg_of_pos hc0 (hpos m)).le, h1, fun x => ?_⟩
    have h3 := h2 x
    rw [quadForm_rho] at h3 ⊢
    have h0 : 0 ≤ ∑ i, x 0 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h4 : 1 / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      linarith
    have h5 := mul_le_mul_of_nonneg_right (add_le_add_right h4 c) h0
    linarith
  have hne : ∀ m, (K m).Nonempty := fun m =>
    feasible_of_gt hW (lt_add_of_pos_right _ (hpos m))
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hmono hne
    (isCompact_Icc.of_isClosed_subset (hclosed 0) (hsub 0)) hclosed
  have ht' := fun m => (feasible_iff _ _ _).1 (Set.mem_iInter.1 ht m)
  refine ⟨c, t, (feasible_iff _ _ _).2 ⟨hc0, (ht' 0).2.1, fun x => ?_⟩,
    (Real.sqrt_sq (norm_nonneg _)).symm⟩
  have hl : Tendsto (fun m : ℕ => quadForm W 0 t x - (c + 1 / ((m : ℝ) + 1)) * ∑ i, x 0 i ^ 2)
      atTop (𝓝 (quadForm W 0 t x - (c + 0) * ∑ i, x 0 i ^ 2)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul
      tendsto_const_nhds)
  rw [add_zero, ← quadForm_rho] at hl
  refine le_of_tendsto' hl fun m => ?_
  rw [← quadForm_rho]
  exact (ht' m).2.2 x

/-- Attainment, for balanced weights. -/
theorem attained_of_balanced (hW : Balanced W) (hz : NoZeroRow W) :
    ‖product W‖ ∈ certifiedBounds W := by
  obtain ⟨s, hs, hn⟩ := hW.exists_signed
  have hz' : NoZeroRow (signed W s) := by
    intro k i
    obtain ⟨j, hj⟩ := hz k i
    refine ⟨j, ?_⟩
    have h0 : ∀ k i, s k i ≠ 0 := fun k i h => by
      have := hs k i
      rw [h] at this
      norm_num at this
    rw [signed_apply]
    exact mul_ne_zero (mul_ne_zero (h0 _ _) hj) (h0 _ _)
  have := attained_of_nonneg hn hz'
  rwa [certifiedBounds_signed hs, norm_product_signed hs] at this

end LipSDPExactness
