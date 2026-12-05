import SubsampledGaussian.Call
import SubsampledGaussian.Density

/-!
# Total variation is strictly subadditive

`E (X - 1)₊ < k γ E (Y - 1)₊` for the `k`-fold product, `k ≥ 2`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set

namespace SubsampledGaussian

instance : (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero).isOpenPosMeasure

instance (k : ℕ) : (stdPow k).IsOpenPosMeasure := by
  unfold stdPow EhrhardInterface.stdGaussian; infer_instance

/-- The partial products. -/
noncomputable def partLik (γ b : ℝ) {k : ℕ} (S : Finset (Fin k)) (x : Fin k → ℝ) : ℝ :=
  ∏ i ∈ S, mix γ b (x i)

theorem partLik_continuous (γ b : ℝ) {k : ℕ} (S : Finset (Fin k)) :
    Continuous (partLik γ b S) := by
  have := mix_continuous γ b
  unfold partLik; fun_prop

theorem partLik_pos {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (b : ℝ) {k : ℕ} (S : Finset (Fin k))
    (x : Fin k → ℝ) : 0 < partLik γ b S x :=
  Finset.prod_pos fun _ _ => mix_pos h0 h1 b _

/-- `E (mix - 1)₊`. -/
noncomputable def mixExcess (γ b : ℝ) : ℝ := ∫ z, max (mix γ b z - 1) 0 ∂gaussianReal 0 1

theorem integrable_mixExcess (γ b : ℝ) :
    Integrable (fun z => max (mix γ b z - 1) 0) (gaussianReal 0 1) :=
  ((integrable_mix γ b).sub (integrable_const 1)).pos_part

theorem mixExcess_eq {γ : ℝ} (h0 : 0 ≤ γ) (b : ℝ) :
    mixExcess γ b = γ * call (gaussianReal 0 1) (lik b) 1 := by
  have h : ∀ z, max (mix γ b z - 1) 0 = γ * max (lik b z - 1) 0 := fun z => by
    rw [mul_max_of_nonneg _ _ h0, mul_zero, mix]
    congr 1
    ring
  unfold mixExcess call
  simp_rw [h]
  rw [integral_const_mul]

/-- One factor of the mixed product. -/
noncomputable def factor (γ b : ℝ) {k : ℕ} (a : Fin k) (S : Finset (Fin k)) (j : Fin k) (z : ℝ) :
    ℝ :=
  if j = a then max (mix γ b z - 1) 0 else if j ∈ S then mix γ b z else 1

theorem prod_factor (γ b : ℝ) {k : ℕ} {a : Fin k} {S : Finset (Fin k)} (ha : a ∉ S)
    (x : Fin k → ℝ) :
    ∏ j, factor γ b a S j (x j) = max (mix γ b (x a) - 1) 0 * partLik γ b S x := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  · simp [factor]
  · have hsub : S ⊆ Finset.univ.erase a := fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hj), Finset.mem_univ j⟩
    rw [partLik, ← Finset.prod_subset hsub fun j hj hjS => by
      simp [factor, Finset.ne_of_mem_erase hj, hjS]]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ a := fun h => ha (h ▸ hj)
    simp [factor, hne, hj]

theorem integrable_factor (γ b : ℝ) {k : ℕ} (a : Fin k) (S : Finset (Fin k)) (j : Fin k) :
    Integrable (factor γ b a S j) (gaussianReal 0 1) := by
  unfold factor
  split_ifs
  · exact integrable_mixExcess γ b
  · exact integrable_mix γ b
  · exact integrable_const 1

theorem integrable_step (γ b : ℝ) {k : ℕ} {a : Fin k} {S : Finset (Fin k)} (ha : a ∉ S) :
    Integrable (fun x => max (mix γ b (x a) - 1) 0 * partLik γ b S x) (stdPow k) := by
  have h : Integrable (fun x : Fin k → ℝ => ∏ j, factor γ b a S j (x j)) (stdPow k) :=
    Integrable.fintype_prod fun j => integrable_factor γ b a S j
  simpa only [prod_factor γ b ha] using h

theorem integral_step (γ b : ℝ) {k : ℕ} {a : Fin k} {S : Finset (Fin k)} (ha : a ∉ S) :
    ∫ x, max (mix γ b (x a) - 1) 0 * partLik γ b S x ∂stdPow k = mixExcess γ b := by
  simp_rw [← prod_factor γ b ha]
  unfold stdPow EhrhardInterface.stdGaussian
  rw [integral_fintype_prod_eq_prod (factor γ b a S), Finset.prod_eq_single a]
  · simp [factor, mixExcess]
  · intro j _ hj
    by_cases hS : j ∈ S
    · simp [factor, hj, hS, integral_mix]
    · simp [factor, hj, hS]
  · simp

theorem integrable_partLik (γ b : ℝ) {k : ℕ} (S : Finset (Fin k)) :
    Integrable (partLik γ b S) (stdPow k) := by
  have h : Integrable (fun x : Fin k → ℝ => ∏ j, (if j ∈ S then mix γ b else fun _ => 1) (x j))
      (stdPow k) := Integrable.fintype_prod fun j => by
    split_ifs
    · exact integrable_mix γ b
    · exact integrable_const 1
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [partLik]
  rw [← Finset.prod_subset (Finset.subset_univ S) fun j _ hj => by simp [hj]]
  exact Finset.prod_congr rfl fun j hj => by simp [hj]

theorem step_le {m p : ℝ} (hp : 0 ≤ p) :
    max (m * p - 1) 0 ≤ max (m - 1) 0 * p + max (p - 1) 0 := by
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (m - 1) 0) hp
  have h2 := mul_nonneg (le_max_right (m - 1) 0) hp
  exact max_le (by linarith [le_max_left (p - 1) 0]) (by linarith [le_max_right (p - 1) 0])

theorem step_lt {m p : ℝ} (hp : 0 < p) (hm : 1 < m) (hp1 : p < 1) :
    max (m * p - 1) 0 < max (m - 1) 0 * p + max (p - 1) 0 := by
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ m - 1), max_eq_right (by linarith : p - 1 ≤ 0)]
  have := mul_pos (sub_pos.mpr hm) hp
  exact max_lt (by linarith) (by linarith)

section
variable {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) (b : ℝ) {k : ℕ}
include h0 h1

theorem call_insert_le {a : Fin k} {S : Finset (Fin k)} (ha : a ∉ S) :
    call (stdPow k) (partLik γ b (insert a S)) 1
      ≤ mixExcess γ b + call (stdPow k) (partLik γ b S) 1 := by
  rw [← integral_step γ b ha, call, call,
    ← integral_add (integrable_step γ b ha) (integrable_call (integrable_partLik γ b S) 1)]
  refine integral_mono (integrable_call (integrable_partLik γ b _) 1)
    ((integrable_step γ b ha).add (integrable_call (integrable_partLik γ b S) 1)) fun x => ?_
  simp only [partLik, Finset.prod_insert ha]
  exact step_le (partLik_pos h0 h1 b S x).le

theorem call_insert_lt (hb : 0 < b) {a : Fin k} {S : Finset (Fin k)} (ha : a ∉ S)
    (hS : S.Nonempty) :
    call (stdPow k) (partLik γ b (insert a S)) 1
      < mixExcess γ b + call (stdPow k) (partLik γ b S) 1 := by
  rw [← integral_step γ b ha, call, call,
    ← integral_add (integrable_step γ b ha) (integrable_call (integrable_partLik γ b S) 1)]
  refine integral_lt_of_le
    (integrable_call (integrable_partLik γ b _) 1)
    ((integrable_step γ b ha).add (integrable_call (integrable_partLik γ b S) 1))
    (fun x => ?_) ?_
  · simp only [partLik, Finset.prod_insert ha]
    exact step_le (partLik_pos h0 h1 b S x).le
  · have hcm := mix_continuous γ b
    have hcp := partLik_continuous γ b S
    set U : Set (Fin k → ℝ) := {x | 1 < mix γ b (x a)} ∩ {x | partLik γ b S x < 1} with hU
    have hUo : IsOpen U :=
      (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt hcp continuous_const)
    have hUne : U.Nonempty := by
      refine ⟨fun j => if j = a then b else 0, ?_, ?_⟩
      · have h : 1 < lik b b := by
          rw [lik, Real.one_lt_exp_iff]
          nlinarith
        simp only [mem_ofPred_eq, if_true, mix]
        nlinarith
      · have h : lik b 0 < 1 := by
          rw [lik, Real.exp_lt_one_iff]
          nlinarith
        have hm : mix γ b 0 < 1 := by
          rw [mix]; nlinarith
        simp only [mem_ofPred_eq, partLik]
        have hc : ∏ j ∈ S, mix γ b (if j = a then b else 0) = mix γ b 0 ^ S.card := by
          refine Finset.prod_eq_pow_card fun j hj => ?_
          rw [if_neg fun h : j = a => ha (h ▸ hj)]
        rw [hc]
        exact pow_lt_one₀ (mix_pos h0 h1 b 0).le hm hS.card_pos.ne'
    refine ((hUo.measure_pos (stdPow k) hUne).trans_le (measure_mono fun x hx => ?_)).ne'
    have h2 : partLik γ b (insert a S) x = mix γ b (x a) * partLik γ b S x :=
      Finset.prod_insert ha
    simp only [mem_ofPred_eq]
    rw [h2]
    exact step_lt (partLik_pos h0 h1 b S x) hx.1 hx.2

theorem call_partLik_le (S : Finset (Fin k)) :
    call (stdPow k) (partLik γ b S) 1 ≤ S.card * mixExcess γ b := by
  induction S using Finset.induction_on with
  | empty => simp [call, partLik]
  | insert a S ha ih =>
    have := call_insert_le h0 h1 b ha
    rw [Finset.card_insert_of_notMem ha]
    push_cast
    linarith

theorem call_prodLik_lt (hb : 0 < b) (hk : 1 < k) :
    call (stdPow k) (prodLik γ b k) 1 < k * γ * call (gaussianReal 0 1) (lik b) 1 := by
  let a : Fin k := ⟨0, zero_lt_one.trans hk⟩
  have ha : a ∉ Finset.univ.erase a := Finset.notMem_erase a _
  have hcard : (Finset.univ.erase a).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hne : (Finset.univ.erase a).Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  have h := call_insert_lt h0 h1 b hb ha hne
  rw [Finset.insert_erase (Finset.mem_univ a)] at h
  have h2 := call_partLik_le h0 h1 b (Finset.univ.erase a)
  rw [hcard, Nat.cast_sub hk.le, Nat.cast_one] at h2
  have h3 : call (stdPow k) (prodLik γ b k) 1 < k * mixExcess γ b := by
    have h4 : call (stdPow k) (prodLik γ b k) 1
      = call (stdPow k) (partLik γ b Finset.univ) 1 := rfl
    rw [h4]
    linarith
  rw [mixExcess_eq h0.le] at h3
  linarith

end

end SubsampledGaussian
