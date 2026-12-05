import Mathlib
import PrescribedRates.Statement

set_option autoImplicit false

open Finset

namespace PrescribedRates

/-- The elements of `A` in `[1, M]`. -/
noncomputable def lowPart (A : Set ℕ) (M : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 M).filter (· ∈ A)

/-- Membership in `lowPart`. -/
lemma mem_lowPart {A : Set ℕ} {M k : ℕ} : k ∈ lowPart A M ↔ (1 ≤ k ∧ k ≤ M) ∧ k ∈ A := by
  classical
  simp [lowPart, Finset.mem_filter, Finset.mem_Icc]

/-- The counting function of `A` at a real point `x ≥ 0` is the size of `lowPart A ⌊x⌋₊`. -/
lemma ncard_eq_card_lowPart (A : Set ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Set.ncard {k ∈ A | 1 ≤ k ∧ (k : ℝ) ≤ x} = (lowPart A ⌊x⌋₊).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_lowPart, Nat.le_floor_iff hx]
  tauto

/-- If the counting function of `A` grows from `x` to `y`, then `A` meets `(x, y]`. -/
lemma exists_mem_Ioc (A : Set ℕ) {x y : ℝ}
    (hlt : Set.ncard {k ∈ A | 1 ≤ k ∧ (k : ℝ) ≤ x} <
      Set.ncard {k ∈ A | 1 ≤ k ∧ (k : ℝ) ≤ y}) :
    ∃ k ∈ A, x < k ∧ (k : ℝ) ≤ y := by
  by_contra hne
  push Not at hne
  refine absurd hlt (not_lt.mpr (Set.ncard_le_ncard ?_ ?_))
  · rintro k ⟨hkA, hk1, hky⟩
    exact ⟨hkA, hk1, not_lt.mp fun hxk => (hne k hkA hxk).not_ge hky⟩
  · refine (Set.finite_Iic ⌊x⌋₊).subset ?_
    rintro k ⟨_, _, hkx⟩
    exact Nat.le_floor hkx

/-- The representation sets are finite when all coefficients are positive. -/
lemma rep_set_finite {h : ℕ} (A : Set ℕ) (b : Fin h → ℕ) (hb : ∀ i, 0 < b i) (N : ℕ) :
    {k : Fin h → ℕ | (∀ i, k i ∈ A) ∧ ∑ i, b i * k i = N}.Finite := by
  refine (Fintype.piFinset fun _ => Finset.range (N + 1)).finite_toSet.subset ?_
  rintro k ⟨_, hk⟩
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
  intro i
  have h1 : b i * k i ≤ ∑ j, b j * k j :=
    Finset.single_le_sum (f := fun j => b j * k j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h2 : k i ≤ b i * k i := Nat.le_mul_of_pos_left _ (hb i)
  omega

/-- Replacing a zero coordinate `i0` by `k0` adds `b i0 * k0` to the weighted sum. -/
lemma sum_update_zero {h : ℕ} (b k : Fin h → ℕ) (i0 : Fin h) (hk : k i0 = 0) (k0 : ℕ) :
    ∑ i, b i * Function.update k i0 k0 i = ∑ i, b i * k i + b i0 * k0 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i0), ← Finset.add_sum_erase _ _ (mem_univ i0),
    Function.update_self, hk]
  have : ∑ i ∈ univ.erase i0, b i * Function.update k i0 k0 i = ∑ i ∈ univ.erase i0, b i * k i :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this]
  ring

/-- The pigeonhole step of the necessary condition: the `h - 1` free coordinates taken in
`A ∩ [1, M]` give a value `s ≤ B M` (with `B = ∑ bᵢ`) whose representations, completed by any
`k0 ∈ A` in the coordinate `i0`, show `|A ∩ [1, M]| ^ (h - 1) ≤ (B M + 1) r(s + b_{i0} k0)`. -/
theorem exists_rep_ge {h : ℕ} (A : Set ℕ) (b : Fin h → ℕ) (hb : ∀ i, 0 < b i) (i0 : Fin h)
    (M : ℕ) : ∃ s ≤ (∑ i, b i) * M, ∀ k0 ∈ A,
      ((lowPart A M).card : ℝ) ^ (h - 1) ≤
        (((∑ i, b i) * M : ℕ) + 1 : ℝ) * rep A b (s + b i0 * k0) := by
  classical
  set B := ∑ i, b i with hB
  set Am := lowPart A M with hAm
  set S : Finset (Fin h → ℕ) := Fintype.piFinset fun i => if i = i0 then {0} else Am with hS
  have hmemS : ∀ k ∈ S, k i0 = 0 ∧ ∀ i, i ≠ i0 → k i ∈ Am := by
    intro k hk
    rw [hS, Fintype.mem_piFinset] at hk
    refine ⟨by simpa using hk i0, fun i hi => by simpa [hi] using hk i⟩
  have hcard : S.card = Am.card ^ (h - 1) := by
    rw [hS, Fintype.card_piFinset]
    have : ∀ i, (if i = i0 then ({0} : Finset ℕ) else Am).card =
        if i = i0 then 1 else Am.card := fun i => by split_ifs <;> simp
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite]
    simp [Finset.filter_ne', Finset.card_erase_of_mem]
  have hmaps : ∀ k ∈ S, (∑ i, b i * k i) ∈ Finset.range (B * M + 1) := by
    intro k hk
    obtain ⟨h0, hA⟩ := hmemS k hk
    rw [Finset.mem_range, Nat.lt_succ_iff, hB, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
    by_cases hi : i = i0
    · rw [hi, h0]
      exact Nat.zero_le _
    · exact (mem_lowPart.mp (hA i hi)).1.2
  have hpos : (0 : ℝ) < ((B * M : ℕ) : ℝ) + 1 := by positivity
  obtain ⟨s, hs, hfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (b := (S.card : ℝ) / (((B * M : ℕ) : ℝ) + 1))
    (by
      rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hpos.ne'])
  refine ⟨s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), fun k0 hk0 => ?_⟩
  set F := S.filter fun k => ∑ i, b i * k i = s with hF
  have hinj : Set.InjOn (fun k => Function.update k i0 k0) (F : Set (Fin h → ℕ)) := by
    intro k hk k' hk' hkk
    have h0 := (hmemS k (Finset.mem_filter.mp hk).1).1
    have h0' := (hmemS k' (Finset.mem_filter.mp hk').1).1
    funext i
    by_cases hi : i = i0
    · rw [hi, h0, h0']
    · have := congr_fun hkk i
      simpa [Function.update_of_ne hi] using this
  have hsub : ((F.image fun k => Function.update k i0 k0 : Finset (Fin h → ℕ)) : Set _) ⊆
      {k : Fin h → ℕ | (∀ i, k i ∈ A) ∧ ∑ i, b i * k i = s + b i0 * k0} := by
    intro k' hk'
    rw [Finset.coe_image] at hk'
    obtain ⟨k, hk, rfl⟩ := hk'
    have hkF := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
    obtain ⟨h0, hA⟩ := hmemS k hkF.1
    change (∀ i, Function.update k i0 k0 i ∈ A) ∧
      ∑ i, b i * Function.update k i0 k0 i = s + b i0 * k0
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = i0
      · rw [hi, Function.update_self]
        exact hk0
      · rw [Function.update_of_ne hi]
        exact (mem_lowPart.mp (hA i hi)).2
    · rw [sum_update_zero b k i0 h0 k0, hkF.2]
  have hrep : (F.card : ℝ) ≤ rep A b (s + b i0 * k0) := by
    rw [← Finset.card_image_of_injOn hinj]
    unfold rep
    rw [← Set.ncard_coe_finset]
    exact_mod_cast Set.ncard_le_ncard hsub (rep_set_finite A b hb _)
  have hfib' : (S.card : ℝ) ≤ (((B * M : ℕ) : ℝ) + 1) * F.card := by
    rw [div_le_iff₀ hpos] at hfib
    linarith
  calc ((Am.card : ℝ)) ^ (h - 1) = S.card := by rw [hcard]; push_cast; ring
    _ ≤ (((B * M : ℕ) : ℝ) + 1) * F.card := hfib'
    _ ≤ (((B * M : ℕ) : ℝ) + 1) * rep A b (s + b i0 * k0) :=
        mul_le_mul_of_nonneg_left hrep hpos.le

end PrescribedRates
