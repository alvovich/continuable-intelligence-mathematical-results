import FranklCoatom.Optimality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
# Reduction of the weighting test for the seed `{∅, X}`

Section 3 of the note. The core is `X = Fin n` and the seed is `{∅, X}`. A trace `H` of a
class `V` is seed-stable when it is a nonempty union-closed family of members of `V` that is
closed under union with the seed members. The weighting test for a probability weighting `w`
on `X` asks that the sum of `w(S) - 1/2` over every seed-stable trace be nonnegative.

For every `V` containing the seed, the test holds exactly when `w(D) ≥ 1/2` for every nonempty
`D ∈ V`. For `V_d = {∅} ∪ {D : d ≤ |D|}` with `1 ≤ d ≤ n`, such a weighting exists exactly when
`n ≤ 2d`: the uniform weighting works when `n ≤ 2d`, and when `2d < n` the cyclic intervals of
length `d` have average weight `d/n < 1/2`.
-/

namespace FranklCoatom

open Finset
open scoped BigOperators

variable {n : ℕ}

/-- The weight of a core set. -/
def weight (w : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ x ∈ S, w x

/-- A probability weighting on the core. -/
def IsProbability (w : Fin n → ℝ) : Prop := (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

/-- A seed-stable trace of the class `V` for the seed `{∅, X}`: a nonempty union-closed family
of members of `V`, closed under union with `∅` and with `X`. -/
def SeedStable (V H : Finset (Finset (Fin n))) : Prop :=
  H.Nonempty ∧ H ⊆ V ∧ (∀ S ∈ H, ∀ T ∈ H, S ∪ T ∈ H) ∧ ∀ S ∈ H, S ∪ univ ∈ H

/-- The weighting test for the seed `{∅, X}` and the class `V`: the sum of `w(S) - 1/2` over
every seed-stable trace is nonnegative. -/
def WeightingTest (V : Finset (Finset (Fin n))) (w : Fin n → ℝ) : Prop :=
  ∀ H, SeedStable V H → 0 ≤ ∑ S ∈ H, (weight w S - 1 / 2)

theorem weight_nonneg {w : Fin n → ℝ} (hw : IsProbability w) (S : Finset (Fin n)) :
    0 ≤ weight w S :=
  sum_nonneg fun x _ ↦ hw.1 x

theorem weight_empty (w : Fin n → ℝ) : weight w ∅ = 0 := sum_empty

theorem weight_univ {w : Fin n → ℝ} (hw : IsProbability w) : weight w univ = 1 := hw.2

theorem univ_ne_empty_of_probability {w : Fin n → ℝ} (hw : IsProbability w) :
    (univ : Finset (Fin n)) ≠ ∅ := by
  intro h
  have h1 := weight_univ hw
  rw [h, weight, sum_empty] at h1
  exact zero_ne_one h1

/-- For every class `V` containing the seed `{∅, X}`, the weighting test holds for a
probability weighting `w` exactly when `w(D) ≥ 1/2` for every nonempty `D ∈ V`. Necessity uses
the chain `{∅, D, X}`; for sufficiency, every seed-stable trace contains `X`, whose term
offsets that of `∅`, and every other term is nonnegative. -/
theorem weightingTest_iff (V : Finset (Finset (Fin n))) (empty_mem : ∅ ∈ V)
    (univ_mem : univ ∈ V) {w : Fin n → ℝ} (hw : IsProbability w) :
    WeightingTest V w ↔ ∀ D ∈ V, D.Nonempty → 1 / 2 ≤ weight w D := by
  have hne := univ_ne_empty_of_probability hw
  constructor
  · intro test D hD hDne
    by_cases htop : D = univ
    · rw [htop, weight_univ hw]; norm_num
    have hD0 : D ≠ ∅ := hDne.ne_empty
    let H : Finset (Finset (Fin n)) := {∅, D, univ}
    have stable : SeedStable V H := by
      refine ⟨⟨∅, by simp [H]⟩, ?_, ?_, ?_⟩
      · intro S hS
        simp only [H, mem_insert, mem_singleton] at hS
        rcases hS with rfl | rfl | rfl <;> assumption
      · intro S hS T hT
        simp only [H, mem_insert, mem_singleton] at hS hT ⊢
        rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl <;> simp
      · intro S _
        simp [H]
    have hsum := test H stable
    have hnot1 : (∅ : Finset (Fin n)) ∉ ({D, univ} : Finset (Finset (Fin n))) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨Ne.symm hD0, Ne.symm hne⟩
    have hnot2 : D ∉ ({univ} : Finset (Finset (Fin n))) := by
      simpa using htop
    rw [show H = insert ∅ (insert D {univ}) from rfl, sum_insert hnot1, sum_insert hnot2,
      sum_singleton, weight_univ hw] at hsum
    rw [weight_empty] at hsum
    linarith
  · intro half H ⟨⟨S₀, hS₀⟩, hsub, _, hstab⟩
    have huniv : (univ : Finset (Fin n)) ∈ H := by
      have h := hstab S₀ hS₀
      rwa [union_eq_right.mpr (subset_univ S₀)] at h
    have hterm : ∀ S ∈ H, S ≠ ∅ → 0 ≤ weight w S - 1 / 2 := by
      intro S hS hS0
      linarith [half S (hsub hS) (nonempty_iff_ne_empty.mpr hS0)]
    by_cases h0 : (∅ : Finset (Fin n)) ∈ H
    · rw [← add_sum_erase H _ h0]
      have hu' : (univ : Finset (Fin n)) ∈ H.erase ∅ := mem_erase.mpr ⟨hne, huniv⟩
      rw [← add_sum_erase (H.erase ∅) _ hu', weight_univ hw]
      have hrest : 0 ≤ ∑ S ∈ (H.erase ∅).erase univ, (weight w S - 1 / 2) := by
        refine sum_nonneg fun S hS ↦ ?_
        have hS' := mem_of_mem_erase hS
        exact hterm S (mem_of_mem_erase hS') (ne_of_mem_erase hS')
      rw [weight_empty]
      linarith
    · refine sum_nonneg fun S hS ↦ hterm S hS ?_
      rintro rfl
      exact h0 hS

/-- The existence form of the reduction. -/
theorem exists_weightingTest_iff (V : Finset (Finset (Fin n))) (empty_mem : ∅ ∈ V)
    (univ_mem : univ ∈ V) :
    (∃ w : Fin n → ℝ, IsProbability w ∧ WeightingTest V w) ↔
      ∃ w : Fin n → ℝ, IsProbability w ∧ ∀ D ∈ V, D.Nonempty → 1 / 2 ≤ weight w D := by
  constructor
  · rintro ⟨w, hw, test⟩
    exact ⟨w, hw, (weightingTest_iff V empty_mem univ_mem hw).mp test⟩
  · rintro ⟨w, hw, half⟩
    exact ⟨w, hw, (weightingTest_iff V empty_mem univ_mem hw).mpr half⟩

/-- The class `V_d = {∅} ∪ {D ⊆ X : d ≤ |D|}`. -/
def classV (n d : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun D ↦ D = ∅ ∨ d ≤ D.card

/-- When `2d < n`, every weighting has a cyclic interval of length `d` with weight below
`1/2`: the `n` cyclic intervals have total weight `d`. -/
theorem exists_light_interval {d : ℕ} (hd : d ≤ n) [NeZero n] (subhalf : 2 * d < n)
    {w : Fin n → ℝ} (hw : IsProbability w) :
    ∃ D : Finset (Fin n), D.card = d ∧ weight w D < 1 / 2 := by
  let shift : Fin d → Fin n := fun i ↦ Fin.castLE hd i
  let D : Fin n → Finset (Fin n) := fun k ↦ univ.image fun i ↦ k + shift i
  have hinj (k : Fin n) : Function.Injective fun i ↦ k + shift i := by
    intro i j h
    exact Fin.castLE_injective hd (add_left_cancel h)
  have hcard (k : Fin n) : (D k).card = d := by
    simp [D, card_image_of_injective _ (hinj k)]
  have hweight (k : Fin n) : weight w (D k) = ∑ i, w (k + shift i) := by
    simp only [weight, D]
    rw [sum_image fun i _ j _ h ↦ hinj k h]
  have htotal : ∑ k, weight w (D k) = d := by
    simp only [hweight]
    rw [sum_comm]
    have hrow (i : Fin d) : ∑ k : Fin n, w (k + shift i) = 1 := by
      rw [← hw.2]
      exact Fintype.sum_equiv (Equiv.addRight (shift i)) _ _ fun _ ↦ rfl
    simp [hrow]
  have hlt : ∑ k, weight w (D k) < ∑ _k : Fin n, (1 / 2 : ℝ) := by
    rw [htotal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (2 * d : ℝ) < n := by exact_mod_cast subhalf
    linarith
  obtain ⟨k, _, hk⟩ := exists_lt_of_sum_lt hlt
  exact ⟨D k, hcard k, hk⟩

/-- For `1 ≤ d ≤ n`, a probability weighting with `w(D) ≥ 1/2` for every nonempty `D ∈ V_d`
exists exactly when `n ≤ 2d`. -/
theorem exists_half_weighting_classV_iff {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (∃ w : Fin n → ℝ, IsProbability w ∧ ∀ D ∈ classV n d, D.Nonempty → 1 / 2 ≤ weight w D) ↔
      n ≤ 2 * d := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · rintro ⟨w, hw, half⟩
    by_contra hle
    have hlt := not_le.mp hle
    obtain ⟨D, hD, hlight⟩ := exists_light_interval hdn hlt hw
    have hmem : D ∈ classV n d := by simp [classV, hD]
    have hne : D.Nonempty := card_pos.mp (by omega)
    linarith [half D hmem hne]
  · intro hle
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun _ ↦ 1 / (n : ℝ), ⟨fun _ ↦ by positivity, ?_⟩, ?_⟩
    · simp [hnR.ne']
    · intro D hD hDne
      have hcard : d ≤ D.card := by
        simp only [classV, mem_filter, mem_univ, true_and] at hD
        exact hD.resolve_left hDne.ne_empty
      simp only [weight, sum_const, nsmul_eq_mul]
      have h1 : (n : ℝ) ≤ 2 * D.card := by exact_mod_cast hle.trans (by omega)
      rw [mul_one_div, le_div_iff₀ hnR]
      linarith

/-- The cutoff for `V_d`: for `1 ≤ d ≤ n`, a probability weighting passing the weighting test
for the seed `{∅, X}` and the class `V_d` exists exactly when `n ≤ 2d`. -/
theorem classV_weightingTest_iff {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (∃ w : Fin n → ℝ, IsProbability w ∧ WeightingTest (classV n d) w) ↔ n ≤ 2 * d := by
  have empty_mem : ∅ ∈ classV n d := by simp [classV]
  have univ_mem : univ ∈ classV n d := by simp [classV, hdn]
  rw [exists_weightingTest_iff _ empty_mem univ_mem]
  exact exists_half_weighting_classV_iff hd1 hdn

end FranklCoatom
