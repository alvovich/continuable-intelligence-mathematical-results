import Mathlib

/-!
# A part of small doubling

The lemma of Balog, Szemerédi and Gowers: if many differences of the elements of `A` lie in a small
set, then a large part of `A` has a small difference set.
-/

set_option autoImplicit false

open Finset
open scoped Pointwise

namespace ChowlaDoubling

/-- The elements of `A` at a difference in `S` from `a`. -/
def near (A S : Finset ℤ) (a : ℤ) : Finset ℤ := {b ∈ A | a - b ∈ S}

/-- The elements of `A` at a difference in `S` to `b`. -/
def into (A S : Finset ℤ) (b : ℤ) : Finset ℤ := {a ∈ A | a - b ∈ S}

theorem sum_card_into (A S : Finset ℤ) : ∑ b ∈ A, #(into A S b) = ∑ a ∈ A, #(near A S a) := by
  simp_rw [into, near, card_filter]
  exact sum_comm

/-- Pairs with few common neighbours. -/
def bad (A S : Finset ℤ) (γ : ℝ) (a a' : ℤ) : Prop :=
  (#(near A S a ∩ near A S a') : ℝ) < γ * #A

open Classical in
/-- The number of bad pairs in the sets `into A S b`, summed over `b`. -/
theorem sum_bad_le (A S : Finset ℤ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∑ b ∈ A, (#{q ∈ into A S b ×ˢ into A S b | bad A S γ q.1 q.2} : ℝ) ≤
      γ * #A * (#A) ^ 2 := by
  have h1 : ∀ b ∈ A, (#{q ∈ into A S b ×ˢ into A S b | bad A S γ q.1 q.2} : ℝ) =
      ∑ q ∈ A ×ˢ A, if bad A S γ q.1 q.2 ∧ b ∈ near A S q.1 ∩ near A S q.2 then 1 else 0 := by
    intro b hb
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext q
    simp only [mem_filter, mem_product, into, near, mem_inter]
    tauto
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ q ∈ A ×ˢ A,
      (∑ b ∈ A, if bad A S γ q.1 q.2 ∧ b ∈ near A S q.1 ∩ near A S q.2 then (1 : ℝ) else 0) ≤
        γ * #A := by
    intro q _
    by_cases hq : bad A S γ q.1 q.2
    · have e : ({b ∈ A | bad A S γ q.1 q.2 ∧ b ∈ near A S q.1 ∩ near A S q.2} : Finset ℤ) ⊆
          near A S q.1 ∩ near A S q.2 := fun b hb => (mem_filter.1 hb).2.2
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have e' : (#{b ∈ A | bad A S γ q.1 q.2 ∧ b ∈ near A S q.1 ∩ near A S q.2} : ℝ) ≤
          #(near A S q.1 ∩ near A S q.2) := by exact_mod_cast card_le_card e
      exact e'.trans (le_of_lt hq)
    · simp only [hq, false_and, if_false, sum_const_zero]
      positivity
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const, card_product, nsmul_eq_mul]
  push_cast
  ring

open Classical in
/-- A set `into A S b` which is large and has few bad pairs. -/
theorem exists_pivot {A S : Finset ℤ} (hA : A.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (h : δ * (#A : ℝ) ^ 2 ≤ ∑ a ∈ A, (#(near A S a) : ℝ)) :
    ∃ b ∈ A, δ ^ 2 / 2 * (#A : ℝ) ^ 2 ≤ (#(into A S b) : ℝ) ^ 2 ∧
      8 * (#{q ∈ into A S b ×ˢ into A S b | bad A S (δ ^ 2 / 16) q.1 q.2} : ℝ) ≤
        (#(into A S b) : ℝ) ^ 2 := by
  have h0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hbad := sum_bad_le A S (γ := δ ^ 2 / 16) (by positivity)
  have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun b => (#(into A S b) : ℝ))
  have hsum : ∑ b ∈ A, (#(into A S b) : ℝ) = ∑ a ∈ A, (#(near A S a) : ℝ) := by
    exact_mod_cast sum_card_into A S
  rw [hsum] at hcs
  have hsq : δ ^ 2 * (#A : ℝ) ^ 3 ≤ ∑ b ∈ A, (#(into A S b) : ℝ) ^ 2 := by
    have h1 : (δ * (#A : ℝ) ^ 2) ^ 2 ≤ #A * ∑ b ∈ A, (#(into A S b) : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) h 2).trans hcs
    have h2 : (#A : ℝ) * (δ ^ 2 * (#A : ℝ) ^ 3) ≤ #A * ∑ b ∈ A, (#(into A S b) : ℝ) ^ 2 := by
      calc (#A : ℝ) * (δ ^ 2 * (#A : ℝ) ^ 3) = (δ * (#A : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_left h2 h0
  by_contra hcon
  push Not at hcon
  have hpt : ∀ b ∈ A, (#(into A S b) : ℝ) ^ 2 -
      8 * (#{q ∈ into A S b ×ˢ into A S b | bad A S (δ ^ 2 / 16) q.1 q.2} : ℝ) <
        δ ^ 2 / 2 * (#A : ℝ) ^ 2 := by
    intro b hb
    by_cases hb1 : δ ^ 2 / 2 * (#A : ℝ) ^ 2 ≤ (#(into A S b) : ℝ) ^ 2
    · have := hcon b hb hb1
      have : 0 < δ ^ 2 / 2 * (#A : ℝ) ^ 2 := by positivity
      linarith
    · push Not at hb1
      have : (0 : ℝ) ≤ #{q ∈ into A S b ×ˢ into A S b | bad A S (δ ^ 2 / 16) q.1 q.2} :=
        Nat.cast_nonneg _
      linarith
  have hlt := sum_lt_sum_of_nonempty hA hpt
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hlt
  have e1 : δ ^ 2 / 16 * (#A : ℝ) * (#A : ℝ) ^ 2 * 8 = δ ^ 2 / 2 * (#A : ℝ) ^ 3 := by ring
  have e2 : (#A : ℝ) * (δ ^ 2 / 2 * (#A : ℝ) ^ 2) = δ ^ 2 / 2 * (#A : ℝ) ^ 3 := by ring
  nlinarith

/-- Many representations of a difference by four elements of `S`. -/
theorem card_quads_ge {A S V G : Finset ℤ} {γ : ℝ} (hγ : 0 ≤ γ) {a a' : ℤ} (_hG : G ⊆ V)
    (h1 : ∀ c ∈ G, ¬ bad A S γ a c) (h2 : ∀ c ∈ G, ¬ bad A S γ a' c) :
    (#G : ℝ) * (γ * #A) ^ 2 ≤
      #{q ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | q.1.1 - q.1.2 - q.2.1 + q.2.2 = a - a'} := by
  have hcard : (#G : ℝ) * (γ * #A) ^ 2 ≤
      ∑ c ∈ G, (#(near A S a ∩ near A S c) : ℝ) * #(near A S a' ∩ near A S c) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun c hc => ?_
    have e1 := h1 c hc
    have e2 := h2 c hc
    unfold bad at e1 e2
    push Not at e1 e2
    rw [sq]
    gcongr
  refine hcard.trans ?_
  have e : ∑ c ∈ G, (#(near A S a ∩ near A S c) : ℝ) * #(near A S a' ∩ near A S c) =
      (#(G.sigma fun c => (near A S a ∩ near A S c) ×ˢ (near A S a' ∩ near A S c)) : ℝ) := by
    rw [card_sigma]
    push_cast
    exact sum_congr rfl fun c _ => by rw [card_product]; push_cast; ring
  rw [e]
  have hle : #(G.sigma fun c => (near A S a ∩ near A S c) ×ˢ (near A S a' ∩ near A S c)) ≤
      #{q ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | q.1.1 - q.1.2 - q.2.1 + q.2.2 = a - a'} := by
    refine card_le_card_of_injOn
      (fun z => ((a - z.2.1, z.1 - z.2.1), (a' - z.2.2, z.1 - z.2.2))) ?_ ?_
    · rintro ⟨c, b1, b2⟩ hz
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_inter, near,
        mem_filter] at hz
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product]
      refine ⟨⟨⟨hz.2.1.1.2, hz.2.1.2.2⟩, hz.2.2.1.2, hz.2.2.2.2⟩, by ring⟩
    · rintro ⟨c, b1, b2⟩ _ ⟨c', b1', b2'⟩ _ hz
      simp only [Prod.mk.injEq] at hz
      obtain ⟨⟨e1, e2⟩, e3, -⟩ := hz
      have hb : b1 = b1' := by linarith
      have hb2 : b2 = b2' := by linarith
      have hc : c = c' := by linarith
      subst hb hb2 hc
      rfl
  exact_mod_cast hle

open Classical in
/-- The lemma of Balog, Szemerédi and Gowers. -/
theorem exists_part {δ C : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, ∀ A S : Finset ℤ,
    A.Nonempty → (#S : ℝ) ≤ C * #A → δ * (#A : ℝ) ^ 2 ≤ ∑ a ∈ A, (#(near A S a) : ℝ) →
      ∃ A' ⊆ A, δ / 4 * (#A : ℝ) ≤ #A' ∧ (#(A' - A') : ℝ) ≤ K * #A' := by
  refine ⟨16 * C ^ 4 / (δ ^ 2 * (δ ^ 2 / 16) ^ 2), fun A S hA hS h => ?_⟩
  have h0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  obtain ⟨b, -, hV, hB⟩ := exists_pivot hA hδ h
  set V := into A S b with hVdef
  set γ : ℝ := δ ^ 2 / 16 with hγ
  have hγ0 : 0 < γ := by positivity
  have hVA : V ⊆ A := filter_subset _ _
  have hVlow : δ / 2 * #A ≤ (#V : ℝ) := by
    have : (δ / 2 * (#A : ℝ)) ^ 2 ≤ (#V : ℝ) ^ 2 := by
      refine le_trans ?_ hV
      have : 0 ≤ δ ^ 2 * (#A : ℝ) ^ 2 := by positivity
      nlinarith
    exact le_of_sq_le_sq this (Nat.cast_nonneg _)
  have hVpos : (0 : ℝ) < #V := lt_of_lt_of_le (by positivity) hVlow
  set A' : Finset ℤ := {a ∈ V | (#{c ∈ V | bad A S γ a c} : ℝ) ≤ #V / 4} with hA'
  have hA'V : A' ⊆ V := filter_subset _ _
  have hsize : (#V : ℝ) / 2 ≤ #A' := by
    have hcount : (#{q ∈ V ×ˢ V | bad A S γ q.1 q.2} : ℝ) =
        ∑ a ∈ V, (#{c ∈ V | bad A S γ a c} : ℝ) := by
      rw [card_filter, sum_product]
      push_cast
      refine sum_congr rfl fun a _ => ?_
      rw [card_filter]
      push_cast
      rfl
    have hlow : (#(V \ A') : ℝ) * (#V / 4) ≤ ∑ a ∈ V, (#{c ∈ V | bad A S γ a c} : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun a ha => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
        fun _ _ _ => Nat.cast_nonneg _)
      have ha' := mem_sdiff.1 ha
      by_contra hcon
      push Not at hcon
      exact ha'.2 (mem_filter.2 ⟨ha'.1, hcon.le⟩)
    have hsd : (#(V \ A') : ℝ) = #V - #A' := by
      rw [card_sdiff_of_subset hA'V, Nat.cast_sub (card_le_card hA'V)]
    rw [hsd] at hlow
    nlinarith
  have hA'ne : (0 : ℝ) < #A' := by linarith
  refine ⟨A', hA'V.trans hVA, by linarith, ?_⟩
  -- the number of differences
  have hquad : ∀ d ∈ A' - A', (#V : ℝ) / 2 * (γ * #A) ^ 2 ≤
      #{q ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | q.1.1 - q.1.2 - q.2.1 + q.2.2 = d} := by
    intro d hd
    obtain ⟨a, ha, a', ha', rfl⟩ := mem_sub.1 hd
    set G : Finset ℤ := {c ∈ V | ¬ bad A S γ a c ∧ ¬ bad A S γ a' c} with hG
    have hGcard : (#V : ℝ) / 2 ≤ #G := by
      have hcov : V ⊆ G ∪ ({c ∈ V | bad A S γ a c} ∪ {c ∈ V | bad A S γ a' c}) := by
        intro c hc
        simp only [hG, mem_union, mem_filter]
        tauto
      have h1 : #V ≤ #G + (#{c ∈ V | bad A S γ a c} + #{c ∈ V | bad A S γ a' c}) :=
        (card_le_card hcov).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_union_le _ _) _))
      have h1' : (#V : ℝ) ≤ #G + (#{c ∈ V | bad A S γ a c} + #{c ∈ V | bad A S γ a' c}) := by
        exact_mod_cast h1
      have h2 := (mem_filter.1 ha).2
      have h3 := (mem_filter.1 ha').2
      linarith
    have := card_quads_ge (A := A) (S := S) (V := V) (G := G) hγ0.le (a := a) (a' := a')
      (filter_subset _ _) (fun c hc => (mem_filter.1 hc).2.1) (fun c hc => (mem_filter.1 hc).2.2)
    refine le_trans ?_ this
    gcongr
  have htotal : ∑ d ∈ A' - A',
      #{q ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) | q.1.1 - q.1.2 - q.2.1 + q.2.2 = d} ≤
        #((S ×ˢ S) ×ˢ (S ×ˢ S)) := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun d _ => filter_subset _ _)
    · intro d _ d' _ hdd
      rw [Function.onFun, disjoint_left]
      intro q hq hq'
      exact hdd ((mem_filter.1 hq).2.symm.trans (mem_filter.1 hq').2)
  have hS4 : (#((S ×ˢ S) ×ˢ (S ×ˢ S)) : ℝ) ≤ C ^ 4 * (#A : ℝ) ^ 4 := by
    rw [card_product, card_product]
    push_cast
    calc (#S : ℝ) * #S * (#S * #S) = (#S : ℝ) ^ 4 := by ring
      _ ≤ (C * #A) ^ 4 := by gcongr
      _ = _ := by ring
  have hmain : (#(A' - A') : ℝ) * ((#V : ℝ) / 2 * (γ * #A) ^ 2) ≤ C ^ 4 * (#A : ℝ) ^ 4 := by
    have h1 := sum_le_sum hquad
    rw [sum_const, nsmul_eq_mul] at h1
    refine h1.trans (le_trans ?_ hS4)
    exact_mod_cast htotal
  have hlow : δ / 4 * (#A : ℝ) * (γ * #A) ^ 2 * #(A' - A') ≤ C ^ 4 * (#A : ℝ) ^ 4 := by
    refine le_trans ?_ hmain
    have : δ / 4 * (#A : ℝ) ≤ #V / 2 := by linarith
    calc δ / 4 * (#A : ℝ) * (γ * #A) ^ 2 * #(A' - A')
        ≤ #V / 2 * (γ * #A) ^ 2 * #(A' - A') := by gcongr
      _ = _ := by ring
  have hfin : (#(A' - A') : ℝ) ≤ 4 * C ^ 4 / (δ * γ ^ 2) * #A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h3 : (0 : ℝ) < (#A : ℝ) ^ 3 := by positivity
    refine le_of_mul_le_mul_right ?_ h3
    calc (#(A' - A') : ℝ) * (δ * γ ^ 2) * (#A : ℝ) ^ 3
        = 4 * (δ / 4 * (#A : ℝ) * (γ * #A) ^ 2 * #(A' - A')) := by ring
      _ ≤ 4 * (C ^ 4 * (#A : ℝ) ^ 4) := by gcongr
      _ = 4 * C ^ 4 * #A * (#A : ℝ) ^ 3 := by ring
  refine hfin.trans ?_
  have hAA' : (#A : ℝ) ≤ 4 / δ * #A' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith
  calc 4 * C ^ 4 / (δ * γ ^ 2) * (#A : ℝ) ≤ 4 * C ^ 4 / (δ * γ ^ 2) * (4 / δ * #A') := by gcongr
    _ = 16 * C ^ 4 / (δ ^ 2 * γ ^ 2) * #A' := by
      field_simp
      ring

end ChowlaDoubling
