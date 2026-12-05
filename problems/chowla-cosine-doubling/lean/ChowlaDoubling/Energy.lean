import ChowlaDoubling.Main
import ChowlaDoubling.BSG

/-!
# Sets of large additive energy
-/

set_option autoImplicit false

open Finset
open scoped Pointwise

namespace ChowlaDoubling

/-- Sets with many differences in a small set. -/
theorem main_near {δ C : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset ℕ) (S : Finset ℤ),
    A.Nonempty → 0 ∉ A → (#S : ℝ) ≤ C * #A →
      δ * (#A : ℝ) ^ 2 ≤ ∑ a ∈ freq A, (#(near (freq A) S a) : ℝ) →
        ∃ x : ℝ, cosSum A x ≤ -(c * (#A : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨K, hK⟩ := exists_part (C := C) hδ
  obtain ⟨c, hc, hmain⟩ := main (δ / 4) (K ^ 2) (by positivity)
  refine ⟨c, hc, fun A S hA h0 hS h => ?_⟩
  have hfne : (freq A).Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨a, mem_freq.2 ⟨a, ha, rfl⟩⟩
  obtain ⟨A', hA'A, hsize, hdiff⟩ := hK (freq A) S hfne (by rwa [card_freq])
    (by rwa [card_freq])
  rw [card_freq] at hsize
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hA'0 : (0 : ℝ) < #A' := lt_of_lt_of_le (by positivity) hsize
  have hA'ne : A'.Nonempty := card_pos.1 (by exact_mod_cast hA'0)
  set A₁ : Finset ℕ := {n ∈ A | (n : ℤ) ∈ A'} with hA₁
  have hf : freq A₁ = A' := by
    ext z
    rw [mem_freq]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact (mem_filter.1 hn).2
    · intro hz
      obtain ⟨n, hn, rfl⟩ := mem_freq.1 (hA'A hz)
      exact ⟨n, mem_filter.2 ⟨hn, hz⟩, rfl⟩
  have hc1 : #A₁ = #A' := by rw [← card_freq A₁, hf]
  have hsum : freq (A₁ + A₁) ⊆ 2 • A' := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := mem_freq.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hn
    rw [two_nsmul, ← hf]
    push_cast
    exact add_mem_add (mem_freq.2 ⟨x, hx, rfl⟩) (mem_freq.2 ⟨y, hy, rfl⟩)
  have hdoub : (#(A₁ + A₁) : ℝ) ≤ K ^ 2 * #A₁ := by
    have h1 : #(A₁ + A₁) ≤ #(2 • A') := by
      rw [← card_freq]
      exact card_le_card hsum
    have h2 := pluennecke_ruzsa_inequality_nsmul_sub hA'ne A' 2
    have h2' : ((#(2 • A') : ℚ≥0) : ℝ) ≤
        (((#(A' - A') : ℚ≥0) / #A' : ℚ≥0) ^ 2 * #A' : ℚ≥0) := by exact_mod_cast h2
    push_cast at h2'
    have h3 : (#(A' - A') : ℝ) / #A' ≤ K := by
      rw [div_le_iff₀ hA'0]
      exact hdiff
    have h1' : (#(A₁ + A₁) : ℝ) ≤ #(2 • A') := by exact_mod_cast h1
    rw [hc1]
    refine h1'.trans (h2'.trans ?_)
    gcongr
  exact hmain A A₁ hA h0 (filter_subset _ _) (by rw [hc1]; exact hsize) hdoub

/-- The main theorem for sets with many sums in the set. -/
theorem main_triples : StatementTriples := by
  intro δ hδ
  obtain ⟨c, hc, h⟩ := main_near (C := 1) hδ
  refine ⟨c, hc, fun A hA h0 hT => h A (freq A) hA h0 (by rw [card_freq, one_mul]) ?_⟩
  refine hT.trans ?_
  have hle : #((A ×ˢ A).filter fun q => q.1 + q.2 ∈ A) ≤
      #((freq A).sigma fun a => near (freq A) (freq A) a) := by
    refine card_le_card_of_injOn (fun q => ⟨((q.1 + q.2 : ℕ) : ℤ), (q.2 : ℤ)⟩) ?_ ?_
    · intro q hq
      have hq' := mem_filter.1 (mem_coe.1 hq)
      have hq2 := mem_product.1 hq'.1
      refine mem_coe.2 (mem_sigma.2 ⟨mem_freq.2 ⟨_, hq'.2, rfl⟩, ?_⟩)
      refine mem_filter.2 ⟨mem_freq.2 ⟨_, hq2.2, rfl⟩, mem_freq.2 ⟨_, hq2.1, ?_⟩⟩
      push_cast
      ring
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hq
      simp only [Sigma.mk.injEq, heq_eq_eq, Nat.cast_inj] at hq
      obtain ⟨e1, e2⟩ := hq
      rw [Prod.mk.injEq]
      omega
  rw [card_sigma] at hle
  exact_mod_cast hle

/-- The number of representations of the difference of `p` as a difference, in the form used by
the additive energy. -/
def reps (A : Finset ℕ) (p : ℕ × ℕ) : Finset (ℕ × ℕ) := {q ∈ A ×ˢ A | p.1 + q.1 = p.2 + q.2}

theorem addEnergy_eq_sum (A : Finset ℕ) : A.addEnergy A = ∑ p ∈ A ×ˢ A, #(reps A p) := by
  unfold Finset.addEnergy reps
  rw [card_filter, sum_product]
  exact sum_congr rfl fun p _ => by rw [card_filter]

theorem card_reps_le (A : Finset ℕ) (p : ℕ × ℕ) : #(reps A p) ≤ #A := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro q hq
    exact (mem_product.1 (mem_filter.1 (mem_coe.1 hq)).1).1
  · intro q hq q' hq' h
    have e := (mem_filter.1 (mem_coe.1 hq)).2
    have e' := (mem_filter.1 (mem_coe.1 hq')).2
    ext
    · exact h
    · omega

/-- The pairs whose difference has many representations. -/
noncomputable def popular (A : Finset ℕ) (δ : ℝ) : Finset (ℕ × ℕ) := by
  classical exact {p ∈ A ×ˢ A | δ / 2 * (#A : ℝ) ≤ #(reps A p)}

/-- The main theorem for sets of large additive energy. -/
theorem main_energy : StatementEnergy := by
  classical
  intro δ hδ
  obtain ⟨c, hc, h⟩ := main_near (δ := δ / 2) (C := 2 / δ) (by positivity)
  refine ⟨c, hc, fun A hA h0 hE => ?_⟩
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  set Pop := popular A δ with hPop
  have hmem : ∀ p, p ∈ Pop ↔ p ∈ A ×ˢ A ∧ δ / 2 * (#A : ℝ) ≤ #(reps A p) := fun p => mem_filter
  set S : Finset ℤ := Pop.image fun p => (p.1 : ℤ) - p.2 with hS
  -- the number of popular pairs
  have hpairs : δ / 2 * (#A : ℝ) ^ 2 ≤ #Pop := by
    have h1 : (A.addEnergy A : ℝ) ≤ ∑ p ∈ A ×ˢ A, (δ / 2 * (#A : ℝ) +
        if p ∈ Pop then (#A : ℝ) else 0) := by
      rw [addEnergy_eq_sum]
      push_cast
      refine sum_le_sum fun p hp => ?_
      by_cases hpp : p ∈ Pop
      · rw [if_pos hpp]
        have : (#(reps A p) : ℝ) ≤ #A := by exact_mod_cast card_reps_le A p
        have : 0 ≤ δ / 2 * (#A : ℝ) := by positivity
        linarith
      · rw [if_neg hpp, add_zero]
        rw [hmem] at hpp
        push Not at hpp
        exact (hpp hp).le
    rw [sum_add_distrib, sum_const, card_product, nsmul_eq_mul, ← sum_filter, sum_const,
      nsmul_eq_mul] at h1
    have h2 : (#{p ∈ A ×ˢ A | p ∈ Pop} : ℝ) ≤ #Pop := by
      exact_mod_cast card_le_card fun p hp => (mem_filter.1 hp).2
    push_cast at h1
    have h3 : (#{p ∈ A ×ˢ A | p ∈ Pop} : ℝ) * #A ≤ #Pop * #A := by gcongr
    have h4 : δ / 2 * (#A : ℝ) ^ 2 * #A ≤ #Pop * #A := by nlinarith
    exact le_of_mul_le_mul_right h4 hA0
  -- the number of popular differences
  have hScard : (#S : ℝ) ≤ 2 / δ * #A := by
    have h1 : ∀ d ∈ S, δ / 2 * (#A : ℝ) ≤ #{q ∈ A ×ˢ A | (q.2 : ℤ) - q.1 = d} := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
      refine ((hmem p).1 hp).2.trans ?_
      have : reps A p ⊆ {q ∈ A ×ˢ A | (q.2 : ℤ) - q.1 = (p.1 : ℤ) - p.2} := by
        intro q hq
        have hq' := mem_filter.1 hq
        refine mem_filter.2 ⟨hq'.1, ?_⟩
        have := hq'.2
        omega
      exact_mod_cast card_le_card this
    have h2 : ∑ d ∈ S, #{q ∈ A ×ˢ A | (q.2 : ℤ) - q.1 = d} ≤ #(A ×ˢ A) := by
      rw [← card_biUnion]
      · exact card_le_card (biUnion_subset.2 fun d _ => filter_subset _ _)
      · intro d _ d' _ hdd
        rw [Function.onFun, disjoint_left]
        intro q hq hq'
        exact hdd ((mem_filter.1 hq).2.symm.trans (mem_filter.1 hq').2)
    have h3 := sum_le_sum h1
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 : (#S : ℝ) * (δ / 2 * #A) ≤ (#A : ℝ) * #A := by
      refine h3.trans ?_
      rw [card_product] at h2
      exact_mod_cast h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    have h5 : (#S : ℝ) * δ * #A ≤ 2 * #A * #A := by nlinarith
    exact le_of_mul_le_mul_right h5 hA0
  refine h A S hA h0 hScard (hpairs.trans ?_)
  have hle : #Pop ≤ #((freq A).sigma fun a => near (freq A) S a) := by
    refine card_le_card_of_injOn (fun p => ⟨(p.1 : ℤ), (p.2 : ℤ)⟩) ?_ ?_
    · intro p hp
      have hp1 := mem_product.1 ((hmem p).1 (mem_coe.1 hp)).1
      refine mem_coe.2 (mem_sigma.2 ⟨mem_freq.2 ⟨_, hp1.1, rfl⟩, ?_⟩)
      exact mem_filter.2 ⟨mem_freq.2 ⟨_, hp1.2, rfl⟩, mem_image.2 ⟨p, mem_coe.1 hp, rfl⟩⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hq
      simp only [Sigma.mk.injEq, heq_eq_eq, Nat.cast_inj] at hq
      rw [Prod.mk.injEq]
      exact hq
  rw [card_sigma] at hle
  exact_mod_cast hle

end ChowlaDoubling
