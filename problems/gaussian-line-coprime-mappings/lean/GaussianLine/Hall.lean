import Mathlib

/-!
# Hall's condition from the distribution of degrees

If on both sides of a bipartite graph with `N + N` vertices, for every `t` with `2 t < N`, at most
`t` vertices have degree at most `t`, then there is a perfect matching.
-/

set_option autoImplicit false

namespace GaussianLine

open Finset Classical in
/-- Degree form of Hall's theorem. -/
theorem hall_of_degrees (A B : Finset ℤ) (E : ℤ → ℤ → Prop) (hAB : #A = #B)
    (hA : ∀ t : ℕ, 2 * t < #A → #{a ∈ A | #{b ∈ B | E a b} ≤ t} ≤ t)
    (hB : ∀ t : ℕ, 2 * t < #A → #{b ∈ B | #{a ∈ A | E a b} ≤ t} ≤ t) :
    ∃ g : ℤ → ℤ, Set.BijOn g A B ∧ ∀ a ∈ A, E a (g a) := by
  have key : ∀ s : Finset A, #s ≤ #(s.biUnion fun a => {b ∈ B | E a b}) := by
    intro s
    by_contra hlt
    push Not at hlt
    set s' : Finset ℤ := s.map (Function.Embedding.subtype _) with hs'
    have hs'A : s' ⊆ A := by
      intro x hx
      simp only [hs', mem_map, Function.Embedding.subtype_apply] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2
    have hcard : #s' = #s := card_map _
    set T := s.biUnion fun a => {b ∈ B | E a b} with hT
    have hmemT : ∀ a ∈ s', ∀ b ∈ B, E a b → b ∈ T := by
      intro a ha b hb hab
      simp only [hs', mem_map, Function.Embedding.subtype_apply] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      exact mem_biUnion.2 ⟨y, hy, mem_filter.2 ⟨hb, hab⟩⟩
    have hTB : T ⊆ B := by
      intro b hb
      obtain ⟨y, -, hy⟩ := mem_biUnion.1 hb
      exact (mem_filter.1 hy).1
    have hsA : #s' ≤ #A := card_le_card hs'A
    by_cases h2 : 2 * #T < #A
    · have h := hA _ h2
      have hsub : s' ⊆ {a ∈ A | #{b ∈ B | E a b} ≤ #T} := by
        intro a ha
        refine mem_filter.2 ⟨hs'A ha, card_le_card ?_⟩
        intro b hb
        exact hmemT a ha b (mem_filter.1 hb).1 (mem_filter.1 hb).2
      have := card_le_card hsub
      omega
    · have h := hB (#A - #T - 1) (by omega)
      have hsub : B \ T ⊆ {b ∈ B | #{a ∈ A | E a b} ≤ #A - #T - 1} := by
        intro b hb
        obtain ⟨hbB, hbT⟩ := mem_sdiff.1 hb
        refine mem_filter.2 ⟨hbB, ?_⟩
        have : ({a ∈ A | E a b} : Finset ℤ) ⊆ A \ s' := by
          intro a ha
          obtain ⟨haA, hab⟩ := mem_filter.1 ha
          exact mem_sdiff.2 ⟨haA, fun hs => hbT (hmemT a hs b hbB hab)⟩
        have h1 := card_le_card this
        rw [card_sdiff_of_subset hs'A] at h1
        omega
      have h1 := card_le_card hsub
      rw [card_sdiff_of_subset hTB] at h1
      omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 key
  refine ⟨fun a => if h : a ∈ A then f ⟨a, h⟩ else 0, ?_, ?_⟩
  · have hmaps : Set.MapsTo (fun a => if h : a ∈ A then f ⟨a, h⟩ else 0) (A : Set ℤ) B := by
      intro a ha
      have ha' : a ∈ A := ha
      simp only [ha', dif_pos]
      exact (mem_filter.1 (hft ⟨a, ha'⟩)).1
    have hinj : Set.InjOn (fun a => if h : a ∈ A then f ⟨a, h⟩ else 0) (A : Set ℤ) := by
      intro a ha b hb hab
      have ha' : a ∈ A := ha
      have hb' : b ∈ A := hb
      simp only [ha', hb', dif_pos] at hab
      exact congrArg Subtype.val (hf hab)
    exact ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le _ hmaps hinj hAB.ge⟩
  · intro a ha
    simp only [ha, dif_pos]
    exact (mem_filter.1 (hft ⟨a, ha⟩)).2

end GaussianLine
