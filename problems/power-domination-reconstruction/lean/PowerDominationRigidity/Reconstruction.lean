import PowerDominationRigidity.Structure
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.EquivFin

namespace PowerDominationRigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B : Finset V}

theorem Family.complete_of_observed_pair (h : Family G A B) (hs : Sides A B)
    (ho : ObservedPair G A B) :
    (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∧ (∀ a ∈ A, ∀ a' ∈ A, ¬G.Adj a a') ∧
      (∀ b ∈ B, ∀ b' ∈ B, ¬G.Adj b b') := by
  obtain ⟨hc, hA⟩ := h.left_of_all_pairs hs (fun _ _ _ _ hn => h.all_pairs_observed hs ho hn)
  have hsym : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ∀ a ∈ A, ∃ x ∈ B \ {u, v}, G.Adj x a := by
    intro u hu v hv hn a ha
    obtain ⟨x, hx⟩ := hs.symm.card_pair_complement hu hv hn
    exact ⟨x, hx, (hc a ha x (mem_sdiff.1 hx).1).symm⟩
  exact ⟨hc, hA, (h.symm.left_of_all_pairs hs.symm hsym).2⟩

theorem degree_split (hs : Sides A B) (v : V) :
    (neighborsIn G univ v).card = (neighborsIn G A v).card + (neighborsIn G B v).card := by
  have he : neighborsIn G univ v = neighborsIn G A v ∪ neighborsIn G B v := by
    ext x
    simp only [mem_neighborsIn, mem_union, mem_univ, true_and]
    have := hs.mem_or_mem x
    tauto
  rw [he, card_union_of_disjoint]
  exact Finset.disjoint_left.2 fun x hx hy =>
    hs.not_right (mem_neighborsIn.1 hx).1 (mem_neighborsIn.1 hy).1

omit [Fintype V] in
theorem witnesses_of_no_observed_pair (ho : ¬ObservedPair G A B)
    (hdeg : ∀ b ∈ B, 2 ≤ (neighborsIn G A b).card) {P : Finset V}
    (hP : P ∈ A.powersetCard 2) : ∃ b ∈ B, neighborsIn G A b = P := by
  classical
  obtain ⟨hPA, hPc⟩ := mem_powersetCard.1 hP
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hPc
  have hu := hPA (mem_insert_self u {v})
  have hv := hPA (show v ∈ ({u, v} : Finset V) from by simp)
  have hw : ¬∀ b ∈ B, ∃ x ∈ A \ {u, v}, G.Adj x b := fun hh => ho ⟨u, hu, v, hv, huv, hh⟩
  push Not at hw
  obtain ⟨b, hb, hbad⟩ := hw
  refine ⟨b, hb, eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨hxA, hbx⟩ := mem_neighborsIn.1 hx
    by_contra hn
    exact hbad x (mem_sdiff.2 ⟨hxA, hn⟩) hbx.symm
  · simpa [huv] using hdeg b hb

theorem le_pair_count (n : ℕ) (hn : 3 ≤ n) : n ≤ n.choose 2 := by
  have hn' : 2 ≤ n - 1 := by omega
  have hm := Nat.mul_le_mul_left n hn'
  rw [Nat.choose_two_right]
  omega

theorem lt_pair_count (n : ℕ) (hn : 3 < n) : n < n.choose 2 := by
  have hn' : 3 ≤ n - 1 := by omega
  have hm := Nat.mul_le_mul_left n hn'
  rw [Nat.choose_two_right]
  omega

omit [Fintype V] in
theorem pair_image_subset (ho : ¬ObservedPair G A B)
    (hdeg : ∀ b ∈ B, 2 ≤ (neighborsIn G A b).card) :
    A.powersetCard 2 ⊆ B.image (neighborsIn G A) := by
  intro P hP
  obtain ⟨b, hb, he⟩ := witnesses_of_no_observed_pair ho hdeg hP
  exact mem_image.2 ⟨b, hb, he⟩

omit [Fintype V] in
theorem card_choose_le (ho : ¬ObservedPair G A B)
    (hdeg : ∀ b ∈ B, 2 ≤ (neighborsIn G A b).card) : A.card.choose 2 ≤ B.card := by
  calc
    A.card.choose 2 = (A.powersetCard 2).card := (card_powersetCard 2 A).symm
    _ ≤ (B.image (neighborsIn G A)).card := card_le_card (pair_image_subset ho hdeg)
    _ ≤ B.card := card_image_le

omit [Fintype V] in
theorem degree_two_all (ho : ¬ObservedPair G A B) (ha : A.card = 3) (hb : B.card = 3)
    (hdeg : ∀ b ∈ B, 2 ≤ (neighborsIn G A b).card) :
    ∀ b ∈ B, (neighborsIn G A b).card = 2 := by
  have he : A.powersetCard 2 = B.image (neighborsIn G A) := by
    apply eq_of_subset_of_card_le (pair_image_subset ho hdeg)
    calc
      (B.image (neighborsIn G A)).card ≤ B.card := card_image_le
      _ = (A.powersetCard 2).card := by rw [card_powersetCard, ha, hb]; decide
  intro b hbb
  have hm : neighborsIn G A b ∈ B.image (neighborsIn G A) := mem_image_of_mem _ hbb
  rw [← he] at hm
  exact (mem_powersetCard.1 hm).2

omit [Fintype V] [DecidableEq V] in
theorem not_one_regular_on_three (hA : A.card = 3)
    (hdegree : ∀ x ∈ A, (neighborsIn G A x).card = 1) : False := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hA
  have hx : x ∈ ({x, y, z} : Finset V) := by simp
  have hxpos : 0 < (neighborsIn G {x, y, z} x).card := by rw [hdegree x hx]; decide
  obtain ⟨w, hw⟩ := card_pos.1 hxpos
  obtain ⟨hwS, hxw⟩ := mem_neighborsIn.1 hw
  have hwx : w ≠ x := hxw.ne.symm
  have hRest : ∃ t : V, t ∈ ({x, y, z} : Finset V) ∧ t ≠ x ∧ t ≠ w ∧
      ∀ a ∈ ({x, y, z} : Finset V), a = x ∨ a = w ∨ a = t := by
    simp only [mem_insert, mem_singleton] at hwS
    rcases hwS with he | rfl | rfl
    · exact (hwx he).elim
    · exact ⟨z, by simp, hxz.symm, hyz.symm, by simp⟩
    · exact ⟨y, by simp, hxy.symm, hyz, by simp [or_comm]⟩
  obtain ⟨t, ht, htx, htw, hall⟩ := hRest
  have htpos : 0 < (neighborsIn G {x, y, z} t).card := by rw [hdegree t ht]; decide
  obtain ⟨a, ha⟩ := card_pos.1 htpos
  obtain ⟨haS, hta⟩ := mem_neighborsIn.1 ha
  rcases hall a haS with he | he | he
  · subst a
    have hc : (neighborsIn G {x, y, z} x).card ≤ 1 := by rw [hdegree x hx]
    exact htw (card_le_one.1 hc t (mem_neighborsIn.2 ⟨ht, hta.symm⟩) w hw)
  · subst a
    have hc : (neighborsIn G {x, y, z} w).card ≤ 1 := by rw [hdegree w hwS]
    exact htx (card_le_one.1 hc t (mem_neighborsIn.2 ⟨ht, hta.symm⟩) x
      (mem_neighborsIn.2 ⟨hx, hxw.symm⟩))
  · exact G.irrefl (he ▸ hta)

theorem Family.observed_pair_of_cross_degree_two (h : Family G A B) (hs : Sides A B)
    (hi : NoIsolates G) (ha : ∀ a ∈ A, 2 ≤ (neighborsIn G B a).card)
    (hb : ∀ b ∈ B, 2 ≤ (neighborsIn G A b).card) :
    ObservedPair G A B ∨ ObservedPair G B A := by
  by_contra! hn
  have hab := card_choose_le hn.1 hb
  have hba := card_choose_le hn.2 ha
  have hle := le_pair_count A.card hs.left_large
  have hle' := le_pair_count B.card hs.right_large
  have hAc : A.card = 3 := by
    by_contra! he
    have hAl : 3 < A.card := by have := hs.left_large; omega
    have := lt_pair_count A.card hAl
    omega
  have hBc : B.card = 3 := by
    by_contra! he
    have hBl : 3 < B.card := by have := hs.right_large; omega
    have := lt_pair_count B.card hBl
    omega
  have hV : Fintype.card V = 6 := by
    rw [← card_univ, ← hs.cover, card_union_of_disjoint hs.disjoint, hAc, hBc]
  apply not_one_regular_on_three (G := G) hAc
  intro v hv
  have lo := h.degree_lower hs hi v
  have up := h.degree_upper_at_six hs hi hV v
  have hc := degree_two_all hn.2 hBc hAc ha v hv
  rw [degree_split hs v, hc] at lo up
  omega

end PowerDominationRigidity
