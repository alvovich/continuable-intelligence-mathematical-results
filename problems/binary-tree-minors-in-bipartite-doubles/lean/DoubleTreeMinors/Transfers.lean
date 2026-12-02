import DoubleTreeMinors.PrefixDeficit
import DoubleTreeMinors.RestrictedTar

/-! # The explicit TAR transfer of a minimum deficient subset -/

open Finset SimpleGraph

namespace DoubleTreeMinors

variable {V : Type*} {G : SimpleGraph V}

theorem withinNeighbors_subset {U P : Finset V} : withinNeighbors G U P ⊆ U :=
  fun v hv => (mem_withinNeighbors G U P v).mp hv |>.1

theorem withinNeighbors_empty (G : SimpleGraph V) (A : Finset V) :
    withinNeighbors G A ∅ = ∅ := by ext v; simp

variable [DecidableEq V]

/-- After moving into P, keep every initial vertex not adjacent to an inserted token. -/
noncomputable def transferState (G : SimpleGraph V) (A P : Finset V) : Finset V :=
  (A \ withinNeighbors G A P) ∪ P

private theorem transfer_indep {A P : Finset V} (hA : G.IsIndepSet (A : Set V))
    (hP : G.IsIndepSet (P : Set V)) :
    G.IsIndepSet (transferState G A P : Set V) := by
  apply RestrictedTarReach.indep_union (RestrictedTarReach.indep_subset hA sdiff_subset) hP
  intro u hu v hv e
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hu
  exact hn ((mem_withinNeighbors G A P u).mpr ⟨ha, v, hv, e.symm⟩)

private theorem state_inside {A P S : Finset V} (hP : P ⊆ S) :
    transferState G A P ⊆ A ∪ S :=
  union_subset_union sdiff_subset hP

/-- Ordered transfers realize an actual single-coordinate TAR route with the exact buffer. -/
theorem transfer_minimum_deficient [Fintype V] {k : ℕ} {I : Type*} [LinearOrder I]
    (D : WidthIntervals G k I) (positive : 0 < k) {A S : Finset V}
    (indepA : G.IsIndepSet (A : Set V)) (indepS : G.IsIndepSet (S : Set V))
    (disjoint : Disjoint A S)
    (deficient : (withinNeighbors G A S).card ≤ S.card)
    (minimal : ∀ U ⊆ S, U.Nonempty → U ≠ S → U.card < (withinNeighbors G A U).card) :
    RestrictedTarReach G (A.card - k) (A ∪ S) A (transferState G A S) := by
  classical
  let prefixClosed (P : Finset V) : Prop :=
    ∀ u ∈ P, ∀ v ∈ S, D.last v ≤ D.last u → v ∈ P
  have bySize (n : ℕ) : ∀ P ⊆ S, P.card = n → prefixClosed P →
      RestrictedTarReach G (A.card - k) (A ∪ S) A (transferState G A P) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P sub cnt closed
      by_cases empty : P = ∅
      · rw [empty, transferState, withinNeighbors_empty, sdiff_empty, union_empty]
        exact .refl ⟨indepA, Nat.sub_le _ _, subset_union_left⟩
      have nonempty := nonempty_iff_ne_empty.mpr empty
      obtain ⟨m, hm, maxend⟩ := exists_max_image P D.last nonempty
      let prev := P.erase m
      have prev_sub : prev ⊆ S := (erase_subset _ _).trans sub
      have prev_closed : prefixClosed prev := by
        intro u hu v hv hvu
        have hu' := mem_erase.mp hu
        have notm : v ≠ m := by
          intro eq
          subst v
          exact hu'.1 (D.unique_last (le_antisymm (maxend u hu'.2) hvu))
        exact mem_erase.mpr ⟨notm, closed u hu'.2 v hv hvu⟩
      have count : prev.card < n := by
        rw [← cnt]
        exact card_erase_lt_of_mem hm
      have initial := ih prev.card count prev prev_sub rfl prev_closed
      have exactP : P = D.closedBy S (D.last m) := by
        ext u
        constructor
        · exact fun hu => (WidthIntervals.mem_closedBy _ _ _ _).mpr ⟨sub hu, maxend u hu⟩
        · intro hu
          obtain ⟨hs, hu⟩ := (WidthIntervals.mem_closedBy _ _ _ _).mp hu
          exact closed m hm u hs hu
      have prefix_bound := D.closed_prefix_bound positive disjoint deficient minimal (sub hm)
      rw [← exactP] at prefix_bound
      let before := (A \ withinNeighbors G A P) ∪ prev
      have smaller : before ⊆ transferState G A prev := by
        apply union_subset_union
        · intro v hv
          obtain ⟨ha, hnp⟩ := mem_sdiff.mp hv
          exact mem_sdiff.mpr ⟨ha, fun h => hnp
            (withinNeighbors_mono G A (erase_subset m P) h)⟩
        · exact Subset.rfl
      have larger : before ⊆ transferState G A P :=
        union_subset_union Subset.rfl (erase_subset m P)
      have card_before : A.card - k ≤ before.card := by
        change A.card - k ≤ ((A \ withinNeighbors G A P) ∪ prev).card
        rw [card_union_of_disjoint (disjoint.mono sdiff_subset prev_sub),
          card_sdiff_of_subset withinNeighbors_subset]
        have cn := card_le_card (withinNeighbors_subset (G := G) (U := A) (P := P))
        have cp : prev.card = P.card - 1 := card_erase_of_mem hm
        have pos := card_pos.mpr nonempty
        omega
      exact initial.trans ((RestrictedTarReach.descending smaller
        (transfer_indep indepA (RestrictedTarReach.indep_subset indepS prev_sub))
        (state_inside prev_sub) card_before).trans
        (RestrictedTarReach.ascending larger
          (transfer_indep indepA (RestrictedTarReach.indep_subset indepS sub))
          (state_inside sub) card_before))
  exact bySize S.card S Subset.rfl rfl (fun _ _ _ hv _ => hv)

/-- A selected independent block together with the equal number of original vertices it replaces. -/
structure TransferBlock (G : SimpleGraph V) (k : ℕ) (A B : Finset V) where
  take : Finset V
  release : Finset V
  nonempty : take.Nonempty
  take_sub : take ⊆ B \ A
  release_sub : release ⊆ A \ B
  equal : take.card = release.card
  all_neighbors : withinNeighbors G A take ⊆ release
  route : RestrictedTarReach G (A.card - k) (A ∪ B) A ((A \ release) ∪ take)

private theorem neighbors_disjoint_part {A B S : Finset V} (indepB : G.IsIndepSet (B : Set V))
    (hS : S ⊆ B) : withinNeighbors G A S ⊆ A \ B := by
  intro v hv
  obtain ⟨ha, u, hu, edge⟩ := (mem_withinNeighbors _ _ _ _).mp hv
  exact mem_sdiff.mpr ⟨ha, fun hb => RestrictedTarReach.noEdge indepB (hS hu) hb edge⟩

private theorem singleton_transfer {k : ℕ} (positive : 0 < k) {A B : Finset V} {u v : V}
    (hA : G.IsIndepSet (A : Set V)) (take_in : v ∈ B \ A) (release_in : u ∈ A \ B)
    (edges : withinNeighbors G A {v} ⊆ {u}) :
    RestrictedTarReach G (A.card - k) (A ∪ B) A ((A \ {u}) ∪ {v}) := by
  classical
  let down := A \ {u}
  have sub : down ⊆ A := sdiff_subset
  have lower : A.card - k ≤ down.card := by
    change A.card - k ≤ (A \ {u}).card
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_sdiff.mp release_in).1),
      card_singleton]
    omega
  have indep : G.IsIndepSet ((down ∪ {v} : Finset V) : Set V) := by
    apply RestrictedTarReach.indep_union (RestrictedTarReach.indep_subset hA sub)
    · rw [SimpleGraph.isIndepSet_iff]
      intro a ha b hb ne
      simp only [coe_singleton, Set.mem_singleton_iff] at ha hb
      exact (ne (ha.trans hb.symm)).elim
    · intro a ha b hb e
      have eq := mem_singleton.mp hb
      subst b
      have hn := (mem_withinNeighbors G A {v} a).mpr ⟨sub ha, v, mem_singleton_self _, e.symm⟩
      exact (mem_sdiff.mp ha).2 (edges hn)
  exact (RestrictedTarReach.descending sub hA subset_union_left lower).trans
    (RestrictedTarReach.ascending subset_union_left indep
      (union_subset_union sub (singleton_subset_iff.mpr (mem_sdiff.mp take_in).1)) lower)

/-- An actual balanced exchange block exists whenever the two equal-size sets still differ. -/
theorem exists_transfer_block [Fintype V] {k : ℕ} {I : Type*} [LinearOrder I]
    (D : WidthIntervals G k I) (positive : 0 < k) {A B : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (equal : A.card = B.card) (diff : (B \ A).Nonempty) :
    Nonempty (TransferBlock G k A B) := by
  classical
  have sameDiff : (A \ B).card = (B \ A).card := by
    have h₁ := card_sdiff_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h₂
    omega
  let suitable (n : ℕ) := ∃ S ⊆ B \ A, S.Nonempty ∧
    (withinNeighbors G A S).card ≤ S.card ∧ S.card = n
  have existsSuitable : ∃ n, suitable n := by
    refine ⟨(B \ A).card, B \ A, Subset.rfl, diff, ?_, rfl⟩
    rw [← sameDiff]
    exact card_le_card (neighbors_disjoint_part hB sdiff_subset)
  obtain ⟨S, inDiff, someS, smallN, chosenSize⟩ := Nat.find_spec existsSuitable
  have min_def (U : Finset V) (sub : U ⊆ S) (positive : U.Nonempty) (proper : U ≠ S) :
      U.card < (withinNeighbors G A U).card := by
    by_contra! bad
    have hn := Nat.find_min' existsSuitable ⟨U, sub.trans inDiff, positive, bad, rfl⟩
    exact proper (eq_of_subset_of_card_le sub (chosenSize ▸ hn))
  obtain ⟨v, hv⟩ := someS
  by_cases one : S.card = 1
  · have singletonEq : {v} = S :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simp [one])
    have sEq : S = {v} := singletonEq.symm
    have take_in := inDiff hv
    have small : (withinNeighbors G A {v}).card ≤ 1 := by
      simpa only [sEq, card_singleton] using smallN
    have existsU : ∃ u ∈ A \ B, withinNeighbors G A {v} ⊆ {u} := by
      by_cases empty : withinNeighbors G A {v} = ∅
      · have hn : (A \ B).Nonempty := card_pos.mp (sameDiff ▸ card_pos.mpr diff)
        obtain ⟨u, hu⟩ := hn
        exact ⟨u, hu, by rw [empty]; exact empty_subset _⟩
      · have oneN : (withinNeighbors G A {v}).card = 1 := by
          have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
          omega
        obtain ⟨u, only⟩ := card_eq_one.mp oneN
        have hu : u ∈ withinNeighbors G A {v} := by rw [only]; exact mem_singleton_self _
        exact ⟨u, neighbors_disjoint_part hB
          (singleton_subset_iff.mpr (mem_sdiff.mp take_in).1) hu, by rw [only]⟩
    obtain ⟨u, release_in, edges⟩ := existsU
    exact ⟨⟨{v}, {u}, singleton_nonempty _, singleton_subset_iff.mpr take_in,
      singleton_subset_iff.mpr release_in, by simp, edges,
      singleton_transfer positive hA take_in release_in edges⟩⟩
  · have balance : S.card = (withinNeighbors G A S).card := by
      have s' : (S.erase v).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem hv]
        have := card_pos.mpr (show S.Nonempty from ⟨v, hv⟩)
        omega
      have proper : S.erase v ≠ S := fun eq => notMem_erase v S (eq.symm ▸ hv)
      have key := min_def (S.erase v) (erase_subset _ _) s' proper
      have mono := card_le_card (withinNeighbors_mono G A (erase_subset v S))
      rw [card_erase_of_mem hv] at key
      omega
    have sB : S ⊆ B := inDiff.trans sdiff_subset
    have disj : Disjoint A S := Disjoint.mono_right inDiff disjoint_sdiff
    have route := transfer_minimum_deficient D positive hA
      (RestrictedTarReach.indep_subset hB sB) disj smallN min_def
    exact ⟨⟨S, withinNeighbors G A S, ⟨v, hv⟩, inDiff, neighbors_disjoint_part hB sB, balance,
      Subset.rfl, route.widen (union_subset_union Subset.rfl sB) le_rfl⟩⟩

end DoubleTreeMinors
