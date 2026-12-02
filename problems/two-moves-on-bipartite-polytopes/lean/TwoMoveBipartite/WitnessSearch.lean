import TwoMoveBipartite.PruneExecution
import TwoMoveBipartite.ComparableExecution

/-! # Executable middle-state search with explicit feasibility checks -/

namespace TwoMoveBipartite

open Finset
open scoped symmDiff

variable {n : ℕ}

/-- A state is upper precisely when all selected vertices pass one successor scan. -/
def upperListed (g : ListedGraph n) (R X : Mask n) : Bool :=
  (List.finRange n).all fun v => !X.has v || successorOK g R X v

theorem upperListed_correct (g : ListedGraph n) (R X : Mask n) :
    upperListed g R X = true ↔ Upper g.toSimpleGraph R.selected X.selected := by
  simp only [upperListed, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, successorOK_correct]
  constructor
  · intro h u v he hu
    exact ((h u).resolve_left (fun hno => hno ((Mask.mem_selected _ _).mp hu))) v he
  · intro h u
    by_cases hu : u ∈ X.selected
    · exact Or.inr (fun v e => h e hu)
    · exact Or.inl (fun h => hu ((Mask.mem_selected _ _).mpr h))

/-- Validate both actual induced differences and the intermediate state. -/
def middleOK (g : ListedGraph n) (R P Q Z : Mask n) : Bool :=
  upperListed g R Z && (P.flipped Z).connected g && (Q.flipped Z).connected g

theorem middleOK_correct (g : ListedGraph n) (R P Q Z : Mask n) :
    middleOK g R P Q Z = true ↔
      Upper g.toSimpleGraph R.selected Z.selected ∧
        Move g.toSimpleGraph P.selected Z.selected ∧
        Move g.toSimpleGraph Q.selected Z.selected := by
  simp only [middleOK, Bool.and_eq_true, upperListed_correct, Mask.connected_correct,
    Mask.flipped_selected, Move, and_assoc]

def checkedMiddle (g : ListedGraph n) (R P Q Z : Mask n) : Option (Mask n) :=
  if middleOK g R P Q Z then some Z else none

theorem checkedMiddle_some {g : ListedGraph n} {R P Q Z U : Mask n}
    (h : checkedMiddle g R P Q Z = some U) : middleOK g R P Q U = true := by
  unfold checkedMiddle at h
  split at h
  · obtain rfl := Option.some.inj h
    assumption
  · contradiction

/-- A candidate in the interval between comparable endpoints. -/
def intervalWitness (g : ListedGraph n) (R P Q : Mask n) : Option (Mask n) :=
  if P.subsetOf Q then
    let D := Q.difference P
    D.first.bind fun a => checkedMiddle g R P Q (P.union (listedComponent g D a))
  else none

theorem intervalWitness_some {g : ListedGraph n} {R P Q Z : Mask n}
    (h : intervalWitness g R P Q = some Z) : middleOK g R P Q Z = true := by
  unfold intervalWitness at h
  split at h
  · obtain ⟨_, _, hz⟩ := Option.bind_eq_some_iff.mp h
    exact checkedMiddle_some hz
  · contradiction

theorem intervalWitness_complete {g : ListedGraph n} {R P Q : Mask n}
    (hP : Upper g.toSimpleGraph R.selected P.selected)
    (hQ : Upper g.toSimpleGraph R.selected Q.selected)
    (noedge : ¬ Move g.toSimpleGraph P.selected Q.selected)
    (exists_mid : IntervalMiddle g.toSimpleGraph R.selected P.selected Q.selected) :
    ∃ Z, intervalWitness g R P Q = some Z := by
  obtain ⟨Z, hPZ, hZQ, hzUpper, h₁, h₂⟩ := exists_mid
  have hpq := hPZ.trans hZQ
  have hn : ¬ Q.selected ⊆ P.selected := fun h => h₁.ne (hPZ.antisymm (hZQ.trans h))
  obtain ⟨u, hu, hup⟩ := Finset.not_subset.mp hn
  let D := Q.difference P
  have dn : D.selected.Nonempty := ⟨u, by
    rw [Mask.difference_selected]
    exact mem_sdiff.mpr ⟨hu, hup⟩⟩
  obtain ⟨a, hfind⟩ := Mask.first_exists dn
  have ha : a ∈ Q.selected \ P.selected := by
    simpa only [D, Mask.difference_selected] using Mask.first_some hfind
  have supported :=
    (interval_two hpq ha hP hQ).mp (Or.inr ⟨Z, hPZ, hZQ, hzUpper, h₁, h₂⟩)
  have hc : Connected g.toSimpleGraph ((Q.selected \ P.selected) \
      component g.toSimpleGraph (Q.selected \ P.selected) a) := by
    exact supported.resolve_left (fun h => noedge (by
      simpa only [Move, diff_of_subset hpq] using h))
  let C := component g.toSimpleGraph (Q.selected \ P.selected) a
  have hC : C ⊆ Q.selected \ P.selected := component_subset _ _ _
  have dis : Disjoint P.selected C := disjoint_left.mpr fun _ h hc => (mem_sdiff.mp (hC hc)).2 h
  have hq : P.selected ∪ C ⊆ Q.selected :=
    union_subset hpq (fun _ hs => (mem_sdiff.mp (hC hs)).1)
  let z := P.union (listedComponent g D a)
  have eq : z.selected = P.selected ∪ C := by
    simp only [z, Mask.union_selected, listedComponent_correct, D, Mask.difference_selected, C]
  have good : middleOK g R P Q z = true := by
    apply (middleOK_correct _ _ _ _ _).mpr
    rw [eq]
    refine ⟨upper_add_difference_component hP hQ, ?_, ?_⟩
    · rw [Move, union_diff_of_disjoint dis]
      exact component_connected ha
    · rw [Move, symmDiff_comm, diff_of_subset hq, union_sdiff_cancel_component]
      simpa only [D, Mask.difference_selected] using hc
  refine ⟨z, ?_⟩
  rw [intervalWitness, if_pos ((Mask.subsetOf_correct _ _).mpr hpq)]
  change (D.first.bind fun a => checkedMiddle g R P Q (P.union (listedComponent g D a))) = _
  rw [hfind, Option.bind_some, checkedMiddle, if_pos good]

/-- Label both induced subgraphs once and test distinct component incidences. -/
def comparableUpper (g : ListedGraph n) (R P Q : Mask n) : Option (Mask n) :=
  (comparableComponent g (Q.difference P) Q.opposite).bind fun C =>
    checkedMiddle g R P Q (Q.union C)

theorem comparableUpper_some {g : ListedGraph n} {R P Q Z : Mask n}
    (h : comparableUpper g R P Q = some Z) : middleOK g R P Q Z = true := by
  obtain ⟨_, _, hz⟩ := Option.bind_eq_some_iff.mp h
  exact checkedMiddle_some hz

theorem comparableUpper_complete {g : ListedGraph n} {R P Q : Mask n}
    (hpq : P.selected ⊆ Q.selected) (hq : Upper g.toSimpleGraph R.selected Q.selected)
    (h : CommonUpper g.toSimpleGraph R.selected P.selected Q.selected) :
    ∃ Z, comparableUpper g R P Q = some Z := by
  let O := Q.opposite
  let D := Q.difference P
  have hO : ∀ ⦃v⦄, v ∈ O.selected ↔ v ∉ Q.selected := by
    intro v
    rw [Mask.opposite_selected]
    exact mem_outside
  have hd : Disjoint D.selected O.selected := by
    rw [Mask.difference_selected]
    exact disjoint_left.mpr fun _ hx ho => hO.mp ho (mem_sdiff.mp hx).1
  rw [CommonUpper, union_eq_right.mpr hpq] at h
  have some_component := (common_upper_comparable hpq hq (O := O.selected) hO).mp h
  obtain ⟨C, he⟩ := comparableComponent_complete hd (by
    simpa only [D, Mask.difference_selected] using some_component)
  obtain ⟨a, ha, hC, hc⟩ := comparableComponent_some hd he
  have dis : Disjoint Q.selected C.selected := disjoint_left.mpr fun v hq hv =>
    hO.mp (component_subset _ _ a (hC ▸ hv)) hq
  have good : middleOK g R P Q (Q.union C) = true := by
    apply (middleOK_correct _ _ _ _ _).mpr
    rw [Mask.union_selected]
    refine ⟨hC.symm ▸ upper_add_component hq hO a, ?_, ?_⟩
    · rw [Move, diff_of_subset (hpq.trans subset_union_left), add_sdiff hpq dis]
      simpa only [D, Mask.difference_selected] using hc
    · rw [Move, union_diff_of_disjoint dis, hC]
      exact component_connected ha
  refine ⟨Q.union C, ?_⟩
  change (comparableComponent g D O).bind (fun C' => checkedMiddle g R P Q (Q.union C')) = _
  rw [he, Option.bind_some, checkedMiddle, if_pos good]

/-- A common upper neighbor supplied by the greatest surviving optional set. -/
def incomparableUpper (g : ListedGraph n) (R P Q : Mask n) : Option (Mask n) :=
  let A := Q.difference P
  let B := P.difference Q
  let H := P.union Q
  let O := H.opposite
  A.first.bind fun a => B.first.bind fun b =>
    checkedMiddle g R P Q (H.union (survivingListed g R H A B a b O))

theorem incomparableUpper_some {g : ListedGraph n} {R P Q Z : Mask n}
    (h : incomparableUpper g R P Q = some Z) : middleOK g R P Q Z = true := by
  obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.mp ha
  exact checkedMiddle_some hb

theorem incomparableUpper_complete {g : ListedGraph n} {R P Q : Mask n}
    (hP : Upper g.toSimpleGraph R.selected P.selected)
    (hQ : Upper g.toSimpleGraph R.selected Q.selected)
    (hpq : ¬ P.selected ⊆ Q.selected) (hqp : ¬ Q.selected ⊆ P.selected)
    (mid : CommonUpper g.toSimpleGraph R.selected P.selected Q.selected) :
    ∃ Z, incomparableUpper g R P Q = some Z := by
  let A := Q.difference P
  let B := P.difference Q
  let H := P.union Q
  let O := H.opposite
  obtain ⟨u, hu, hup⟩ := Finset.not_subset.mp hqp
  obtain ⟨v, hv, hvq⟩ := Finset.not_subset.mp hpq
  obtain ⟨a, hfa⟩ := Mask.first_exists (X := A) ⟨u, by
    simp only [A, Mask.difference_selected, mem_sdiff, hu, hup, and_self, not_false_eq_true]⟩
  obtain ⟨b, hfb⟩ := Mask.first_exists (X := B) ⟨v, by
    simp only [B, Mask.difference_selected, mem_sdiff, hv, hvq, and_self, not_false_eq_true]⟩
  have ha : a ∈ Q.selected \ P.selected := by
    simpa only [A, Mask.difference_selected] using Mask.first_some hfa
  have hb : b ∈ P.selected \ Q.selected := by
    simpa only [B, Mask.difference_selected] using Mask.first_some hfb
  have hO : ∀ ⦃v⦄, v ∈ O.selected ↔ v ∉ P.selected ∪ Q.selected := by
    simp only [O, Mask.opposite_selected, H, Mask.union_selected, mem_outside, implies_true]
  have test := (common_upper_pruning hP hQ ha hb hO).mp mid
  let X := surviving g.toSimpleGraph R.selected (P.selected ∪ Q.selected)
    (Q.selected \ P.selected) (P.selected \ Q.selected) a b O.selected
  have sub : X ⊆ O.selected := iterate_subset (prune_subset _ _ _ _ _ _ _) _ _
  have stable : prune g.toSimpleGraph R.selected (P.selected ∪ Q.selected)
      (Q.selected \ P.selected) (P.selected \ Q.selected) a b X = X :=
    iterate_fixed (prune_subset _ _ _ _ _ _ _) O.selected O.selected.card le_rfl
  have feasible := fixed_feasible _ _ _ _ _ _ _ (upper_union hP hQ) stable
    (mem_union_left _ ha) (mem_union_left _ hb) test.1 test.2
  let z := H.union (survivingListed g R H A B a b O)
  have eq : z.selected = (P.selected ∪ Q.selected) ∪ X := by
    simp only [z, Mask.union_selected, survivingListed_correct, H, A, B,
      Mask.difference_selected, X]
  have hdis := disjoint_of_optional hO sub
  have hPQ : (P.selected ∪ Q.selected) \ P.selected = Q.selected \ P.selected :=
    by ext v; simp only [mem_sdiff, mem_union]; tauto
  have hQP : (P.selected ∪ Q.selected) \ Q.selected = P.selected \ Q.selected := by
    ext v
    simp only [mem_sdiff, mem_union]
    tauto
  have good : middleOK g R P Q z = true := by
    apply (middleOK_correct _ _ _ _ _).mpr
    rw [eq]
    refine ⟨feasible.1, ?_, ?_⟩
    · rw [Move, diff_of_subset (subset_union_left.trans subset_union_left),
        add_sdiff subset_union_left hdis, hPQ]
      exact feasible.2.2.2.1
    · rw [Move, diff_of_subset (subset_union_right.trans subset_union_left),
        add_sdiff subset_union_right hdis, hQP]
      exact feasible.2.2.2.2
  refine ⟨z, ?_⟩
  change (A.first.bind fun a => B.first.bind fun b =>
    checkedMiddle g R P Q (H.union (survivingListed g R H A B a b O))) = _
  rw [hfa, Option.bind_some, hfb, Option.bind_some, checkedMiddle, if_pos good]

end TwoMoveBipartite
