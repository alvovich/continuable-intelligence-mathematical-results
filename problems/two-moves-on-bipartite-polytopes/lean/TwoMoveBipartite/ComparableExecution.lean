import TwoMoveBipartite.ComponentIncidences
import TwoMoveBipartite.MaskOperations

/-! # The one-pass incidence test in the comparable case -/

namespace TwoMoveBipartite

open Finset

variable {n : ℕ}

namespace Labels

/-- Exactly one actual vertex is named by each nonempty component. -/
def roots (L : Labels n) : List (Fin n) :=
  (List.finRange n).filter fun r => L.owner r == some r

theorem mem_roots (L : Labels n) (r : Fin n) : r ∈ L.roots ↔ L.owner r = some r := by
  simp [roots]

theorem roots_nodup (L : Labels n) : L.roots.Nodup :=
  (List.nodup_finRange _).filter _

/-- Recover the selected optional component in one vertex scan. -/
def componentMask (L : Labels n) (r : Fin n) : Mask n :=
  Vector.ofFn fun v => L.owner v == some r

theorem mem_componentMask (L : Labels n) (r v : Fin n) :
    v ∈ (L.componentMask r).selected ↔ L.owner v = some r := by
  simp [componentMask, Mask.has]

end Labels

theorem inducedLabels_root_correct (g : ListedGraph n) (X : Mask n) {v r : Fin n}
    (h : (inducedLabels g X).owner v = some r) :
    (inducedLabels g X).owner r = some r := by
  have path := inducedLabels_owner_reaches g X h
  exact ((inducedLabels_iff_within g X path.1 path.2.1).mpr path).trans h

theorem inducedLabels_mem_component {g : ListedGraph n} {X : Mask n} {r : Fin n}
    (root : (inducedLabels g X).owner r = some r) (v : Fin n) :
    (inducedLabels g X).owner v = some r ↔ v ∈ component g.toSimpleGraph X.selected r := by
  rw [mem_component]
  constructor
  · exact inducedLabels_owner_reaches g X
  · intro w
    exact ((inducedLabels_iff_within g X w.1 w.2.1).mpr w).symm.trans root

theorem inducedLabels_componentMask {g : ListedGraph n} {X : Mask n} {r : Fin n}
    (root : (inducedLabels g X).owner r = some r) :
    ((inducedLabels g X).componentMask r).selected = component g.toSimpleGraph X.selected r := by
  ext v
  rw [Labels.mem_componentMask, inducedLabels_mem_component root]

/-- Whether an optional component joins every forced component, as a counted incidence test. -/
def joinsEveryComponent (forced optional : Labels n) (g : ListedGraph n) (s : Fin n) : Bool :=
  let roots := forced.roots
  let buckets := componentBuckets forced
  let total := IncidenceTally.tally roots (touchingLabels g buckets optional)
  decide (total.count s = roots.length)

theorem joinsEveryComponent_correct {g : ListedGraph n} {D O : Mask n}
    (dis : Disjoint D.selected O.selected) {s : Fin n}
    (root : (inducedLabels g O).owner s = some s) :
    joinsEveryComponent (inducedLabels g D) (inducedLabels g O) g s = true ↔
      Connected g.toSimpleGraph (D.selected ∪ component g.toSimpleGraph O.selected s) := by
  let LF := inducedLabels g D
  let LO := inducedLabels g O
  have hs := (inducedLabels_owner_reaches g O root).1
  have hCD := dis.mono le_rfl (component_subset g.toSimpleGraph O.selected s)
  rw [connected_union_iff_touches (component_connected hs) hCD]
  rw [joinsEveryComponent, decide_eq_true_eq]
  rw [(IncidenceTally.tally_correct LF.roots
    (touchingLabels g (componentBuckets LF) LO) LF.roots_nodup s).1,
    List.length_filter_eq_length_iff]
  constructor
  · intro all d hd
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((inducedLabels_owner_iff g D d).mpr hd)
    have hr' := inducedLabels_root_correct g D hr
    have hrRoot := (Labels.mem_roots _ _).mpr hr'
    obtain ⟨u, v, hu, hv, edge⟩ :=
      (mem_touchingLabels g LF LO r s).mp (of_decide_eq_true (all r hrRoot))
    have hdR := (inducedLabels_mem_component hr' d).mp hr
    have huR := (inducedLabels_mem_component hr' u).mp hu
    rw [← component_eq_of_mem hdR] at huR
    exact ⟨u, huR, v, (inducedLabels_mem_component root v).mp hv, edge⟩
  · intro all r hrRoot
    have hr := (Labels.mem_roots LF r).mp hrRoot
    have hrD := (inducedLabels_owner_reaches g D hr).1
    obtain ⟨u, hu, v, hv, edge⟩ := all r hrD
    exact decide_eq_true ((mem_touchingLabels g LF LO r s).mpr
      ⟨u, v, (inducedLabels_mem_component hr u).mpr hu,
        (inducedLabels_mem_component root v).mpr hv, edge⟩)

/-- Label both induced graphs, scan each forced adjacency row once, then extract one witness.
The tally is constructed once outside the optional labels scan. -/
def comparableComponent (g : ListedGraph n) (D O : Mask n) : Option (Mask n) :=
  let forced := inducedLabels g D
  let optional := inducedLabels g O
  let roots := forced.roots
  let buckets := componentBuckets forced
  let tally := IncidenceTally.tally roots (touchingLabels g buckets optional)
  let targetCount := roots.length
  ((List.finRange n).find? fun s =>
    (optional.owner s == some s) && decide (tally.count s = targetCount)).map
      optional.componentMask

theorem comparableComponent_some {g : ListedGraph n} {D O Z : Mask n}
    (dis : Disjoint D.selected O.selected)
    (h : comparableComponent g D O = some Z) :
    ∃ a ∈ O.selected, Z.selected = component g.toSimpleGraph O.selected a ∧
      Connected g.toSimpleGraph (D.selected ∪ Z.selected) := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have good := List.find?_some hs
  have hr : (inducedLabels g O).owner s = some s := by
    exact eq_of_beq ((Bool.and_eq_true_iff.mp good).1)
  have hcount : joinsEveryComponent (inducedLabels g D) (inducedLabels g O) g s = true :=
    (Bool.and_eq_true_iff.mp good).2
  have he := inducedLabels_componentMask hr
  refine ⟨s, (inducedLabels_owner_reaches g O hr).1, he, ?_⟩
  rw [he]
  exact (joinsEveryComponent_correct dis hr).mp hcount

theorem comparableComponent_complete {g : ListedGraph n} {D O : Mask n}
    (dis : Disjoint D.selected O.selected)
    (some_component : ∃ a ∈ O.selected,
      Connected g.toSimpleGraph (D.selected ∪ component g.toSimpleGraph O.selected a)) :
    ∃ Z, comparableComponent g D O = some Z := by
  obtain ⟨a, ha, h⟩ := some_component
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((inducedLabels_owner_iff g O a).mpr ha)
  have hr := inducedLabels_root_correct g O hs
  have hc := component_eq_of_mem ((inducedLabels_mem_component hr a).mp hs)
  have hcount := (joinsEveryComponent_correct dis hr).mpr (hc ▸ h)
  apply Option.ne_none_iff_exists'.mp
  intro hn
  unfold comparableComponent at hn
  have hf := Option.map_eq_none_iff.mp hn
  have notFound := List.find?_eq_none.mp hf s (List.mem_finRange _)
  apply notFound
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hr, hcount⟩

end TwoMoveBipartite
