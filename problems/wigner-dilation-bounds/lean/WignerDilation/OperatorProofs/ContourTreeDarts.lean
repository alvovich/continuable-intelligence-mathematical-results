import WignerDilation.OperatorProofs.ContourGraph

namespace WignerDilation.OperatorProofs

open Equiv SimpleGraph

noncomputable section

variable {D : Type*} {a sigma : Perm D}

/-- The unordered edge of a dart, with the two endpoints given by rotation orbits. -/
def ribbonDartEdge (sigma a : Perm D) (x : D) : Sym2 (RotationVertex sigma) :=
  s(rotationVertex sigma x, rotationVertex sigma (a x))

theorem ribbonDartEdge_partner (h : IsWickPair a) (x : D) :
    ribbonDartEdge sigma a (a x) = ribbonDartEdge sigma a x := by
  have hp := congrArg (fun p : Perm D ↦ p x) h.1
  simp only [pow_two, Perm.mul_apply, Perm.one_apply] at hp
  simp only [ribbonDartEdge, hp, Sym2.eq_swap]

variable (h : IsWickPair a)
variable (T : SimpleGraph (RotationVertex sigma)) (hT : T ≤ ribbonSimpleGraph h.1)

include hT in
private theorem exists_ribbonDart_rep (e : T.edgeSet) :
    ∃ x : D, ribbonDartEdge sigma a x = e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn
  rename_i u v
  have ht : T.Adj u v := (SimpleGraph.mem_edgeSet (G := T)).mp he
  obtain ⟨_, x, hx, hy⟩ := hT ht
  exact ⟨x, by simp only [ribbonDartEdge, hx, hy]⟩

/-- Pick one original edge for each edge of the spanning tree. -/
noncomputable def ribbonDartRep (e : T.edgeSet) : D :=
  (exists_ribbonDart_rep h T hT e).choose

theorem ribbonDartRep_spec (e : T.edgeSet) :
    ribbonDartEdge sigma a (ribbonDartRep h T hT e) = e.val :=
  (exists_ribbonDart_rep h T hT e).choose_spec

private def representativePair (e : T.edgeSet × Bool) : D :=
  if e.2 then a (ribbonDartRep h T hT e.1) else ribbonDartRep h T hT e.1

private theorem representativePair_edge (e : T.edgeSet × Bool) :
    ribbonDartEdge sigma a (representativePair h T hT e) = e.1.val := by
  rcases e with ⟨e,b⟩
  cases b <;> simp [representativePair, ribbonDartRep_spec, ribbonDartEdge_partner h]

private theorem representativePair_injective : Function.Injective (representativePair h T hT) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ he
  have hef : e = f := by
    apply Subtype.ext
    simpa only [representativePair_edge] using congrArg (ribbonDartEdge sigma a) he
  subst f
  cases b <;> cases c
  · rfl
  · exact ((h.2 (ribbonDartRep h T hT e)) he.symm).elim
  · exact ((h.2 (ribbonDartRep h T hT e)) he).elim
  · rfl

variable [Fintype D]

open Classical in
/-- The retained darts are exactly the original pairs selected over tree edges. -/
noncomputable def retainedRibbonDarts : Finset D :=
  let : Fintype (RotationVertex sigma) := Fintype.ofFinite _
  Finset.univ.map ⟨representativePair h T hT, representativePair_injective h T hT⟩

theorem card_retainedRibbonDarts :
    (retainedRibbonDarts h T hT).card = 2 * Nat.card T.edgeSet := by
  classical
  let : Fintype (RotationVertex sigma) := Fintype.ofFinite _
  simp [retainedRibbonDarts, Nat.card_eq_fintype_card, mul_comm]

theorem ribbonDartRep_mem_retained (e : T.edgeSet) :
    ribbonDartRep h T hT e ∈ retainedRibbonDarts h T hT := by
  classical
  let : Fintype (RotationVertex sigma) := Fintype.ofFinite _
  rw [retainedRibbonDarts, Finset.mem_map]
  exact ⟨(e, false), Finset.mem_univ _, rfl⟩

theorem retainedRibbonDarts_cases (x : D) (hx : x ∈ retainedRibbonDarts h T hT) :
    ∃ e : T.edgeSet, x = ribbonDartRep h T hT e ∨ x = a (ribbonDartRep h T hT e) := by
  classical
  let : Fintype (RotationVertex sigma) := Fintype.ofFinite _
  rw [retainedRibbonDarts, Finset.mem_map] at hx
  obtain ⟨⟨e,b⟩, _, rfl⟩ := hx
  exact ⟨e, by cases b <;> simp [representativePair]⟩

theorem ribbonDartEdge_mem_of_retained (x : D) (hx : x ∈ retainedRibbonDarts h T hT) :
    ribbonDartEdge sigma a x ∈ T.edgeSet := by
  obtain ⟨e, he | he⟩ := retainedRibbonDarts_cases h T hT x hx
  · rw [he, ribbonDartRep_spec]
    exact e.prop
  · rw [he, ribbonDartEdge_partner h, ribbonDartRep_spec]
    exact e.prop

theorem retainedRibbonDarts_iff_partner (x : D) :
    x ∈ retainedRibbonDarts h T hT ↔ a x ∈ retainedRibbonDarts h T hT := by
  classical
  let : Fintype (RotationVertex sigma) := Fintype.ofFinite _
  have hp (y : D) : a (a y) = y := by
    have h' := congrArg (fun q : Perm D ↦ q y) h.1
    simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using h'
  have hmap (y : D) (hy : y ∈ retainedRibbonDarts h T hT) :
      a y ∈ retainedRibbonDarts h T hT := by
    rw [retainedRibbonDarts, Finset.mem_map] at hy ⊢
    obtain ⟨⟨e,b⟩, _, rfl⟩ := hy
    refine ⟨(e,!b), Finset.mem_univ _, ?_⟩
    cases b <;> simp [representativePair, hp]
  exact ⟨hmap x, fun hx ↦ hp x ▸ hmap (a x) hx⟩

end

end WignerDilation.OperatorProofs
