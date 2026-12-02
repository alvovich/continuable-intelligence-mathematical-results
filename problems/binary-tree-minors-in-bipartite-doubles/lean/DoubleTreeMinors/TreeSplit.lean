import DoubleTreeMinors.TreeBranches

/-! # Replacing one tree node by the assigned components of its bag -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors.TreeBags

variable {V I F : Type*} {G : SimpleGraph V} {T : SimpleGraph I} [Fintype I]
variable {x y : I}

/-- The other neighbors attach to a selected new node. -/
abbrev BranchAssign (T : SimpleGraph I) (x y : I) (F : Type*) :=
  {z : I // T.Adj x z ∧ z ≠ y} → F

abbrev SplitNode (I : Type*) (x : I) (F : Type*) := {q : I // q ≠ x} ⊕ F

private def attachment (assign : BranchAssign T x y F) (q : {q : I // q ≠ x}) (c : F) : Prop :=
  q.val = y ∨ ∃ (e : T.Adj x q.val) (n : q.val ≠ y), assign ⟨q.val, e, n⟩ = c

/-- Replace one node by F and attach every other neighbor to its assigned representative. -/
def splitIndex (assign : BranchAssign T x y F) : SimpleGraph (SplitNode I x F) where
  Adj
    | .inl q, .inl r => T.Adj q.val r.val
    | .inl q, .inr c => attachment assign q c
    | .inr c, .inl q => attachment assign q c
    | .inr _, .inr _ => False
  symm := ⟨by
    intro a b e
    cases a <;> cases b
    · exact e.symm
    · exact e
    · exact e
    · exact e⟩
  loopless := ⟨by
    intro a e
    cases a with
    | inl q => exact (T.loopless.irrefl q.val) e
    | inr c => exact e⟩

private theorem bridge_of_partition {J : Type*} {K : SimpleGraph J} {a b : J}
    (P : J → Prop) (ha : P a) (hb : ¬ P b)
    (cross : ∀ {u v}, K.Adj u v → P u → ¬ P v → s(u, v) = s(a, b)) :
    K.IsBridge s(a, b) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  have preserve {u v : J} (p : (K.deleteEdges {s(a, b)}).Walk u v) (inp : P u) : P v := by
    induction p with
    | nil => exact inp
    | cons edge rest ih =>
      apply ih
      by_contra no
      have he := deleteEdges_adj.mp edge
      exact he.2 (cross he.1 inp no)
  exact hb (preserve p ha)

private theorem cut_crossing {a b u v : I} (e : T.Adj u v)
    (hu : u ∈ halfIndices T a b) (hv : v ∉ halfIndices T a b) :
    s(u, v) = s(a, b) := by
  by_contra neq
  have kept : (T.deleteEdges {s(a, b)}).Adj u v := by
    simpa [deleteEdges_adj, neq] using e
  exact hv (mem_halfIndices.mpr ((mem_halfIndices.mp hu).trans kept.reachable))

variable (D : TreeBags G T) (eXY : T.Adj x y) (assign : BranchAssign T x y F)

omit [Fintype I] in
include D eXY in
private theorem original_bridge [Finite I] {a b : {q : I // q ≠ x}} (e : T.Adj a.val b.val) :
    (splitIndex assign).IsBridge s(Sum.inl a, Sum.inl b) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let U := halfIndices T a.val b.val
  have outside : b.val ∉ U := D.branch_excludes e.symm
  let P : SplitNode I x F → Prop
    | .inl c => c.val ∈ U
    | .inr _ => x ∈ U
  have stays (c : {q : I // q ≠ x}) (adj : T.Adj x c.val) : c.val ∈ U ↔ x ∈ U := by
    have cannot {v w : I} (a₁ : T.Adj v w) (eq : s(v, w) = s(x, c.val))
        (hv : v ∈ U) (hw : w ∉ U) : False := by
      have crossing := cut_crossing a₁ hv hw
      rcases Sym2.eq_iff.mp (eq.symm.trans crossing) with ⟨h, _⟩ | ⟨h, _⟩
      · exact a.property h.symm
      · exact b.property h.symm
    exact ⟨fun hc => by_contra (cannot adj.symm Sym2.eq_swap hc),
      fun hx => by_contra (cannot adj rfl hx)⟩
  refine bridge_of_partition (K := splitIndex assign) (a := .inl a) (b := .inl b) P
    (mem_halfIndices.mpr .rfl) outside ?_
  intro u v e hu hv
  rcases u with u | c <;> rcases v with v | c'
  · have he := cut_crossing (show T.Adj u.val v.val from e) hu hv
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Sum.inl (Subtype.ext h₁),
        congrArg Sum.inl (Subtype.ext h₂)⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Sum.inl (Subtype.ext h₁),
        congrArg Sum.inl (Subtype.ext h₂)⟩)
  · have hadj : T.Adj x u.val := by
      rcases (show attachment assign u c' from e) with eu | ⟨ee, _, _⟩
      · exact eu.symm ▸ eXY
      · exact ee
    exact (hv ((stays u hadj).mp hu)).elim
  · have hadj : T.Adj x v.val := by
      rcases (show attachment assign v c from e) with ev | ⟨ee, _, _⟩
      · exact ev.symm ▸ eXY
      · exact ee
    exact (hv ((stays v hadj).mpr hu)).elim
  · exact e.elim

private def master : {q : I // q ≠ x} := ⟨y, eXY.ne.symm⟩

open scoped Classical in
private noncomputable def label (q : {q : I // q ≠ x}) : Option F :=
  if h : (D.branchIndex x q).val = y then none
  else some (assign ⟨_, (D.branchIndex x q).property, h⟩)

private theorem label_master : D.label assign (master eXY) = none := by
  classical
  have eq := D.branchIndex_at_neighbor (master eXY) eXY
  exact dif_pos eq

private theorem label_attached {q : {q : I // q ≠ x}}
    (e : T.Adj x q.val) (neq : q.val ≠ y) :
    D.label assign q = some (assign ⟨q.val, e, neq⟩) := by
  classical
  let p := D.branchIndex x q
  have eq : p.val = q.val := D.branchIndex_at_neighbor q e
  have ne : p.val ≠ y := fun h => neq (eq.symm.trans h)
  have h : D.label assign q = some (assign ⟨p.val, p.property, ne⟩) :=
    dif_neg ne
  exact h.trans (congrArg (some ∘ assign) (Subtype.ext eq))

private theorem label_adj {a b : {q : I // q ≠ x}} (e : T.Adj a.val b.val) :
    D.label assign a = D.label assign b := by
  classical
  have he := D.branchIndex_adj e
  have eq : D.branchIndex x a = D.branchIndex x b := Subtype.ext he
  let f (z : {v : I // T.Adj x v}) : Option F :=
    if h : z.val = y then none else some (assign ⟨z.val, z.property, h⟩)
  exact congrArg f eq

omit [Fintype I] in
include D eXY in
private theorem master_bridge [Finite I] (c : F) :
    (splitIndex assign).IsBridge s(Sum.inr c, Sum.inl (master eXY)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let P : SplitNode I x F → Prop
    | .inl a => D.label assign a = some c
    | .inr d => d = c
  have outside : ¬ P (Sum.inl (master eXY)) := by
    change D.label assign (master eXY) ≠ some c
    rw [D.label_master eXY assign]
    intro impossible
    cases impossible
  refine bridge_of_partition (K := splitIndex assign) (a := .inr c)
    (b := .inl (master eXY)) P rfl outside ?_
  intro u v e hu hv
  rcases u with u | c₁ <;> rcases v with v | c₂
  · change D.label assign u = some c at hu
    exact (hv ((D.label_adj assign e).symm.trans hu)).elim
  · rcases (show attachment assign u c₂ from e) with hm | ⟨e₀, ne, eq⟩
    · have he : u = master eXY := Subtype.ext hm
      exact (outside (he ▸ hu)).elim
    · have h := D.label_attached assign e₀ ne
      have same : c₂ = c := Option.some.inj (eq ▸ h.symm.trans hu)
      exact (hv same).elim
  · change c₁ = c at hu
    subst c₁
    rcases (show attachment assign v c from e) with hm | ⟨e₀, ne, eq⟩
    · rw [show v = master eXY from Subtype.ext hm]
    · exact (hv ((D.label_attached assign e₀ ne).trans (congrArg some eq))).elim
  · exact e.elim

omit [Fintype I] in
include D eXY in
private theorem attached_bridge [Finite I] {q : {q : I // q ≠ x}}
    (edge : T.Adj x q.val) (ne : q.val ≠ y) :
    (splitIndex assign).IsBridge s(Sum.inl q, Sum.inr (assign ⟨q.val, edge, ne⟩)) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let P : SplitNode I x F → Prop
    | .inl a => (D.branchIndex x a).val = q.val
    | .inr _ => False
  refine bridge_of_partition (K := splitIndex assign) (a := .inl q)
    (b := .inr (assign ⟨q.val, edge, ne⟩)) P (D.branchIndex_at_neighbor q edge) id ?_
  intro u v e hu hv
  rcases u with u | c
  · rcases v with v | c
    · have he := D.branchIndex_adj (show T.Adj u.val v.val from e)
      exact (hv (he.symm.trans hu)).elim
    · rcases (show attachment assign u c from e) with eq | ⟨e', hn, he⟩
      · have uu := D.branchIndex_at_neighbor u (eq.symm ▸ eXY)
        exact (ne (hu.symm.trans (uu.trans eq))).elim
      · have uu := D.branchIndex_at_neighbor u e'
        have same : u = q := Subtype.ext (uu.symm.trans hu)
        subst u
        rw [← he]
  · exact hu.elim

omit [Fintype I] in
include D eXY in
private theorem split_connected [Finite I] : (splitIndex assign).Connected := by
  classical
  let : Fintype I := Fintype.ofFinite I
  apply (SimpleGraph.connected_iff _).mpr
  let y' := master eXY
  let old : T.induce {q : I | q ≠ x} →g splitIndex assign := ⟨Sum.inl, fun h => h⟩
  have all (v : SplitNode I x F) : (splitIndex assign).Reachable v (.inl y') := by
    rcases v with q | c
    · let b := D.branchIndex x q
      let b' : {q : I // q ≠ x} := ⟨b.val, b.property.ne.symm⟩
      have conn := half_connected (T := T) b.val x
      obtain ⟨p, hp⟩ := conn.2 q.val (D.branchIndex_mem x q) b.val (mem_halfIndices.mpr .rfl)
      have only (v : I) (h : v ∈ p.support) : v ∈ ({q : I | q ≠ x} : Set I) :=
        fun he => D.branch_excludes b.property (he ▸ hp _ h)
      have reaches : (splitIndex assign).Reachable (.inl q) (.inl b') :=
        (((p.induce _ only).copy (Subtype.ext rfl) (Subtype.ext rfl)).map old).reachable
      by_cases eq : b.val = y
      · exact (show b' = y' from Subtype.ext eq) ▸ reaches
      · let c := assign ⟨b.val, b.property, eq⟩
        have toC : (splitIndex assign).Adj (.inl b') (.inr c) :=
          Or.inr ⟨b.property, eq, rfl⟩
        have toY : (splitIndex assign).Adj (.inr c) (.inl y') := Or.inl rfl
        exact reaches.trans (toC.reachable.trans toY.reachable)
    · have toY : (splitIndex assign).Adj (.inr c) (.inl y') := Or.inl rfl
      exact toY.reachable
  exact ⟨fun v u => (all v).trans (all u).symm, ⟨.inl y'⟩⟩

omit [Fintype I] in
include D eXY in
/-- The split index is still a tree, with every new connection checked. -/
theorem split_is_tree [Finite I] : (splitIndex assign).IsTree := by
  refine ⟨D.split_connected eXY assign, isAcyclic_iff_forall_isBridge.mpr ?_⟩
  intro e he
  induction e using Sym2.inductionOn with
  | hf a b =>
    have adj := ((SimpleGraph.mem_edgeSet _).mp he : (splitIndex assign).Adj a b)
    cases a with
    | inr c =>
      cases b with
      | inr d => exact adj.elim
      | inl q =>
        rcases (show attachment assign q c from adj) with eq | ⟨edge, neq, h⟩
        · exact (show q = master eXY from Subtype.ext eq) ▸ D.master_bridge eXY assign c
        · rw [Sym2.eq_swap]
          exact h ▸ D.attached_bridge eXY assign edge neq
    | inl q =>
      cases b with
      | inl r => exact D.original_bridge eXY assign adj
      | inr c =>
        rcases (show attachment assign q c from adj) with eq | ⟨edge, neq, h⟩
        · rw [Sym2.eq_swap]
          exact (show q = master eXY from Subtype.ext eq) ▸ D.master_bridge eXY assign c
        · exact h ▸ D.attached_bridge eXY assign edge neq

end DoubleTreeMinors.TreeBags
