import DoubleTreeMinors.Tar

/-! # Actual TAR routes inside a fixed support, with retained independent vertices -/

open Finset Relation SimpleGraph

namespace DoubleTreeMinors

variable {V : Type*} {G : SimpleGraph V}

/-- The independent set stays inside the designated support and respects the floor. -/
def TarLegal (G : SimpleGraph V) (floor : ℕ) (U X : Finset V) : Prop :=
  G.IsIndepSet (X : Set V) ∧ floor ≤ X.card ∧ X ⊆ U

/-- The same token operation with both states restricted to a designated support. -/
def RestrictedTarStep (G : SimpleGraph V) (floor : ℕ) (U X Y : Finset V) : Prop :=
  TarLegal G floor U X ∧ TarLegal G floor U Y ∧ SupportReachability.Step X Y

/-- A finite route inside a specified support. -/
def RestrictedTarReach (G : SimpleGraph V) (floor : ℕ) (U X Y : Finset V) : Prop :=
  TarLegal G floor U X ∧ ReflTransGen (RestrictedTarStep G floor U) X Y

namespace RestrictedTarReach

variable {U U' X Y Z C : Finset V} {floor q : ℕ}

theorem refl (legal : TarLegal G floor U X) : RestrictedTarReach G floor U X X :=
  ⟨legal, .refl⟩

theorem single (left : TarLegal G floor U X) (right : TarLegal G floor U Y)
    (move : SupportReachability.Step X Y) : RestrictedTarReach G floor U X Y :=
  ⟨left, ReflTransGen.single ⟨left, right, move⟩⟩

theorem trans (xy : RestrictedTarReach G floor U X Y) (yz : RestrictedTarReach G floor U Y Z) :
    RestrictedTarReach G floor U X Z :=
  ⟨xy.1, xy.2.trans yz.2⟩

theorem target (route : RestrictedTarReach G floor U X Y) : TarLegal G floor U Y := by
  rcases route.2.cases_tail with rfl | ⟨_, _, h⟩
  · exact route.1
  · exact h.2.1

theorem symm (route : RestrictedTarReach G floor U X Y) : RestrictedTarReach G floor U Y X := by
  refine ⟨route.target, ?_⟩
  obtain ⟨_, paths⟩ := route
  induction paths with
  | refl => exact .refl
  | tail _ step ih =>
    exact (ReflTransGen.single ⟨step.2.1, step.1, step.2.2.symm⟩).trans ih

theorem widen (route : RestrictedTarReach G floor U X Y) (reg : U ⊆ U') (flo : q ≤ floor) :
    RestrictedTarReach G q U' X Y := by
  have lift {S : Finset V} (h : TarLegal G floor U S) : TarLegal G q U' S :=
    ⟨h.1, flo.trans h.2.1, h.2.2.trans reg⟩
  exact ⟨lift route.1, ReflTransGen.mono
    (fun _ _ step => ⟨lift step.1, lift step.2.1, step.2.2⟩) _ _ route.2⟩

theorem indep_subset {A B : Finset V} (h : G.IsIndepSet (B : Set V)) (sub : A ⊆ B) :
    G.IsIndepSet (A : Set V) := by
  intro a ha b hb ne
  exact h (sub ha) (sub hb) ne

/-- Add vertices individually inside an independent upper set. -/
theorem ascending (sub : X ⊆ Y) (indep : G.IsIndepSet (Y : Set V))
    (support : Y ⊆ U) (lower : floor ≤ X.card) : RestrictedTarReach G floor U X Y := by
  classical
  have legal {A : Finset V} (hX : X ⊆ A) (hY : A ⊆ Y) : TarLegal G floor U A :=
    ⟨indep_subset indep hY, lower.trans (card_le_card hX), hY.trans support⟩
  have build {B : Finset V} (path : ReflTransGen (· ⋖ ·) X B) (hB : B ⊆ Y) :
      ReflTransGen (RestrictedTarStep G floor U) X B := by
    induction path with
    | refl => exact .refl
    | @tail A B pre step ih =>
      have hXA := le_iff_reflTransGen_covBy.mpr pre
      have hAB := step.le
      exact (ih (hAB.trans hB)).tail ⟨
        legal hXA (hAB.trans hB), legal (hXA.trans hAB) hB, Or.inl step⟩
  exact ⟨legal Subset.rfl sub, build (le_iff_reflTransGen_covBy.mp sub) Subset.rfl⟩

/-- Dropping vertices is the reversed ascending route. -/
theorem descending (sub : Y ⊆ X) (indep : G.IsIndepSet (X : Set V))
    (support : X ⊆ U) (lower : floor ≤ Y.card) :
    RestrictedTarReach G floor U X Y :=
  (ascending sub indep support lower).symm

theorem noEdge {A : Finset V} (h : G.IsIndepSet (A : Set V)) {u v : V}
    (hu : u ∈ A) (hv : v ∈ A) : ¬ G.Adj u v :=
  fun e => h hu hv e.ne e

theorem indep_union [DecidableEq V] {A B : Finset V}
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    G.IsIndepSet (↑(A ∪ B) : Set V) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro u hu v hv _ edge
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · exact noEdge hA hu hv edge
  · exact cross _ hu _ hv edge
  · exact cross _ hv _ hu edge.symm
  · exact noEdge hB hu hv edge

/-- Retaining a fixed independent set adds its exact size to every route state. -/
theorem fixedUnion [DecidableEq V] (route : RestrictedTarReach G floor U X Y)
    (hC : G.IsIndepSet (C : Set V)) (hd : Disjoint U C)
    (compat : ∀ u ∈ U, ∀ c ∈ C, ¬ G.Adj u c) :
    RestrictedTarReach G (floor + C.card) (U ∪ C) (X ∪ C) (Y ∪ C) := by
  have extend {A : Finset V} (h : TarLegal G floor U A) :
      TarLegal G (floor + C.card) (U ∪ C) (A ∪ C) := by
    refine ⟨indep_union h.1 hC (fun a ha c hc => compat a (h.2.2 ha) c hc), ?_,
      union_subset_union h.2.2 Subset.rfl⟩
    rw [card_union_of_disjoint (hd.mono_left h.2.2)]
    exact Nat.add_le_add_right h.2.1 _
  have insert_step {A B : Finset V} (bSub : B ⊆ U) (u : V) (hu : u ∉ A)
      (hi : A.cons u hu = B) : ∃ hf : u ∉ A ∪ C, (A ∪ C).cons u hf = B ∪ C := by
    have ub := show u ∈ B from hi ▸ mem_cons_self _ _
    have unC : u ∉ C := Finset.disjoint_left.mp hd (bSub ub)
    refine ⟨fun h => (mem_union.mp h).elim hu unC, ?_⟩
    rw [cons_eq_insert] at hi ⊢
    rw [← insert_union, hi]
  have step {A B : Finset V} (h : RestrictedTarStep G floor U A B) :
      RestrictedTarStep G (floor + C.card) (U ∪ C) (A ∪ C) (B ∪ C) := by
    refine ⟨extend h.1, extend h.2.1, (SupportReachability.step_iff_insert _ _).mpr ?_⟩
    rcases (SupportReachability.step_iff_insert _ _).mp h.2.2 with
      ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · exact Or.inl ⟨v, insert_step h.2.1.2.2 v hv e⟩
    · exact Or.inr ⟨v, insert_step h.1.2.2 v hv e⟩
  refine ⟨extend route.1, ?_⟩
  obtain ⟨_, path⟩ := route
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (step e)

theorem toTarReach (route : RestrictedTarReach G floor U X Y) :
    TarReach G floor X Y := by
  refine ⟨route.1.1, route.1.2.1, ReflTransGen.mono ?_ _ _ route.2⟩
  intro A B step
  exact ⟨step.1.1, step.2.1.1, step.1.2.1, step.2.1.2.1, step.2.2⟩

end RestrictedTarReach
end DoubleTreeMinors
