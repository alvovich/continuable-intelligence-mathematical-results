import DoubleTreeMinors.FlowTrails
import DoubleTreeMinors.Lift
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # The finite vertex-disjoint path theorem on the original simple graph -/

open Finset SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

/-- A set meeting the support of every route from one terminal set to the other. -/
def Separates {V : Type*} (G : SimpleGraph V) (L R Z : Finset V) : Prop :=
  ∀ a ∈ L, ∀ b ∈ R, ∀ p : G.Walk a b, ∃ v ∈ p.support, v ∈ Z

namespace VertexMenger

open ResidualFlow

variable {V : Type*} [Fintype V]

private abbrev Point (V : Type*) := (V × Bool) ⊕ Bool
private abbrev Copies (V : Type*) [Fintype V] := Fin (Fintype.card V + 1)
private abbrev Arc (V : Type*) [Fintype V] :=
  V ⊕ (((V × Bool) × Copies V) ⊕ ((V × V) × Copies V))

private def pin (v : V) : Point V := .inl (v, false)
private def pout (v : V) : Point V := .inl (v, true)
private def source : Point V := .inr false
private def sink : Point V := .inr true

private def gate (v : V) : Arc V := .inl v
private def enter (v : V) (i : Copies V) : Arc V := .inr (.inl ((v, false), i))
private def exit (v : V) (i : Copies V) : Arc V := .inr (.inl ((v, true), i))
private def forward (u v : V) (i : Copies V) : Arc V := .inr (.inr ((u, v), i))

variable (V) in
private def tail : Arc V → Point V
  | .inl v => pin v
  | .inr (.inl ((v, s), _)) => if s then pout v else source
  | .inr (.inr ((u, _), _)) => pout u

variable (V) in
private def head : Arc V → Point V
  | .inl v => pout v
  | .inr (.inl ((v, s), _)) => if s then sink else pin v
  | .inr (.inr ((_, v), _)) => pin v

private def allowed (G : SimpleGraph V) (L R : Finset V) : Arc V → Prop
  | .inl _ => True
  | .inr (.inl ((v, s), _)) => if s then v ∈ R else v ∈ L
  | .inr (.inr ((u, v), _)) => G.Adj u v

open scoped Classical in
private noncomputable def network (G : SimpleGraph V) (L R : Finset V) : Finset (Arc V) :=
  univ.filter (allowed G L R)

@[simp] private theorem mem_network (G : SimpleGraph V) (L R : Finset V) (a : Arc V) :
    a ∈ network G L R ↔ allowed G L R a := by
  classical
  simp [network]

@[simp] private theorem mem_enter {G : SimpleGraph V} {L R : Finset V} {v : V} {i : Copies V} :
    enter v i ∈ network G L R ↔ v ∈ L := by
  rw [mem_network]
  rfl

@[simp] private theorem mem_exit {G : SimpleGraph V} {L R : Finset V} {v : V} {i : Copies V} :
    exit v i ∈ network G L R ↔ v ∈ R := by
  rw [mem_network]
  rfl

@[simp] private theorem mem_forward {G : SimpleGraph V} {L R : Finset V} {u v : V}
    {i : Copies V} : forward u v i ∈ network G L R ↔ G.Adj u v := by
  rw [mem_network]
  rfl

@[simp] private theorem mem_gate (G : SimpleGraph V) (L R : Finset V) (v : V) :
    gate v ∈ network G L R := by simp [gate, allowed]

open scoped Classical in
private theorem no_cross_of_small_cut {D : Finset (Arc V)} {X : Finset (Point V)}
    (small : (enteringArcs (tail V) (head V) D X).card ≤ Fintype.card V)
    {u v : Point V} (label : Copies V → Arc V) (inj : Function.Injective label)
    (present : ∀ i, label i ∈ D) (ht : ∀ i, tail V (label i) = u)
    (hh : ∀ i, head V (label i) = v) : u ∉ X → v ∉ X := by
  classical
  intro hu hv
  let inside (i : Copies V) : enteringArcs (tail V) (head V) D X :=
    ⟨label i, (mem_enteringArcs _ _).mpr ⟨present i, hh i ▸ hv, ht i ▸ hu⟩⟩
  have h := Fintype.card_le_of_injective inside (fun i j eq => inj (congrArg Subtype.val eq))
  rw [Fintype.card_coe, Fintype.card_fin] at h
  omega

private theorem gate_separator {G : SimpleGraph V} {L R : Finset V} {X : Finset (Point V)}
    (startOutside : source ∉ X) (finishInside : sink ∈ X)
    (small : open scoped Classical in
      (enteringArcs (tail V) (head V) (network G L R) X).card ≤ Fintype.card V) :
    ∃ Z, Separates G L R Z ∧
      (open scoped Classical in
        Z.card ≤ (enteringArcs (tail V) (head V) (network G L R) X).card) := by
  classical
  let Z : Finset V := univ.filter fun v => pin v ∉ X ∧ pout v ∈ X
  have memZ (v : V) : v ∈ Z ↔ pin v ∉ X ∧ pout v ∈ X := by simp [Z]
  have entry {v : V} (h : v ∈ L) : pin v ∉ X :=
    no_cross_of_small_cut small (enter v) (fun _ _ eq => by simpa [enter] using eq)
      (fun _ => (mem_enter (G := G) (R := R)).mpr h) (fun _ => rfl) (fun _ => rfl) startOutside
  have moved {u v : V} (h : G.Adj u v) : pout u ∉ X → pin v ∉ X :=
    no_cross_of_small_cut small (forward u v) (fun _ _ eq => by simpa [forward] using eq)
      (fun _ => (mem_forward (L := L) (R := R)).mpr h) (fun _ => rfl) (fun _ => rfl)
  have out {v : V} (h : v ∈ R) : pout v ∈ X := by
    by_contra hout
    exact no_cross_of_small_cut small (exit v) (fun _ _ eq => by simpa [exit] using eq)
      (fun _ => (mem_exit (G := G) (L := L)).mpr h) (fun _ => rfl) (fun _ => rfl) hout finishInside
  have no_route {a b : V} (p : G.Walk a b) (ha : pin a ∉ X)
      (avoid : ∀ v ∈ p.support, v ∉ Z) : pout b ∉ X := by
    induction p with
    | nil => exact fun h => avoid _ (Walk.start_mem_support _) ((memZ _).mpr ⟨ha, h⟩)
    | cons e p ih =>
      have h := fun h => avoid _ (Walk.start_mem_support _) ((memZ _).mpr ⟨ha, h⟩)
      exact ih (moved e h) (fun v hv => avoid v (List.mem_cons_of_mem _ hv))
  refine ⟨Z, fun a ha b hb p => ?_, ?_⟩
  · by_contra! cover
    exact no_route p (entry ha) cover (out hb)
  · apply card_le_card_of_injOn gate
    · intro v hv
      have m := (memZ v).mp hv
      exact (mem_enteringArcs _ _).mpr ⟨mem_gate G L R v, m.2, m.1⟩
    · exact fun _ _ _ _ h => Sum.inl.inj h

private def Decoded (G : SimpleGraph V) (L R : Finset V) (P : Finset (Arc V)) :
    Point V → Prop
  | .inr false =>
    ∃ a ∈ L, ∃ b ∈ R, ∃ p : G.Walk a b, ∀ v ∈ p.support, gate v ∈ P
  | .inr true => True
  | .inl (a, false) =>
    ∃ b ∈ R, ∃ p : G.Walk a b, ∀ v ∈ p.support, gate v ∈ P
  | .inl (a, true) =>
    ∃ b ∈ R, ∃ p : G.Walk a b, ∀ v ∈ p.support, v ≠ a → gate v ∈ P

private theorem decode {G : SimpleGraph V} {L R : Finset V} {s : Point V} {xs : List (Point V)}
    {P : Finset (Arc V)}
    (h : open scoped Classical in
      FlowTrail (tail V) (head V) (network G L R) s sink xs P) :
    Decoded G L R P s := by
  classical
  have aux {s t : Point V} {xs : List (Point V)} {P : Finset (Arc V)}
      (h : FlowTrail (tail V) (head V) (network G L R) s t xs P) (eq : t = sink) :
      Decoded G L R P s := by
    induction h with
    | stop s => rw [eq]; trivial
    | @prepend a t xs P aMem _ _ ht ih =>
      have old := ih eq
      rcases a with v | ((⟨⟨v, s⟩, i⟩) | ⟨⟨u, v⟩, i⟩)
      · change Decoded G L R P (pout v) at old
        change Decoded G L R (insert (gate v) P) (pin v)
        obtain ⟨b, hb, p, hv⟩ := old
        refine ⟨b, hb, p, fun w hw => ?_⟩
        by_cases he : w = v
        · exact mem_insert.mpr (Or.inl (congrArg gate he))
        · exact mem_insert_of_mem (hv w hw he)
      · cases s
        · change enter v i ∈ network G L R at aMem
          change Decoded G L R P (pin v) at old
          change Decoded G L R (insert (enter v i) P) source
          obtain ⟨b, hb, p, hp⟩ := old
          exact ⟨v, mem_enter.mp aMem, b, hb, p, fun w hw => mem_insert_of_mem (hp w hw)⟩
        · change exit v i ∈ network G L R at aMem
          change Decoded G L R (insert (exit v i) P) (pout v)
          exact ⟨v, mem_exit.mp aMem, Walk.nil, fun w hw ne => (ne (by simpa using hw)).elim⟩
      · change forward u v i ∈ network G L R at aMem
        change Decoded G L R P (pin v) at old
        change Decoded G L R (insert (forward u v i) P) (pout u)
        obtain ⟨b, hb, p, hp⟩ := old
        refine ⟨b, hb, Walk.cons (mem_forward.mp aMem) p, ?_⟩
        intro w hw ne
        rw [Walk.support_cons, List.mem_cons] at hw
        exact mem_insert_of_mem (hp w (hw.resolve_left ne))
  exact aux h rfl

omit [Fintype V] in
/-- If every separator has at least k vertices, there are k vertex-disjoint paths. -/
theorem disjoint_paths [Finite V] (G : SimpleGraph V) (L R : Finset V) (k : ℕ)
    (h : ∀ Z, Separates G L R Z → k ≤ Z.card) :
    ∃ (source target : Fin k → V), ∃ path : ∀ i, G.Walk (source i) (target i),
      (∀ i, source i ∈ L ∧ target i ∈ R ∧ (path i).IsPath) ∧
      ∀ i j, i ≠ j → Disjoint (vertices (path i)) (vertices (path j)) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have nBound : k ≤ Fintype.card V := by
    rw [← card_univ]
    exact h univ (fun a _ _ _ p => ⟨a, p.start_mem_support, mem_univ a⟩)
  let : LinearOrder (Point V) :=
    LinearOrder.lift' (Fintype.equivFin (Point V)) (Fintype.equivFin _).injective
  let : LinearOrder (Arc V) :=
    LinearOrder.lift' (Fintype.equivFin (Arc V)) (Fintype.equivFin _).injective
  let S := network G L R
  have everyCut (X : Finset (Point V)) (hs : source ∉ X) (ht : sink ∈ X) :
      k ≤ (enteringArcs (tail V) (head V) S X).card := by
    by_contra! small
    obtain ⟨Z, hZ, hsize⟩ := gate_separator (G := G) (L := L) (R := R)
      hs ht (small.le.trans nBound)
    change Z.card ≤ (enteringArcs (tail V) (head V) S X).card at hsize
    have lower := h Z hZ
    omega
  have z := unitFlow_empty (tail V) (head V) S source sink
  obtain ⟨U, hu⟩ := augmentRounds_complete (tail V) (head V) z (by simpa using everyCut)
  have flow := augmentRounds_sound (tail V) (head V) z hu
  rw [Nat.zero_add] at flow
  obtain ⟨parts, _, routes, distinct⟩ := unitFlow_has_trails (tail V) (head V) flow
  have poss (i : Fin k) :
      ∃ a ∈ L, ∃ b ∈ R, ∃ p : G.Walk a b, ∀ v ∈ p.support, gate v ∈ parts i :=
    decode ((routes i).restrict flow.1)
  choose fromV hFrom toV hTo path hPath using poss
  refine ⟨fromV, toV, fun i => (path i).toPath, ?_, ?_⟩
  · exact fun i => ⟨hFrom i, hTo i, (path i).toPath.property⟩
  · intro i j neq
    refine Set.disjoint_left.mpr fun v hi hj => ?_
    exact Finset.disjoint_left.mp (distinct i j neq)
      (hPath i v ((path i).support_toPath_subset_support hi))
      (hPath j v ((path j).support_toPath_subset_support hj))

end VertexMenger
end DoubleTreeMinors
