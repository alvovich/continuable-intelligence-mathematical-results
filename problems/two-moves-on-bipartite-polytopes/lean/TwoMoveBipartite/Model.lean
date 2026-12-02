import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.SymmDiff

namespace TwoMoveBipartite

open scoped symmDiff

variable {V : Type*}

/-- Reachability in the subgraph induced by a finite vertex set. -/
def Within (G : SimpleGraph V) (X : Finset V) (a b : V) : Prop :=
  a ∈ X ∧ b ∈ X ∧ Relation.ReflTransGen
    (fun u v => u ∈ X ∧ v ∈ X ∧ G.Adj u v) a b

variable {G : SimpleGraph V} {X Y : Finset V} {a b c : V}

theorem Within.refl (ha : a ∈ X) : Within G X a a :=
  ⟨ha, ha, .refl⟩

theorem Within.edge (ha : a ∈ X) (hb : b ∈ X) (h : G.Adj a b) : Within G X a b :=
  ⟨ha, hb, .single ⟨ha, hb, h⟩⟩

theorem Within.symm (h : Within G X a b) : Within G X b a := by
  obtain ⟨ha, hb, hr⟩ := h
  refine ⟨hb, ha, ?_⟩
  clear ha hb
  induction hr with
  | refl => exact .refl
  | tail _ he ih =>
    exact (Relation.ReflTransGen.single ⟨he.2.1, he.1, he.2.2.symm⟩).trans ih

theorem Within.trans (h : Within G X a b) (j : Within G X b c) : Within G X a c :=
  ⟨h.1, j.2.1, h.2.2.trans j.2.2⟩

theorem Within.mono (h : Within G X a b) (hXY : X ⊆ Y) : Within G Y a b :=
  ⟨hXY h.1, hXY h.2.1,
    Relation.ReflTransGen.mono (fun _ _ h => ⟨hXY h.1, hXY h.2.1, h.2.2⟩) a b h.2.2⟩

theorem Within.induced_iff (ha : a ∈ X) (hb : b ∈ X) :
    Within G X a b ↔
      (G.induce (X : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · rintro ⟨_, _, hw⟩
    induction hw with
    | refl => exact .refl
    | tail _ he ih => exact (ih he.1 he.1).tail he.2.2
  · intro h
    refine ⟨ha, hb, ?_⟩
    exact Relation.ReflTransGen.lift Subtype.val
      (fun u v he => ⟨u.property, v.property, he⟩) _ _ h

/-- Connected means nonempty, including singleton vertex sets. -/
def Connected (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∃ a ∈ X, ∀ b ∈ X, Within G X a b

theorem Connected.from (h : Connected G X) (ha : a ∈ X) (hb : b ∈ X) :
    Within G X a b := by
  obtain ⟨p, _, hp⟩ := h
  exact (hp a ha).symm.trans (hp b hb)

theorem connected_iff_induced :
    Connected G X ↔ (G.induce (X : Set V)).Connected := by
  constructor
  · rintro ⟨a, ha, h⟩
    let : Nonempty (X : Set V) := ⟨⟨a, ha⟩⟩
    exact ⟨fun u v => (Within.induced_iff u.property v.property).mp
      ((h u.val u.property).symm.trans (h v.val v.property))⟩
  · intro h
    obtain ⟨a⟩ := h.nonempty
    exact ⟨a.val, a.property, fun b hb =>
      (Within.induced_iff a.property hb).mpr (h.preconnected a ⟨b, hb⟩)⟩

/-- An edge after orienting a bipartite graph from the complement of R into R. -/
def UpEdge (G : SimpleGraph V) (R : Finset V) (a b : V) : Prop :=
  G.Adj a b ∧ a ∉ R ∧ b ∈ R

def Upper (G : SimpleGraph V) (R X : Finset V) : Prop :=
  ∀ ⦃a b⦄, UpEdge G R a b → a ∈ X → b ∈ X

def Bipartition (G : SimpleGraph V) (R : Finset V) : Prop :=
  ∀ ⦃a b⦄, G.Adj a b → (a ∈ R ↔ b ∉ R)

def Independent (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ ⦃a b⦄, a ∈ X → b ∈ X → ¬G.Adj a b

variable [DecidableEq V]

theorem upper_flip_iff_independent {R I : Finset V} (hG : Bipartition G R) :
    Upper G R (I ∆ R) ↔ Independent G I := by
  constructor
  · intro h a b ha hb he
    by_cases hr : a ∈ R
    · have hbR := (hG he).mp hr
      have ht := h ⟨he.symm, hbR, hr⟩ (Finset.mem_symmDiff.mpr (Or.inl ⟨hb, hbR⟩))
      simp [Finset.mem_symmDiff, ha, hr] at ht
    · have hbR : b ∈ R := by
        by_contra hnb
        exact hr ((hG he).mpr hnb)
      have ht := h ⟨he, hr, hbR⟩ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hr⟩))
      simp [Finset.mem_symmDiff, hb, hbR] at ht
  · intro h a b he ha
    have haI : a ∈ I := by simpa [Finset.mem_symmDiff, he.2.1] using ha
    have hbI : b ∉ I := fun hb => h haI hb he.1
    simp [Finset.mem_symmDiff, he.2.2, hbI]

theorem flip_flip (P R : Finset V) : (P ∆ R) ∆ R = P := by
  exact symmDiff_symmDiff_cancel_right R P

theorem flip_difference (P Q R : Finset V) : (P ∆ R) ∆ (Q ∆ R) = P ∆ Q := by
  ext v
  by_cases h : v ∈ R <;> simp [Finset.mem_symmDiff, h, or_comm, and_comm]

def Move (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  Connected G (P ∆ Q)

theorem Move.symm {P Q : Finset V} (h : Move G P Q) : Move G Q P := by
  simpa only [Move, symmDiff_comm Q P] using h

theorem Move.ne {P Q : Finset V} (h : Move G P Q) : P ≠ Q := by
  rintro rfl
  obtain ⟨v, hv, _⟩ := h
  simp at hv

theorem flip_move_iff (P Q R : Finset V) : Move G (P ∆ R) (Q ∆ R) ↔ Move G P Q := by
  simp [Move, flip_difference]

theorem upper_union {R P Q : Finset V} (hP : Upper G R P) (hQ : Upper G R Q) :
    Upper G R (P ∪ Q) := by
  intro a b he ha
  exact Finset.mem_union.mpr ((Finset.mem_union.mp ha).imp (hP he) (hQ he))

theorem no_cross_edges {R P Q : Finset V} (hG : Bipartition G R)
    (hP : Upper G R P) (hQ : Upper G R Q)
    (ha : a ∈ P \ Q) (hb : b ∈ Q \ P) : ¬G.Adj a b := by
  intro h
  obtain ⟨haP, haQ⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbQ, hbP⟩ := Finset.mem_sdiff.mp hb
  by_cases haR : a ∈ R
  · exact haQ (hQ ⟨h.symm, (hG h).mp haR, haR⟩ hbQ)
  · have hbR : b ∈ R := by
      by_contra hn
      exact haR ((hG h).mpr hn)
    exact hbP (hP ⟨h, haR, hbR⟩ haP)

omit [DecidableEq V] in
theorem Within.stays {P : V → Prop} (h : Within G X a b) (ha : P a)
    (preserve : ∀ ⦃u v⦄, u ∈ X → v ∈ X → G.Adj u v → P u → P v) : P b := by
  obtain ⟨_, _, hw⟩ := h
  induction hw with
  | refl => exact ha
  | tail _ he ih => exact preserve he.1 he.2.1 he.2.2 (ih he.1)

theorem move_comparable {R P Q : Finset V} (hG : Bipartition G R)
    (hP : Upper G R P) (hQ : Upper G R Q)
    (h : Move G P Q) : P ⊆ Q ∨ Q ⊆ P := by
  by_contra hc
  obtain ⟨a, haP, haQ⟩ := Finset.not_subset.mp (fun h => hc (Or.inl h))
  obtain ⟨b, hbQ, hbP⟩ := Finset.not_subset.mp (fun h => hc (Or.inr h))
  have hw := h.from (Finset.mem_symmDiff.mpr (Or.inl ⟨haP, haQ⟩))
    (Finset.mem_symmDiff.mpr (Or.inr ⟨hbQ, hbP⟩))
  have hs := hw.stays (P := fun v => v ∈ P \ Q) (Finset.mem_sdiff.mpr ⟨haP, haQ⟩)
    (fun _ _ _ hv he hu =>
      (Finset.mem_symmDiff.mp hv).elim Finset.mem_sdiff.mpr
        (fun hv => (no_cross_edges hG hP hQ hu (Finset.mem_sdiff.mpr hv) he).elim))
  exact hbP (Finset.mem_sdiff.mp hs).1

end TwoMoveBipartite
