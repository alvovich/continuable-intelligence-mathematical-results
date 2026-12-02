import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-!
# Bounded reconfiguration of induced vertex covers

A bounded path allows a repeated state. Erasing repetitions gives the usual
paths of at most the indicated length.
-/

namespace VertexCoverKernel

open Finset

variable {V : Type*} [DecidableEq V]

/-- A cover of the graph induced on the specified vertex set. -/
def CoverOn (G : SimpleGraph V) (R X : Finset V) : Prop :=
  X ⊆ R ∧ ∀ ⦃a b⦄, a ∈ R → b ∈ R → G.Adj a b → a ∈ X ∨ b ∈ X

omit [DecidableEq V] in
theorem coverOn_iff_edges {G : SimpleGraph V} {R X : Finset V} :
    CoverOn G R X ↔ X ⊆ R ∧ ∀ ⦃a b⦄, a ∈ R → b ∈ R → G.Adj a b → a ∈ X ∨ b ∈ X :=
  Iff.rfl

/-- A cover of size at most the upper capacity. -/
def CapCover (G : SimpleGraph V) (R : Finset V) (k : ℕ) (X : Finset V) : Prop :=
  CoverOn G R X ∧ X.card ≤ k

/-- A cover of the prescribed size. -/
def FixedCover (G : SimpleGraph V) (R : Finset V) (k : ℕ) (X : Finset V) : Prop :=
  CoverOn G R X ∧ X.card = k

/-- Addition, removal, or equality. -/
def TAR (X Y : Finset V) : Prop :=
  (X ⊆ Y ∧ (Y \ X).card ≤ 1) ∨ (Y ⊆ X ∧ (X \ Y).card ≤ 1)

/-- One exchange or equality between covers of the same prescribed size. -/
def TJ (X Y : Finset V) : Prop :=
  (Y \ X).card ≤ 1 ∧ (X \ Y).card ≤ 1

/-- A path of at most the given length, allowing stuttering. -/
inductive Within {A : Type*} (Legal : A → Prop) (Step : A → A → Prop) :
    ℕ → A → A → Prop
  | refl (n : ℕ) {x : A} : Legal x → Within Legal Step n x x
  | snoc {n : ℕ} {x y z : A} : Within Legal Step n x y → Legal z → Step y z →
      Within Legal Step (n + 1) x z

theorem Within.last {A : Type*} {Legal : A → Prop} {Step : A → A → Prop}
    {n : ℕ} {x y : A} (h : Within Legal Step n x y) : Legal y := by
  cases h with
  | refl _ hx => exact hx
  | snoc _ hy _ => exact hy

theorem Within.map {A B : Type*} {LegalA : A → Prop} {StepA : A → A → Prop}
    {LegalB : B → Prop} {StepB : B → B → Prop} {n : ℕ} {x y : A}
    (h : Within LegalA StepA n x y) (f : A → B)
    (hLegal : ∀ {a}, LegalA a → LegalB (f a))
    (hStep : ∀ {a b}, LegalA a → LegalA b → StepA a b → StepB (f a) (f b)) :
    Within LegalB StepB n (f x) (f y) := by
  induction h with
  | refl n hx => exact .refl n (hLegal hx)
  | snoc h hz hyz ih => exact .snoc ih (hLegal hz) (hStep h.last hz hyz)

omit [DecidableEq V] in
theorem CoverOn.mono {G : SimpleGraph V} {R X Y : Finset V}
    (hx : CoverOn G R X) (hxy : X ⊆ Y) (hy : Y ⊆ R) : CoverOn G R Y := by
  refine ⟨hy, ?_⟩
  intro a b ha hb hab
  exact (hx.2 ha hb hab).imp (fun h => hxy h) (fun h => hxy h)

theorem CoverOn.inter {G : SimpleGraph V} {R X U : Finset V}
    (h : CoverOn G R X) (hUR : U ⊆ R) : CoverOn G U (X ∩ U) := by
  refine ⟨inter_subset_right, ?_⟩
  intro a b ha hb hab
  exact (h.2 (hUR ha) (hUR hb) hab).imp (fun hx => mem_inter.mpr ⟨hx, ha⟩)
    (fun hx => mem_inter.mpr ⟨hx, hb⟩)

theorem TAR.inter {X Y : Finset V} (h : TAR X Y) (R : Finset V) :
    TAR (X ∩ R) (Y ∩ R) := by
  have project (A B : Finset V) (hAB : A ⊆ B) (hcard : (B \ A).card ≤ 1) :
      A ∩ R ⊆ B ∩ R ∧ ((B ∩ R) \ (A ∩ R)).card ≤ 1 := by
    refine ⟨inter_subset_inter hAB (Subset.refl _), (card_le_card ?_).trans hcard⟩
    intro v hv
    simp only [mem_sdiff, mem_inter, not_and] at hv ⊢
    exact ⟨hv.1.1, fun hA => hv.2 hA hv.1.2⟩
  exact h.imp (fun hXY => project X Y hXY.1 hXY.2) (fun hYX => project Y X hYX.1 hYX.2)

theorem TJ.inter {X Y : Finset V} (h : TJ X Y) (R : Finset V) :
    TJ (X ∩ R) (Y ∩ R) := by
  have project (A B : Finset V) (hcard : (B \ A).card ≤ 1) :
      ((B ∩ R) \ (A ∩ R)).card ≤ 1 := by
    apply (card_le_card ?_).trans hcard
    intro v hv
    simp only [mem_sdiff, mem_inter, not_and] at hv ⊢
    exact ⟨hv.1.1, fun hA => hv.2 hA hv.1.2⟩
  exact ⟨project X Y h.1, project Y X h.2⟩

theorem TAR.union {X Y : Finset V} (h : TAR X Y) (H : Finset V) :
    TAR (X ∪ H) (Y ∪ H) := by
  have lift (A B : Finset V) (hAB : A ⊆ B) (hcard : (B \ A).card ≤ 1) :
      A ∪ H ⊆ B ∪ H ∧ ((B ∪ H) \ (A ∪ H)).card ≤ 1 := by
    refine ⟨union_subset_union hAB (Subset.refl _), (card_le_card ?_).trans hcard⟩
    intro v hv
    simp only [mem_sdiff, mem_union, not_or] at hv ⊢
    exact ⟨hv.1.resolve_right hv.2.2, hv.2.1⟩
  exact h.imp (fun hXY => lift X Y hXY.1 hXY.2) (fun hYX => lift Y X hYX.1 hYX.2)

theorem TJ.union {X Y : Finset V} (h : TJ X Y) (H : Finset V) :
    TJ (X ∪ H) (Y ∪ H) := by
  have lift (A B : Finset V) (hcard : (B \ A).card ≤ 1) :
      ((B ∪ H) \ (A ∪ H)).card ≤ 1 := by
    apply (card_le_card ?_).trans hcard
    intro v hv
    simp only [mem_sdiff, mem_union, not_or] at hv ⊢
    exact ⟨hv.1.resolve_right hv.2.2, hv.2.1⟩
  exact ⟨lift X Y h.1, lift Y X h.2⟩

/-- Track a smaller state inside a padded state of fixed size. -/
theorem pad_jump {G : SimpleGraph V} {R P Q A : Finset V} {k : ℕ}
    (hPA : P ⊆ A) (hA : FixedCover G R k A) (hQ : CapCover G R k Q)
    (hPQ : TJ P Q) : ∃ B, Q ⊆ B ∧ FixedCover G R k B ∧ TJ A B := by
  classical
  by_cases hQA : Q ⊆ A
  · exact ⟨A, hQA, hA, by simp [TJ]⟩
  · obtain ⟨x, hxQ, hxA⟩ := not_subset.mp hQA
    have hx : x ∈ Q \ A := mem_sdiff.mpr ⟨hxQ, hxA⟩
    have hsub : Q \ A ⊆ Q \ P := by
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun hp => (mem_sdiff.mp hv).2 (hPA hp)⟩
    have hsingle : Q \ A = {x} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      simpa using (card_le_card hsub).trans hPQ.1
    have hAQ : ¬ A ⊆ Q := by
      intro h
      exact hQA (eq_of_subset_of_card_le h (hQ.2.trans_eq hA.2.symm)).ge
    obtain ⟨y, hyA, hyQ⟩ := not_subset.mp hAQ
    let B := insert x (A.erase y)
    have hQsub : Q ⊆ B := by
      intro v hv
      by_cases hvA : v ∈ A
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hyQ (h ▸ hv), hvA⟩)
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hsingle ▸ mem_sdiff.mpr ⟨hv, hvA⟩)))
    have hBsub : B ⊆ R := insert_subset_iff.mpr
      ⟨hQ.1.1 hxQ, (erase_subset y A).trans hA.1.1⟩
    have hBcard : B.card = k := by
      dsimp [B]
      rw [card_insert_of_notMem (fun h => hxA (mem_of_mem_erase h)), card_erase_of_mem hyA]
      have := card_pos.mpr ⟨y, hyA⟩
      have ha := hA.2
      omega
    have hAdd : B \ A ⊆ {x} := by
      intro v hv
      rcases mem_insert.mp (mem_sdiff.mp hv).1 with rfl | hm
      · exact mem_singleton_self _
      · exact False.elim ((mem_sdiff.mp hv).2 (mem_of_mem_erase hm))
    have hDel : A \ B ⊆ {y} := by
      intro v hv
      by_contra hn
      exact (mem_sdiff.mp hv).2 (mem_insert_of_mem
        (mem_erase.mpr ⟨fun h => hn (mem_singleton.mpr h), (mem_sdiff.mp hv).1⟩))
    exact ⟨B, hQsub, ⟨hQ.1.mono hQsub hBsub, hBcard⟩,
      ⟨by simpa using card_le_card hAdd, by simpa using card_le_card hDel⟩⟩

end VertexCoverKernel
