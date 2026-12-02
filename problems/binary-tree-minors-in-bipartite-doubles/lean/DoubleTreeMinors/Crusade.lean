import DoubleTreeMinors.Layout

/-! # Submodular exchange on finite vertex chains -/

namespace DoubleTreeMinors

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
@[simp] theorem mem_oppositeNeighbors (G : SimpleGraph V) (S : Finset V) (v : V) :
    v ∈ oppositeNeighbors G S ↔ ∃ u ∈ S, (double G).Adj (u, false) (v, true) := by
  simp [oppositeNeighbors]

omit [DecidableEq V] in
theorem oppositeNeighbors_mono (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) :
    oppositeNeighbors G S ⊆ oppositeNeighbors G T := by
  intro v hv
  obtain ⟨u, hu, e⟩ := (mem_oppositeNeighbors G S v).mp hv
  exact (mem_oppositeNeighbors G T v).mpr ⟨u, h hu, e⟩

/-- Counting closed neighborhoods and subtracting the modular cardinal term. -/
theorem boundary_submodular (G : SimpleGraph V) (S T : Finset V) :
    (boundary G (S ∩ T)).card + (boundary G (S ∪ T)).card ≤
      (boundary G S).card + (boundary G T).card := by
  have hUnion : oppositeNeighbors G (S ∪ T) = oppositeNeighbors G S ∪ oppositeNeighbors G T := by
    ext v
    simp only [mem_oppositeNeighbors, mem_union]
    aesop
  have hInter : oppositeNeighbors G (S ∩ T) ⊆ oppositeNeighbors G S ∩ oppositeNeighbors G T :=
    subset_inter (oppositeNeighbors_mono G inter_subset_left)
      (oppositeNeighbors_mono G inter_subset_right)
  have h₁ := card_le_card hInter
  have h₂ := card_union_add_card_inter (oppositeNeighbors G S) (oppositeNeighbors G T)
  have h₃ := card_union_add_card_inter S T
  rw [← hUnion] at h₂
  simp only [oppositeNeighbors_card] at h₁ h₂
  omega

namespace Crusade

variable {α : Type*} [DecidableEq α]

/-- Each state introduces at most one new element. Any number may be dropped. -/
def Step (f : Finset α → ℕ) (w : ℕ) (A B : Finset α) : Prop :=
  (B \ A).card ≤ 1 ∧ f B ≤ w

/-- A path retaining its states after the specified initial state. -/
inductive Trail (r : α → α → Prop) : α → List α → α → Prop
  | done (a : α) : Trail r a [] a
  | next {a b c : α} {tail : List α} :
      r a b → Trail r b tail c → Trail r a (b :: tail) c

omit [DecidableEq α] in
theorem Trail.toReflTransGen {r : α → α → Prop} {A B : α} {l : List α}
    (h : Trail r A l B) : Relation.ReflTransGen r A B := by
  induction h with
  | done _ => exact .refl
  | next e _ ih => exact ih.head e

omit [DecidableEq α] in
theorem Trail.ofReflTransGen {r : α → α → Prop} {A B : α}
    (h : Relation.ReflTransGen r A B) : ∃ l, Trail r A l B := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .done _⟩
  | head r _ ih =>
    obtain ⟨l, trail⟩ := ih
    exact ⟨_ :: l, .next r trail⟩

private def cost (f : Finset α → ℕ) (l : List (Finset α)) : ℕ :=
  (l.map fun S => f S + 1).sum

private def mass (l : List (Finset α)) : ℕ := (l.map Finset.card).sum

private def Optimal (f : Finset α → ℕ) (w : ℕ)
    (A : Finset α) (l : List (Finset α)) (Z : Finset α) : Prop :=
  ∀ l', Trail (Step f w) A l' Z →
    cost f l ≤ cost f l' ∧ (cost f l = cost f l' → mass l ≤ mass l')

private theorem optimal_exists {f : Finset α → ℕ} {w : ℕ} {A Z : Finset α}
    (h : ∃ l, Trail (Step f w) A l Z) :
    ∃ l, Trail (Step f w) A l Z ∧ Optimal f w A l Z := by
  classical
  let hasCost (n : ℕ) : Prop := ∃ l, Trail (Step f w) A l Z ∧ cost f l = n
  have existsCost : ∃ n, hasCost n := by
    obtain ⟨l, p⟩ := h
    exact ⟨cost f l, l, p, rfl⟩
  let hasMass (n : ℕ) : Prop :=
    ∃ l, Trail (Step f w) A l Z ∧ cost f l = Nat.find existsCost ∧ mass l = n
  have existsMass : ∃ n, hasMass n := by
    obtain ⟨l, p, hcl⟩ := Nat.find_spec existsCost
    exact ⟨mass l, l, p, hcl, rfl⟩
  obtain ⟨l, p, hcl, hml⟩ := Nat.find_spec existsMass
  refine ⟨l, p, fun l' p' => ⟨?_, ?_⟩⟩
  · rw [hcl]
    exact Nat.find_min' existsCost ⟨l', p', rfl⟩
  · intro he
    rw [hml]
    exact Nat.find_min' existsMass ⟨l', p', he.symm.trans hcl, rfl⟩

private theorem optimal_tail {f : Finset α → ℕ} {w : ℕ} {A B Z : Finset α}
    {l : List (Finset α)} (e : Step f w A B)
    (h : Optimal f w A (B :: l) Z) : Optimal f w B l Z := by
  intro l' p'
  have hh := h (B :: l') (.next e p')
  simp only [cost, mass, List.map_cons, List.sum_cons] at hh
  constructor
  · have := hh.1
    unfold cost
    omega
  · intro he
    have hh' := hh.2 (by simpa [cost] using congrArg (fun n => f B + 1 + n) he)
    unfold mass
    omega

private theorem sdiff_antitone {A B C : Finset α} (h : A ⊆ B) :
    (C \ B).card ≤ (C \ A).card :=
  card_le_card (fun _ hx =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun ha => (mem_sdiff.mp hx).2 (h ha)⟩)

private theorem first_diff_pos {f : Finset α → ℕ} {w : ℕ} {A B Z : Finset α}
    {l : List (Finset α)} (p : Trail (Step f w) B l Z) (hAZ : A ⊆ Z)
    (h : Optimal f w A (B :: l) Z) : 0 < (B \ A).card := by
  by_contra! hzero
  have sub : B ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hzero))
  have hp : Trail (Step f w) A l Z := by
    cases p with
    | done =>
      have eq : A = B := subset_antisymm hAZ sub
      rw [eq]
      exact .done _
    | next e tail => exact .next ⟨(sdiff_antitone sub).trans e.1, e.2⟩ tail
  have hh := (h l hp).1
  simp only [cost, List.map_cons, List.sum_cons] at hh
  omega

private theorem union_sdiff_left (A B : Finset α) : (A ∪ B) \ A = B \ A := by
  ext x
  simp only [mem_sdiff, mem_union]
  tauto

private theorem sdiff_inter_right (A B : Finset α) : B \ (A ∩ B) = B \ A := by
  ext x
  simp only [mem_sdiff, mem_inter]
  tauto

private theorem middle_subset {f : Finset α → ℕ} {w : ℕ} {A B C Z : Finset α}
    {l : List (Finset α)} (submod : ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y)
    (e : Step f w A B) (e' : Step f w B C) (p : Trail (Step f w) C l Z) (hBZ : B ⊆ Z)
    (h : Optimal f w A (B :: C :: l) Z) : B ⊆ C := by
  have hUnion : f C ≤ f (B ∪ C) := by
    by_contra! less
    have hp : Trail (Step f w) (B ∪ C) l Z := by
      cases p with
      | done =>
        rw [union_eq_right.mpr hBZ]
        exact .done _
      | next e'' tail =>
        exact .next ⟨(sdiff_antitone subset_union_right).trans e''.1, e''.2⟩ tail
    have eUnion : Step f w B (B ∪ C) := ⟨by simpa only [union_sdiff_left] using e'.1,
      less.le.trans e'.2⟩
    have hh := (h (B :: (B ∪ C) :: l) (.next e (.next eUnion hp))).1
    simp only [cost, List.map_cons, List.sum_cons] at hh
    omega
  have hInter : f (B ∩ C) ≤ f B := by have := submod B C; omega
  have eInter : Step f w A (B ∩ C) :=
    ⟨(card_le_card (sdiff_subset_sdiff_left A inter_subset_left)).trans e.1, hInter.trans e.2⟩
  have eTo : Step f w (B ∩ C) C := ⟨by simpa only [sdiff_inter_right] using e'.1, e'.2⟩
  have hh := h ((B ∩ C) :: C :: l) (.next eInter (.next eTo p))
  simp only [cost, mass, List.map_cons, List.sum_cons] at hh
  have hCost := hh.1
  have hMass := hh.2 (by omega)
  have hEq : B ∩ C = B := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact inter_eq_left.mp hEq

/-- Exact one-element growth after submodular uncrossing. -/
def Growing (f : Finset α → ℕ) (w : ℕ) (A B : Finset α) : Prop :=
  A ⊆ B ∧ (B \ A).card = 1 ∧ f B ≤ w

private theorem optimal_growing_after_first
    {f : Finset α → ℕ} {w : ℕ} {A B Z : Finset α} {l : List (Finset α)}
    (submod : ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y)
    (p : Trail (Step f w) B l Z) (e : Step f w A B)
    (top : ∀ X, X ⊆ Z) (h : Optimal f w A (B :: l) Z) : Trail (Growing f w) B l Z := by
  induction p generalizing A with
  | done _ => exact .done _
  | @next B C _ l e' p ih =>
    have ht := optimal_tail e h
    have hsub := middle_subset submod e e' p (top _) h
    have hp := first_diff_pos p (top _) ht
    exact .next ⟨hsub, Nat.le_antisymm e'.1 hp, e'.2⟩ (ih e' top ht)

private theorem make_growing {f : Finset α → ℕ} {w : ℕ} {A Z : Finset α}
    {l : List (Finset α)} (submod : ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y)
    (p : Trail (Step f w) A l Z) (empty : A = ∅) (top : ∀ X, X ⊆ Z)
    (optimal : Optimal f w A l Z) : Trail (Growing f w) A l Z := by
  cases p with
  | done _ => exact .done _
  | @next _ B _ l e tail =>
    have hsub : A ⊆ B := empty ▸ empty_subset B
    exact .next ⟨hsub, Nat.le_antisymm e.1 (first_diff_pos tail (top _) optimal), e.2⟩
      (optimal_growing_after_first submod tail e top optimal)

/-- Submodular exchange promotes any bounded crusade to a bounded increasing chain. -/
theorem growing_of_crusade [Fintype α] {f : Finset α → ℕ} {w : ℕ}
    (submod : ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y)
    (p : Relation.ReflTransGen (Step f w) ∅ univ) :
    ∃ l, Trail (Growing f w) ∅ l univ := by
  obtain ⟨l, trail, optimal⟩ := optimal_exists (Trail.ofReflTransGen p)
  exact ⟨l, make_growing submod trail rfl (fun _ => subset_univ _) optimal⟩

end Crusade
end DoubleTreeMinors
