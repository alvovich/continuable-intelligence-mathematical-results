import ResidualFlow.AugmentFlow

/-! # Flow across a cut -/

namespace ResidualFlow

open Finset

variable {A V : Type*} [LinearOrder A] [LinearOrder V] [DecidableEq V] [Fintype V]
variable (tail head : A → V)

omit [LinearOrder A] [LinearOrder V] [Fintype V] in
/-- The capacity of any cut separating the two terminals bounds the flow value. -/
theorem unitFlow_le_cut {S U : Finset A} {p q : V} {n : ℕ}
    (flow : UnitFlow tail head S U p q n) {X : Finset V} (hp : p ∉ X) (hq : q ∈ X) :
    n ≤ (enteringArcs tail head S X).card := by
  have eq := flow.2 X
  simp only [cutBalance, cutBit, if_pos hq, if_neg hp, sub_zero, mul_one] at eq
  have hle : (enteringArcs tail head U X).card ≤ (enteringArcs tail head S X).card := by
    apply card_le_card
    intro a ha
    obtain ⟨hu, hx, hy⟩ := (mem_enteringArcs _ _).mp ha
    exact (mem_enteringArcs _ _).mpr ⟨flow.1 hu, hx, hy⟩
  omega

omit [LinearOrder V] [Fintype V] in
private theorem cut_of_noResidualPath [Finite V] {S U : Finset A} {p q : V} {n : ℕ}
    (flow : UnitFlow tail head S U p q n)
    (noPath : ¬ ∃ j, Walk (fun x y => residualEdge tail head S U x y = true) j p q) :
    ∃ X : Finset V, p ∉ X ∧ q ∈ X ∧ (enteringArcs tail head S X).card = n := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let edge := residualEdge tail head S U
  let F : Finset V := univ.filter (fun v => p ∈ reachLayer edge v (Fintype.card V))
  let X := univ \ F
  have memF (v : V) : v ∈ F ↔ ∃ j, Walk (fun x y => edge x y = true) j p v := by
    simp only [F, mem_filter, mem_univ, true_and, mem_last_reachLayer]
  have hp : p ∉ X := by
    intro hm
    exact (mem_sdiff.mp hm).2 ((memF p).mpr ⟨0, Walk.refl _⟩)
  have hq : q ∈ X := mem_sdiff.mpr ⟨mem_univ _, fun h => noPath ((memF q).mp h)⟩
  have no_cross {x y : V} (hx : x ∉ X) (hy : y ∈ X) : edge x y ≠ true := by
    have hxF : x ∈ F := by
      by_contra hn
      exact hx (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
    intro he
    obtain ⟨j, hj⟩ := (memF x).mp hxF
    exact (mem_sdiff.mp hy).2 ((memF y).mpr ⟨j + 1, hj.snoc he⟩)
  have all_entries_used :
      enteringArcs tail head S X = enteringArcs tail head U X := by
    ext a
    simp only [mem_enteringArcs]
    constructor
    · rintro ⟨ha, hin, hout⟩
      refine ⟨?_, hin, hout⟩
      by_contra hu
      apply no_cross hout hin
      exact (residualEdge_correct tail head).mpr
        ⟨a, ha, by simp only [residualPredicate, if_neg hu, and_self]⟩
    · exact fun ⟨ha, h, t⟩ => ⟨flow.1 ha, h, t⟩
  have no_exit : enteringArcs head tail U X = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hu, hin, hout⟩ := (mem_enteringArcs _ _).mp ha
    apply no_cross hout hin
    exact (residualEdge_correct tail head).mpr
      ⟨a, flow.1 hu, by simp only [residualPredicate, if_pos hu, and_self]⟩
  have hb := flow.2 X
  simp only [cutBalance, no_exit, card_empty, Nat.cast_zero, sub_zero, cutBit,
    if_pos hq, if_neg hp, mul_one] at hb
  exact ⟨X, hp, hq, by rw [all_entries_used]; omega⟩

/-- Apply one residual augmentation per unit of the requested threshold. -/
def augmentRounds (S : Finset A) (p q : V) :
    ℕ → Finset A → Option (Finset A) :=
  Nat.rec some fun _ rec U => (augmentOnce tail head S U p q).bind rec

theorem augmentRounds_succ (S : Finset A) (p q : V) (n : ℕ) (U : Finset A) :
    augmentRounds tail head S p q (n + 1) U =
      (augmentOnce tail head S U p q).bind (augmentRounds tail head S p q n) := rfl

theorem augmentRounds_sound {S U W : Finset A} {p q : V} {n count : ℕ}
    (flow : UnitFlow tail head S U p q n)
    (run : augmentRounds tail head S p q count U = some W) :
    UnitFlow tail head S W p q (n + count) := by
  induction count generalizing n U with
  | zero =>
    obtain rfl := Option.some.inj run
    simpa only [Nat.add_zero] using flow
  | succ count ih =>
    obtain ⟨W', hW', h⟩ := Option.bind_eq_some_iff.mp run
    have ans := ih (augmentOnce_sound tail head flow hW') h
    rw [show n + (count + 1) = (n + 1) + count by omega]
    exact ans

theorem augmentRounds_complete {S U : Finset A} {p q : V} {n count : ℕ}
    (flow : UnitFlow tail head S U p q n)
    (cuts : ∀ X : Finset V, p ∉ X → q ∈ X → n + count ≤ (enteringArcs tail head S X).card) :
    ∃ W, augmentRounds tail head S p q count U = some W := by
  induction count generalizing n U with
  | zero => exact ⟨U, rfl⟩
  | succ count ih =>
    have hasPath : ∃ j, Walk (fun x y => residualEdge tail head S U x y = true) j p q := by
      by_contra hn
      obtain ⟨X, hp, hq, hx⟩ := cut_of_noResidualPath tail head flow hn
      have impossible := cuts X hp hq
      omega
    obtain ⟨U', hu, flow'⟩ := augmentOnce_complete tail head flow hasPath
    obtain ⟨W, hW⟩ := ih flow' (fun X hp hq => by
      have hh := cuts X hp hq
      omega)
    exact ⟨W, by simp only [augmentRounds_succ, hu, Option.bind_some, hW]⟩

end ResidualFlow
