import ArborescenceDistances.AugmentFlow

/-! # Exact minimum-cut queries by constructive unit augmentation -/

namespace ArborescenceDistances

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

/-- The threshold test for a single original source-to-target minimum cut. -/
def minimumCutAtLeast (S : Finset A) (p q : V) (k : ℕ) : Bool :=
  (augmentRounds tail head S p q k ∅).isSome

theorem minimumCutAtLeast_correct (S : Finset A) (p q : V) (k : ℕ) :
    minimumCutAtLeast tail head S p q k = true ↔
      ∀ X : Finset V, p ∉ X → q ∈ X → k ≤ (enteringArcs tail head S X).card := by
  rw [minimumCutAtLeast, Option.isSome_iff_exists]
  constructor
  · rintro ⟨W, hW⟩ X hp hq
    simpa only [Nat.zero_add] using
      unitFlow_le_cut tail head (augmentRounds_sound tail head
        (unitFlow_empty tail head S p q) hW) hp hq
  · intro h
    apply augmentRounds_complete tail head (unitFlow_empty tail head S p q)
    simpa only [Nat.zero_add] using h

/-- Each minimum-cut query performs at most as many augmentations as explicit identifiers. -/
def minimumCutAtLeastBounded (S : Finset A) (p q : V) (k : ℕ) : Bool :=
  if p = q then true
  else if k ≤ S.card then minimumCutAtLeast tail head S p q k
  else false

theorem minimumCutAtLeastBounded_correct (S : Finset A) (p q : V) (k : ℕ) :
    minimumCutAtLeastBounded tail head S p q k = true ↔
      ∀ X : Finset V, p ∉ X → q ∈ X → k ≤ (enteringArcs tail head S X).card := by
  by_cases e : p = q
  · subst q
    simp only [minimumCutAtLeastBounded, ite_true, true_iff]
    exact fun _ h1 h2 => (h1 h2).elim
  · by_cases hk : k ≤ S.card
    · rw [minimumCutAtLeastBounded, if_neg e, if_pos hk, minimumCutAtLeast_correct]
    · simp only [minimumCutAtLeastBounded, if_neg e, if_neg hk, Bool.false_eq_true, false_iff]
      intro h
      have hTooLarge := h {q} (by simpa only [mem_singleton] using e) (mem_singleton_self _)
      exact hk (hTooLarge.trans (card_le_card (filter_subset _ _)))

/-- Rooted feasibility with a thresholded directed minimum cut for each nonroot. -/
def rootedAcceptPoly (S : Finset A) (r : V) (k : ℕ) : Bool :=
  decide (∀ v, headCard head S v = if v = r then 0 else k) &&
    decide (∀ v, v ≠ r → minimumCutAtLeastBounded tail head S r v k = true)

theorem rootedAcceptPoly_correct (S : Finset A) (r : V) (k : ℕ) :
    rootedAcceptPoly tail head S r k = true ↔ InputFeasible tail head k (some r) S := by
  rw [inputFeasible_fixed_iff_constraints]
  simp only [rootedAcceptPoly, Bool.and_eq_true, decide_eq_true_eq,
    minimumCutAtLeastBounded_correct]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · rintro h X ⟨v, hv⟩ hr
    exact h v (fun eq => hr (eq ▸ hv)) X hr hv
  · intro h v _ X hr hv
    exact h X ⟨v, hv⟩ hr

end ArborescenceDistances
