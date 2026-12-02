import ArborescenceDistances.Quotient
import ArborescenceDistances.ActualSCC

/-! # Finite backward breadth search for exact exchange distances -/

namespace ArborescenceDistances

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Add all predecessors of known vertices, preserving the current frontier. -/
def reachStep (edge : X → X → Bool) (F : Finset X) : Finset X :=
  F ∪ (univ.filter fun s => (F.filter fun t => edge s t = true).Nonempty)

theorem mem_reachStep {edge : X → X → Bool} {F : Finset X} {s : X} :
    s ∈ reachStep edge F ↔ s ∈ F ∨ ∃ u ∈ F, edge s u = true := by
  simp [reachStep, Finset.Nonempty]

/-- Cumulative backward breadth layers, starting at the designated target. -/
def reachLayer (edge : X → X → Bool) (t : X) : ℕ → Finset X :=
  Nat.rec {t} (fun _ reach => reachStep edge reach)

@[simp] theorem reachLayer_zero (edge : X → X → Bool) (t : X) :
    reachLayer edge t 0 = {t} := rfl

@[simp] theorem reachLayer_succ (edge : X → X → Bool) (t : X) (n : ℕ) :
    reachLayer edge t (n + 1) = reachStep edge (reachLayer edge t n) := rfl

theorem reachLayer_mono (edge : X → X → Bool) (t : X) :
    Monotone (reachLayer edge t) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [reachLayer_succ]
  exact subset_union_left

theorem mem_reachLayer {edge : X → X → Bool} {t s : X} (n : ℕ) :
    s ∈ reachLayer edge t n ↔ Within (fun x y => edge x y = true) n s t := by
  induction n generalizing s with
  | zero =>
    rw [reachLayer_zero, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, le_rfl, Walk.refl _⟩
    · rintro ⟨m, hm, hw⟩
      cases hw with
      | nil _ => rfl
      | cons h _ =>
        have he := h.1
        omega
  | succ n ih =>
    rw [reachLayer_succ, mem_reachStep]
    constructor
    · rintro (hs | ⟨u, hu, hsu⟩)
      · obtain ⟨m, hm, hw⟩ := (ih (s := s)).mp hs
        exact ⟨m, hm.trans (Nat.le_succ _), hw⟩
      · obtain ⟨m, hm, hw⟩ := (ih (s := u)).mp hu
        refine ⟨m + 1, Nat.add_le_add_right hm 1, ?_⟩
        simpa only [Nat.add_comm] using
          (TokenSlidingDistances.Walk.cons ⟨(rfl : 1 = 1), hsu⟩ hw)
    · rintro ⟨m, hm, hw⟩
      cases hw with
      | nil _ => exact Or.inl ((ih (s := t)).mpr ⟨0, Nat.zero_le _, Walk.refl _⟩)
      | @cons a b x u z h w =>
        rcases h with ⟨rfl, h⟩
        exact Or.inr ⟨u, (ih (s := u)).mpr ⟨b, by omega, w⟩, h⟩

private theorem reachLayer_const_after (edge : X → X → Bool) (t : X) {m : ℕ}
    (h : reachLayer edge t m = reachLayer edge t (m + 1)) (r : ℕ) :
    reachLayer edge t (m + r) = reachLayer edge t m := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.add_succ, reachLayer_succ, ih, ← reachLayer_succ, ← h]

private theorem reachLayer_fixed (edge : X → X → Bool) (t : X) :
    ∃ m ≤ Fintype.card X, reachLayer edge t m = reachLayer edge t (m + 1) := by
  by_contra! notfixed
  have hcard (n : ℕ) (hn : n ≤ Fintype.card X + 1) :
      n + 1 ≤ (reachLayer edge t n).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hne := notfixed n (by omega)
      have hsub := reachLayer_mono edge t (Nat.le_succ n)
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have hprev := ih (by omega)
      exact Nat.succ_le_of_lt (hprev.trans_lt hlt)
  have hb := hcard (Fintype.card X) (Nat.le_succ _)
  have hc := card_le_univ (reachLayer edge t (Fintype.card X))
  omega

/-- The finite search horizon contains every reachable start. -/
theorem mem_last_reachLayer {edge : X → X → Bool} {t s : X} :
    s ∈ reachLayer edge t (Fintype.card X) ↔ ∃ n, Walk (fun x y => edge x y = true) n s t := by
  constructor
  · intro hs
    obtain ⟨n, _, hn⟩ := (mem_reachLayer _).mp hs
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    have hs := (mem_reachLayer n).mpr ⟨n, le_rfl, hn⟩
    by_cases h : n ≤ Fintype.card X
    · exact reachLayer_mono edge t h hs
    obtain ⟨m, hm, hf⟩ := reachLayer_fixed edge t
    have en := reachLayer_const_after edge t hf (n - m)
    have ec := reachLayer_const_after edge t hf (Fintype.card X - m)
    rw [Nat.add_sub_of_le (by omega)] at en
    rw [Nat.add_sub_of_le hm] at ec
    exact (en.trans ec.symm) ▸ hs

/-- Return the first successful backward layer, or failure if the target is unreachable. -/
def firstReach (edge : X → X → Bool) (s t : X) : Option ℕ :=
  (List.range' 0 (Fintype.card X + 1)).find? fun n => decide (s ∈ reachLayer edge t n)

theorem firstReach_eq_some {edge : X → X → Bool} {s t : X} {n : ℕ} :
    firstReach edge s t = some n ↔ Shortest (fun x y => edge x y = true) n s t := by
  have lookup : firstReach edge s t = some n ↔
      s ∈ reachLayer edge t n ∧ n < Fintype.card X + 1 ∧
        ∀ j < n, s ∉ reachLayer edge t j := by
    simp [firstReach]
  rw [lookup]
  constructor
  · rintro ⟨hw, _, hmin⟩
    obtain ⟨d, hd, hp⟩ := (mem_reachLayer n).mp hw
    have hdn : d = n := by
      by_contra hne
      exact hmin d (lt_of_le_of_ne hd hne) ((mem_reachLayer d).mpr ⟨d, le_rfl, hp⟩)
    subst d
    refine ⟨hp, fun j hj => ?_⟩
    by_contra! h
    exact hmin j h ((mem_reachLayer j).mpr ⟨j, le_rfl, hj⟩)
  · intro hs
    have hlo := mem_last_reachLayer.mpr ⟨n, hs.1⟩
    obtain ⟨d, hd, hpd⟩ := (mem_reachLayer _).mp hlo
    refine ⟨(mem_reachLayer n).mpr ⟨n, le_rfl, hs.1⟩, by have := hs.2 _ hpd; omega, ?_⟩
    rintro j hj hc
    obtain ⟨d', hd', hp'⟩ := (mem_reachLayer j).mp hc
    exact (not_le_of_gt (hd'.trans_lt hj)) (hs.2 _ hp')

theorem firstReach_eq_none {edge : X → X → Bool} {s t : X} :
    firstReach edge s t = none ↔ ¬ ∃ n, Walk (fun x y => edge x y = true) n s t := by
  rw [← mem_last_reachLayer]
  rw [firstReach, List.find?_eq_none]
  constructor
  · intro h hs
    exact h _ (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩) (decide_eq_true hs)
  · intro h n hn hs
    have hlt := (List.mem_range'_1.mp hn).2
    exact h (reachLayer_mono edge t (by omega) (of_decide_eq_true hs))

theorem firstReach_eq_natDistance (edge : X → X → Bool) (s t : X) :
    (match firstReach edge s t with | none => ⊤ | some n => (n : ℕ∞)) =
      routeDistance (fun x y => edge x y = true) s t := by
  cases h : firstReach edge s t with
  | none => exact (routeDistance_eq_top_iff.mpr (firstReach_eq_none.mp h)).symm
  | some n => exact (routeDistance_eq_natCast (firstReach_eq_some.mp h)).symm

end ArborescenceDistances
