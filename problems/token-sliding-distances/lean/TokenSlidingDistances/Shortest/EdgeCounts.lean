import TokenSlidingDistances.Sweeps
import Mathlib.Tactic

open scoped List

namespace TokenSlidingDistances

/-- The crossings of a fixed cut, with the head's start and finish sides.
The right side and its incoming direction are represented by true. -/
inductive EdgeWord : Bool → List Bool → Bool → Prop
  | nil (p : Bool) : EdgeWord p [] p
  | up {w : List Bool} {t : Bool} : EdgeWord true w t → EdgeWord false (true :: w) t
  | down {w : List Bool} {t : Bool} : EdgeWord false w t → EdgeWord true (false :: w) t

theorem edgeWord_balance {p t : Bool} {w : List Bool} (h : EdgeWord p w t) :
    w.count true + p.toNat = w.count false + t.toNat := by
  induction h with
  | nil => simp
  | up _ ih => simp at ih ⊢; omega
  | down _ ih => simp at ih ⊢; omega

theorem edgeWord_length {p t : Bool} {w : List Bool} (h : EdgeWord p w t) :
    w.length = w.count true + w.count false := by
  induction h with
  | nil => simp
  | up _ ih => simp; omega
  | down _ ih => simp; omega

theorem at_least_one_down {w : List Bool} (h : false ∈ w) : 1 ≤ w.count false :=
  List.count_pos_iff.mpr h

theorem two_down_interior {w : List Bool} (h : [false, true, false] <+ w) :
    2 ≤ w.count false := by
  rw [List.count_eq_countP]
  exact List.Sublist.countP_le (p := (· == false)) h

theorem two_down_right_endpoint {w : List Bool} {t : Bool}
    (hword : EdgeWord true w t) (h : [true, false] <+ w) : 2 ≤ w.count false := by
  cases hword with
  | nil => simp at h
  | @down tail _ htail =>
    obtain hs | ⟨_, he, _⟩ := List.sublist_cons_iff.mp h
    · exact two_down_interior (hs.cons_cons false)
    · simp at he

private theorem two_down_left_endpoint_aux {w : List Bool} {p t : Bool}
    (hword : EdgeWord p w t) :
    t = false → [false, true] <+ w → 2 ≤ w.count false := by
  induction hword with
  | nil => simp
  | @up tail t ht ih =>
    intro hfinish h
    obtain hs | ⟨_, he, _⟩ := List.sublist_cons_iff.mp h
    · simpa using ih hfinish hs
    · simp at he
  | @down tail t ht ih =>
    intro hfinish h
    obtain hs | ⟨rest, he, hs⟩ := List.sublist_cons_iff.mp h
    · have hh := ih hfinish hs
      simpa using Nat.le_succ_of_le hh
    · have hr : rest = [true] := List.cons.inj he |>.2.symm
      subst rest
      have hm : true ∈ tail := hs.subset (by simp)
      have hp := List.count_pos_iff.mpr hm
      have hb : tail.count true = tail.count false := by
        simpa [hfinish] using edgeWord_balance ht
      rw [List.count_cons_self]
      exact Nat.succ_le_succ (hb ▸ hp)

theorem two_down_left_endpoint {w : List Bool} {p : Bool}
    (hword : EdgeWord p w false) (h : [false, true] <+ w) : 2 ≤ w.count false :=
  two_down_left_endpoint_aux hword rfl h

theorem edge_crossings_lower {p t : Bool} {w : List Bool} (h : EdgeWord p w t)
    {d : ℕ} (hd : d ≤ w.count false) :
    2 * d + t.toNat ≤ w.length + p.toNat := by
  have hbal := edgeWord_balance h
  rw [edgeWord_length h]
  omega

/-- Convert weakly increasing shifted ranks to the existing strictly ordered half-graph state. -/
def shiftedRanks {n k : ℕ} (u : Fin k → ℕ) (h : ∀ i, u i + i.val < n) : Fin k → Fin n :=
  fun i => ⟨u i + i.val, h i⟩

theorem shiftedRanks_strictMono {n k : ℕ} {u : Fin k → ℕ}
    (hu : Monotone u) (h : ∀ i, u i + i.val < n) : StrictMono (shiftedRanks u h) := by
  intro i j hij
  have hv := hu (le_of_lt hij)
  change u i + i.val < u j + j.val
  exact Nat.add_lt_add_of_le_of_lt hv hij

theorem shifted_ordered_up {n k s : ℕ} (hs : s < k)
    {u v : Fin k → ℕ} (hu : Monotone u) (hv : Monotone v)
    (hu' : ∀ i, u i + i.val < n) (hv' : ∀ i, v i + i.val < n)
    (hchange : ∀ i : Fin k, i.val ≠ s → u i = v i)
    (hup : u ⟨s, hs⟩ ≤ v ⟨s, hs⟩) :
    Slide (halfGraph n) 1 (orderedState s (shiftedRanks u hu'))
      (orderedState (s + 1) (shiftedRanks v hv')) := by
  refine ordered_up hs (shiftedRanks_strictMono hu _) (shiftedRanks_strictMono hv _) ?_ ?_
  · intro i hi
    exact Fin.ext (congrArg (· + i.val) (hchange i hi))
  · exact Nat.add_le_add_right hup s

/-- Advance the exposed coordinate as far as its target and successor allow. -/
def greedyUp {k : ℕ} (u : Fin k → ℕ) (i : Fin k) (cap : ℕ) : Fin k → ℕ :=
  Function.update u i (if h : i.val + 1 < k then min cap (u ⟨i.val + 1, h⟩) else cap)

theorem greedy_up_slide {n k : ℕ} (u : Fin k → ℕ) (i : Fin k) (cap : ℕ)
    (hu : Monotone u) (hb : ∀ j, u j + j.val < n)
    (hc : u i ≤ cap) (hcap : cap + i.val < n) :
    ∃ hv : ∀ j, greedyUp u i cap j + j.val < n,
      Slide (halfGraph n) 1 (orderedState i.val (shiftedRanks u hb))
        (orderedState (i.val + 1) (shiftedRanks (greedyUp u i cap) hv)) := by
  let w := if h : i.val + 1 < k then min cap (u ⟨i.val + 1, h⟩) else cap
  change ∃ hv : ∀ j, Function.update u i w j + j.val < n,
    Slide (halfGraph n) 1 (orderedState i.val (shiftedRanks u hb))
      (orderedState (i.val + 1) (shiftedRanks (Function.update u i w) hv))
  have hwlo : u i ≤ w := by
    dsimp only [w]
    split
    · rename_i h
      exact le_min hc (hu (show i ≤ (⟨i.val + 1, h⟩ : Fin k) from Nat.le_succ _))
    · exact hc
  have hwhi : w ≤ cap := by
    dsimp only [w]
    split
    · exact min_le_left _ _
    · rfl
  have hv : ∀ j, Function.update u i w j + j.val < n := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using (Nat.add_le_add_right hwhi _).trans_lt hcap
    · simpa only [Function.update_of_ne hj] using hb j
  have hm : Monotone (Function.update u i w) := by
    intro j l hjl
    by_cases hj : j = i <;> by_cases hl : l = i
    · subst j
      subst l
      rfl
    · subst j
      have hlt : i < l := lt_of_le_of_ne hjl (Ne.symm hl)
      have hn : i.val + 1 ≤ l.val := Nat.succ_le_of_lt hlt
      have hk : i.val + 1 < k := hn.trans_lt l.isLt
      simp only [Function.update_self, Function.update_of_ne hl, w, dif_pos hk]
      exact (min_le_right _ _).trans (hu (show (⟨i.val + 1, hk⟩ : Fin k) ≤ l from hn))
    · subst l
      simpa only [Function.update_self, Function.update_of_ne hj] using (hu hjl).trans hwlo
    · simpa only [Function.update_of_ne hj, Function.update_of_ne hl] using hu hjl
  refine ⟨hv, shifted_ordered_up i.isLt hu hm hb hv ?_ ?_⟩
  · intro j hj
    rw [Function.update_of_ne (fun he => hj (congrArg Fin.val he))]
  · simpa only [Function.update_self] using hwlo

end TokenSlidingDistances
