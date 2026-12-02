import TokenSlidingDistances.Shortest.SplitBlock
open scoped List

namespace TokenSlidingDistances

/-- Upward crossing indices of a tagged split walk. -/
def upEdges (events : List (Bool × ℕ)) : List ℕ :=
  events.filterMap fun e => if e.1 then some e.2 else none

theorem upEdges_append (l r : List (Bool × ℕ)) :
    upEdges (l ++ r) = upEdges l ++ upEdges r := List.filterMap_append

/-- The descending edge indices between the two bounds, excluding the lower bound. -/
def descendingEdges (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (a + n + 1) :: descendingEdges a n

theorem descendingEdges_add (a m n : ℕ) :
    descendingEdges a (m + n) = descendingEdges (a + m) n ++ descendingEdges a m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (a + (m + n) + 1) :: descendingEdges a (m + n) =
      ((a + m + n + 1) :: descendingEdges (a + m) n) ++ descendingEdges a m
    rw [ih, List.cons_append, Nat.add_assoc a m n]

theorem mem_descendingEdges {a n i : ℕ} :
    i ∈ descendingEdges a n ↔ a < i ∧ i ≤ a + n := by
  induction n with
  | zero => simp [descendingEdges]
  | succ n ih =>
    simp only [descendingEdges, List.mem_cons, ih]
    omega

theorem mem_ascend_up {a n i : ℕ} : i ∈ upEdges (ascend a n) ↔ a < i ∧ i ≤ a + n := by
  induction n with
  | zero => simp [ascend, upEdges]
  | succ n ih =>
    have h : upEdges [(true, a + n + 1)] = [a + n + 1] := rfl
    rw [ascend, upEdges_append, List.mem_append, ih, h, List.mem_singleton]
    omega

theorem descend_upEdges (a n : ℕ) (bounce : ℕ → Bool) :
    upEdges (descend a bounce n) = (descendingEdges a n).filter bounce := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [descend, upEdges_append, ih, descendingEdges, downPiece]
    split <;> simp [upEdges, *]

private theorem cut_at_edge {a i : ℕ} (h : a < i) :
    descendingEdges a (i - a) = [i] ++ descendingEdges a (i - 1 - a) := by
  have he : i - a = (i - 1 - a) + 1 := by omega
  rw [he, descendingEdges]
  congr 1
  omega

/-- Five exact descending pieces around the two boundary edges of a demand. -/
theorem descendingEdges_interval {a l r b : ℕ} (hal : a < l) (hlr : l < r) (hrb : r ≤ b) :
    descendingEdges a (b - a) =
      ((descendingEdges r (b - r) ++ [r]) ++ descendingEdges l (r - l - 1)) ++
        ([l] ++ descendingEdges a (l - 1 - a)) := by
  have h1 : descendingEdges a (b - a) =
      descendingEdges r (b - r) ++ descendingEdges a (r - a) := by
    rw [show b - a = (r - a) + (b - r) by omega, descendingEdges_add]
    rw [Nat.add_sub_of_le (by omega : a ≤ r)]
  have h2 : descendingEdges a (r - 1 - a) =
      descendingEdges l (r - l - 1) ++ descendingEdges a (l - a) := by
    rw [show r - 1 - a = (l - a) + (r - l - 1) by omega, descendingEdges_add]
    rw [Nat.add_sub_of_le hal.le]
  rw [h1, cut_at_edge (by omega : a < r), h2, cut_at_edge hal]
  simp only [List.append_assoc]

/-- Every nonsingleton upward demand appears in the constructed block word. -/
theorem upBlock_covers_interval {a l r b sigma tau : ℕ} (bounce : ℕ → Bool)
    (hal : a < l) (hlr : l < r) (hrb : r ≤ b)
    (hbegin : sigma < r ∨ bounce r)
    (hfinish : l ≤ tau ∨ bounce l)
    (hinside : ∀ i, l < i → i < r → bounce i) :
    ([r] ++ descendingEdges l (r - l - 1) ++ [l]) <+ upEdges (upBlock a b sigma tau bounce) := by
  let middle := descendingEdges l (r - l - 1)
  have hmiddle : middle.filter bounce = middle := by
    apply List.filter_eq_self.2
    intro i hi
    have hij := mem_descendingEdges.mp hi
    exact hinside i hij.1 (by omega)
  have hr : [r] <+ ((upEdges (ascend sigma (b - sigma)) ++
      (descendingEdges r (b - r)).filter bounce) ++ [r].filter bounce) := by
    apply List.singleton_sublist.2
    rcases hbegin with hs | hb
    · have hm : r ∈ upEdges (ascend sigma (b - sigma)) :=
        mem_ascend_up.2 ⟨hs, by omega⟩
      simp [hm]
    · simp [hb]
  have hl : [l] <+ ([l].filter bounce ++
      (descendingEdges a (l - 1 - a)).filter bounce ++ upEdges (ascend a (tau - a))) := by
    apply List.singleton_sublist.2
    rcases hfinish with ht | hb
    · have hm : l ∈ upEdges (ascend a (tau - a)) :=
        mem_ascend_up.2 ⟨hal, by omega⟩
      simp [hm]
    · simp [hb]
  have hc := (hr.append (List.Sublist.refl middle)).append hl
  rw [upBlock, upEdges_append, upEdges_append, descend_upEdges,
    descendingEdges_interval hal hlr hrb]
  simpa only [List.filter_append, hmiddle, List.append_assoc, middle] using hc

end TokenSlidingDistances
