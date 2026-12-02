import TokenSlidingDistances.Shortest.Gluing
namespace TokenSlidingDistances

/-- The head walks along the split line. Each tag gives direction and one-based edge index. -/
def SplitEdge (tag : Bool × ℕ) (cost a b : ℕ) : Prop :=
  cost = 1 ∧ if tag.1 then a + 1 = b ∧ b = tag.2 else b + 1 = a ∧ a = tag.2

/-- The tagged list of elementary crossings in a monotone ascent. -/
def ascend (a : ℕ) : ℕ → List (Bool × ℕ)
  | 0 => []
  | n + 1 => ascend a n ++ [(true, a + n + 1)]

/-- The downward crossing of an edge, with its optional up-and-back bounce. -/
def downPiece (i : ℕ) (bounce : Bool) : List (Bool × ℕ) :=
  if bounce then [(false, i), (true, i), (false, i)] else [(false, i)]

/-- Descend monotonically through the block, performing the declared bounces in order. -/
def descend (a : ℕ) (bounce : ℕ → Bool) : ℕ → List (Bool × ℕ)
  | 0 => []
  | n + 1 => downPiece (a + n + 1) (bounce (a + n + 1)) ++ descend a bounce n

theorem ascend_length (a n : ℕ) : (ascend a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ascend, ih]

private theorem one_split_crossing (tag : Bool × ℕ) {a b : ℕ} (h : SplitEdge tag 1 a b) :
    Walk (LoggedEdge SplitEdge) 1 (a, []) (b, [tag]) := by
  simpa only [Nat.add_zero] using Walk.cons ⟨tag, h, rfl⟩ (Walk.nil (b, [tag]))

theorem ascend_walk (a n : ℕ) :
    Walk (LoggedEdge SplitEdge) (ascend a n).length (a, []) (a + n, ascend a n) := by
  induction n with
  | zero => simpa [ascend] using (Walk.nil (edge := LoggedEdge SplitEdge) (a, []))
  | succ n ih =>
    have hstep := one_split_crossing (true, a + n + 1) (a := a + n) (b := a + n + 1)
      (by simp [SplitEdge])
    simpa only [ascend, Nat.add_assoc, List.length_append, List.length_singleton] using
      logged_walk_append ih hstep

theorem downPiece_walk (a : ℕ) (bounce : Bool) :
    Walk (LoggedEdge SplitEdge) (downPiece (a + 1) bounce).length
      (a + 1, []) (a, downPiece (a + 1) bounce) := by
  have hd := one_split_crossing (false, a + 1) (a := a + 1) (b := a) (by simp [SplitEdge])
  have hu := one_split_crossing (true, a + 1) (a := a) (b := a + 1) (by simp [SplitEdge])
  cases bounce
  · exact hd
  · exact logged_walk_append (logged_walk_append hd hu) hd

theorem descend_walk (a n : ℕ) (bounce : ℕ → Bool) :
    Walk (LoggedEdge SplitEdge) (descend a bounce n).length
      (a + n, []) (a, descend a bounce n) := by
  induction n with
  | zero => simpa [descend] using (Walk.nil (edge := LoggedEdge SplitEdge) (a, []))
  | succ n ih =>
    have hp := downPiece_walk (a + n) (bounce (a + n + 1))
    simpa only [descend, List.length_append, Nat.add_assoc] using logged_walk_append hp ih

/-- A whole block from its clipped start to its clipped finish. -/
def upBlock (a b sigma tau : ℕ) (bounce : ℕ → Bool) : List (Bool × ℕ) :=
  ascend sigma (b - sigma) ++ descend a bounce (b - a) ++ ascend a (tau - a)

theorem upBlock_walk (a b sigma tau : ℕ) (bounce : ℕ → Bool)
    (hab : a ≤ b) (hs : sigma ≤ b) (ht : a ≤ tau) :
    Walk (LoggedEdge SplitEdge) (upBlock a b sigma tau bounce).length
      (sigma, []) (tau, upBlock a b sigma tau bounce) := by
  have h1 := ascend_walk sigma (b - sigma)
  have h2 := descend_walk a (b - a) bounce
  have h3 := ascend_walk a (tau - a)
  rw [Nat.add_sub_of_le hs] at h1
  rw [Nat.add_sub_of_le hab] at h2
  rw [Nat.add_sub_of_le ht] at h3
  simpa only [upBlock, List.length_append] using logged_walk_append (logged_walk_append h1 h2) h3

/-- The number of marked edges in a block. -/
def bounceCount (a : ℕ) (bounce : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bounceCount a bounce n + if bounce (a + n + 1) then 1 else 0

theorem descend_length (a n : ℕ) (bounce : ℕ → Bool) :
    (descend a bounce n).length = n + 2 * bounceCount a bounce n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [descend, List.length_append, ih, bounceCount, downPiece]
    split <;> simp <;> omega

theorem upBlock_length (a b sigma tau : ℕ) (bounce : ℕ → Bool) :
    (upBlock a b sigma tau bounce).length =
      (b - sigma) + (b - a + 2 * bounceCount a bounce (b - a)) + (tau - a) := by
  simp only [upBlock, List.length_append, ascend_length, descend_length]

end TokenSlidingDistances
