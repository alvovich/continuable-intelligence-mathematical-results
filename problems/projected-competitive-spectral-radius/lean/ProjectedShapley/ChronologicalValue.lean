import ProjectedShapley.ConeProjection

/-! # Backward induction on literal product payoffs -/

open Set Function

namespace ProjectedShapley

variable {A B X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordered value of a leaf payoff on a complete action tree. -/
noncomputable def wordValue (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (n : ℕ) : (List (A × B) → ℝ) → ℝ :=
  Nat.rec (motive := fun _ => (List (A × B) → ℝ) → ℝ)
    (fun p => p []) (fun _ w p => orderedValue as bs ha hb fun a b =>
      w (fun word => p ((a, b) :: word))) n

theorem wordValue_shift (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty) (n : ℕ) (p : List (A × B) → ℝ) (c : ℝ) :
    wordValue as bs ha hb n (fun word => p word + c) =
      wordValue as bs ha hb n p + c := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change orderedValue as bs ha hb (fun a b =>
      wordValue as bs ha hb n (fun word => p ((a, b) :: word) + c)) = _
    simp only [ih, orderedValue_shift]
    rfl

private theorem normalizedProduct_offset (r : X → A → B → ℝ) (next : X → A → B → X)
    (x : X) (c : ℝ) (word : List (A × B)) :
    word.foldl (fun p ab => (p.1 + r p.2 ab.1 ab.2, next p.2 ab.1 ab.2)) (c, x) =
      (c + (normalizedProduct r next x word).1, (normalizedProduct r next x word).2) := by
  let move : (ℝ × X) → A × B → ℝ × X := fun p ab =>
    (p.1 + r p.2 ab.1 ab.2, next p.2 ab.1 ab.2)
  have same (word : List (A × B)) (p : ℝ × X) :
      word.foldl move (c + p.1, p.2) =
        (c + (word.foldl move p).1, (word.foldl move p).2) := by
    induction word generalizing p with
    | nil => rfl
    | cons ab word ih =>
      simp only [List.foldl_cons, move, add_assoc]
      exact ih (move p ab)
  simpa only [add_zero, normalizedProduct] using same word (0, x)

theorem normalizedProduct_cons (r : X → A → B → ℝ) (next : X → A → B → X)
    (x : X) (a : A) (b : B) (word : List (A × B)) :
    normalizedProduct r next x ((a, b) :: word) =
      (r x a b + (normalizedProduct r next (next x a b) word).1,
        (normalizedProduct r next (next x a b) word).2) := by
  change word.foldl (fun p ab => (p.1 + r p.2 ab.1 ab.2, next p.2 ab.1 ab.2))
    (0 + r x a b, next x a b) = _
  rw [zero_add]
  exact normalizedProduct_offset r next _ _ _

theorem wordValue_normalized (as : Finset A) (bs : Finset B)
    (ha : as.Nonempty) (hb : bs.Nonempty)
    (r : X → A → B → ℝ) (next : X → A → B → X)
    (n : ℕ) (tail : X → ℝ) (x : X) :
    wordValue as bs ha hb n (fun word =>
      (normalizedProduct r next x word).1 + tail (normalizedProduct r next x word).2) =
      ((shapley as bs ha hb r next)^[n]) tail x := by
  induction n generalizing x with
  | zero => change 0 + tail x = tail x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change orderedValue as bs ha hb (fun a b =>
      wordValue as bs ha hb n (fun word =>
        (normalizedProduct r next x ((a, b) :: word)).1 +
          tail (normalizedProduct r next x ((a, b) :: word)).2)) = _
    unfold shapley
    congr 1
    funext a b
    simp only [normalizedProduct_cons]
    rw [show (fun word =>
        r x a b + (normalizedProduct r next (next x a b) word).1 +
          tail (normalizedProduct r next (next x a b) word).2) = (fun word =>
        (normalizedProduct r next (next x a b) word).1 +
          tail (normalizedProduct r next (next x a b) word).2 + r x a b) by
      funext word; ring]
    rw [wordValue_shift, ih, add_comm]
    rfl

theorem wordValue_coneFunk (C : ProperCone ℝ E) (mass : E →L[ℝ] ℝ)
    (hmass : ∀ z ∈ C, 0 ≤ mass z)
    (as : Finset A) (bs : Finset B) (ha : as.Nonempty) (hb : bs.Nonempty)
    (val : X → E) (T : A → B → E →L[ℝ] E)
    (r : X → A → B → ℝ) (next : X → A → B → X)
    (hin : ∀ x, val x ∈ interior (C : Set E)) (hpos : ∀ x, 0 < mass (val x))
    (hT : ∀ x a b, T a b (val x) = (Real.exp (r x a b)) • val (next x a b))
    (n : ℕ) (x : X) :
    wordValue as bs ha hb n (fun word => coneFunk C (rawProduct T (val x) word) (val x)) =
      ((shapley as bs ha hb r next)^[n]) (fun y => coneFunk C (val y) (val x)) x := by
  simp only [coneFunk_chronological C mass hmass val T r next hin hpos hT]
  exact wordValue_normalized as bs ha hb r next n (fun y => coneFunk C (val y) (val x)) x

end ProjectedShapley
