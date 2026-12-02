import ProjectedShapley.BoundedCompactGame

/-! # Compact-action backward induction for literal chronological payoffs -/

open Set Function Filter
open scoped Topology

namespace ProjectedShapley

variable {A B X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def compactWordValue (n : ℕ) : (List (A × B) → ℝ) → ℝ :=
  Nat.rec (motive := fun _ => (List (A × B) → ℝ) → ℝ)
    (fun p => p []) (fun _ w p => setOrderedValue univ univ fun a b =>
      w (fun word => p ((a, b) :: word))) n

theorem compactWordValue_bounded [Nonempty A] [Nonempty B]
    (n : ℕ) (f : List (A × B) → ℝ) {M : ℝ} (h : ∀ w, w.length = n → |f w| ≤ M) :
    |compactWordValue n f| ≤ M := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    apply setOrderedValue_bounded Set.univ_nonempty Set.univ_nonempty
    intro a _ b _
    exact ih _ fun w hw => h ((a, b) :: w) (by simp only [List.length_cons, hw])

theorem compactWordValue_shift [Nonempty A] [Nonempty B]
    (n : ℕ) (f : List (A × B) → ℝ) (c : ℝ) {M : ℝ}
    (h : ∀ w, w.length = n → |f w| ≤ M) :
    compactWordValue n (fun w => f w + c) = compactWordValue n f + c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change (setOrderedValue univ univ fun a b =>
      compactWordValue n (fun w => f ((a, b) :: w) + c)) =
      (setOrderedValue univ univ fun a b => compactWordValue n (fun w => f ((a, b) :: w))) + c
    have pre (a : A) (b : B) : ∀ w : List (A × B), w.length = n → |f ((a, b) :: w)| ≤ M :=
      fun w hw => h ((a, b) :: w) (by simp only [List.length_cons, hw])
    simp only [ih _ (pre _ _)]
    apply setOrderedValue_shift_of_bounded Set.univ_nonempty Set.univ_nonempty
    exact fun a _ b _ => compactWordValue_bounded n _ (pre a b)

theorem normalizedProduct_reward_bound (r : X → A → B → ℝ) (next : X → A → B → X)
    {M : ℝ} (h : ∀ x a b, |r x a b| ≤ M) (x : X) (w : List (A × B)) :
    |(normalizedProduct r next x w).1| ≤ (w.length : ℝ) * M := by
  induction w generalizing x with
  | nil => simp [normalizedProduct]
  | cons p w ih =>
    rcases p with ⟨a, b⟩
    rw [normalizedProduct_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (by linarith [h x a b, ih (next x a b)])

theorem compactWordValue_normalized [Nonempty A] [Nonempty B]
    (r : X → A → B → ℝ) (next : X → A → B → X) {M : ℝ} (h : ∀ x a b, |r x a b| ≤ M)
    (tail : X → ℝ) (ht : boundedPayoff tail) (n : ℕ) (x : X) :
    compactWordValue n (fun word =>
      (normalizedProduct r next x word).1 + tail (normalizedProduct r next x word).2) =
      ((setShapley univ univ r next)^[n]) tail x := by
  obtain ⟨N, hN⟩ := ht
  induction n generalizing x with
  | zero => change 0 + tail x = tail x; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change setOrderedValue univ univ (fun a b =>
      compactWordValue n (fun word =>
        (normalizedProduct r next x ((a, b) :: word)).1 +
          tail (normalizedProduct r next x ((a, b) :: word)).2)) = _
    unfold setShapley
    congr 1
    funext a b
    simp only [normalizedProduct_cons]
    let y := next x a b
    let f := fun w : List (A × B) =>
      (normalizedProduct r next y w).1 + tail (normalizedProduct r next y w).2
    have hBound (w : List (A × B)) (hw : w.length = n) : |f w| ≤ (n : ℝ) * M + N := by
      exact (abs_add_le _ _).trans (by
        have hx := normalizedProduct_reward_bound r next h y w
        rw [hw] at hx
        linarith [hN (normalizedProduct r next y w).2])
    rw [show (fun w => r x a b + (normalizedProduct r next y w).1 +
        tail (normalizedProduct r next y w).2) = (fun w => f w + r x a b) by
      funext w; dsimp only [f]; ring, compactWordValue_shift n f _ hBound]
    rw [show compactWordValue n f = ((setShapley univ univ r next)^[n]) tail y from ih y]
    exact add_comm _ _

theorem compactWordValue_coneFunk [Nonempty A] [Nonempty B]
    (C : ProperCone ℝ E) (m : E →L[ℝ] ℝ) (hM : ∀ z ∈ C, 0 ≤ m z)
    (val : X → E) (T : A → B → E →L[ℝ] E)
    (r : X → A → B → ℝ) (next : X → A → B → X) {M : ℝ} (h : ∀ x a b, |r x a b| ≤ M)
    (hin : ∀ x, val x ∈ interior (C : Set E)) (hpos : ∀ x, 0 < m (val x))
    (hT : ∀ x a b, T a b (val x) = (Real.exp (r x a b)) • val (next x a b))
    (n : ℕ) (x : X) (hTail : boundedPayoff (fun y => coneFunk C (val y) (val x))) :
    compactWordValue n (fun word => coneFunk C (rawProduct T (val x) word) (val x)) =
      ((setShapley univ univ r next)^[n]) (fun y => coneFunk C (val y) (val x)) x := by
  simp only [coneFunk_chronological C m hM val T r next hin hpos hT]
  exact compactWordValue_normalized r next h (fun y => coneFunk C (val y) (val x)) hTail n x

end ProjectedShapley
