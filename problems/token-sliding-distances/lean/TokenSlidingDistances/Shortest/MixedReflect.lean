import TokenSlidingDistances.Shortest.MixedUpWord
namespace TokenSlidingDistances

private theorem rev_successor_to_predecessor {k : ℕ} (i : Fin k) (hi : i.val + 1 < k) :
    0 < i.rev.val := by
  rw [Fin.val_rev]
  omega

private theorem rev_predecessor_to_successor {k : ℕ} (i : Fin k)
    (hi : 0 < i.val) : i.rev.val + 1 < k := by
  rw [Fin.val_rev]
  have := i.isLt
  omega

private theorem reflect_greedyUp {k : ℕ} (top : ℕ) (x : Fin k → ℕ) (i : Fin k) (cap : ℕ) :
    reflectValues top (greedyUp x i cap) =
      greedyDown (reflectValues top x) i.rev (top - cap) := by
  funext j
  by_cases hji : j = i.rev
  · subst j
    unfold reflectValues at *
    rw [Fin.rev_rev]
    unfold greedyUp greedyDown
    rw [Function.update_self, Function.update_self]
    by_cases h : i.val + 1 < k
    · have hr := rev_successor_to_predecessor i h
      rw [dif_pos h, dif_pos hr]
      have he : (⟨i.rev.val - 1, by omega⟩ : Fin k).rev = ⟨i.val + 1, h⟩ := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      dsimp only
      rw [he, Nat.sub_max_sub_left]
    · have hr : ¬0 < i.rev.val := by
        rw [Fin.val_rev]
        omega
      rw [dif_neg h, dif_neg hr]
  · have hn : j.rev ≠ i := fun he => hji (by simpa using congrArg Fin.rev he)
    unfold reflectValues greedyDown
    rw [Function.update_of_ne hji, greedy_up_frozen _ _ _ _ hn]

private theorem reflect_greedyDown {k : ℕ} (top : ℕ) (x : Fin k → ℕ)
    (i : Fin k) (cap : ℕ) :
    reflectValues top (greedyDown x i cap) =
      greedyUp (reflectValues top x) i.rev (top - cap) := by
  funext j
  by_cases hji : j = i.rev
  · subst j
    unfold reflectValues at *
    rw [Fin.rev_rev]
    unfold greedyUp greedyDown
    rw [Function.update_self, Function.update_self]
    by_cases h : 0 < i.val
    · have hr := rev_predecessor_to_successor i h
      rw [dif_pos h, dif_pos hr]
      have he : (⟨i.rev.val + 1, hr⟩ : Fin k).rev = ⟨i.val - 1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_rev]
        have := i.isLt
        omega
      dsimp only
      rw [he, Nat.sub_min_sub_left]
    · have hr : ¬i.rev.val + 1 < k := by
        rw [Fin.val_rev]
        omega
      rw [dif_neg h, dif_neg hr]
  · have hn : j.rev ≠ i := fun he => hji (by simpa using congrArg Fin.rev he)
    unfold reflectValues greedyDown
    rw [Function.update_of_ne hn, greedy_up_frozen _ _ _ _ hji]

theorem reflect_mixedUpdate {k : ℕ} (top : ℕ) (u v x : Fin k → ℕ)
    (hu : ∀ i, u i ≤ top) (hv : ∀ i, v i ≤ top) (dir : Bool) (i : Fin k) :
    reflectValues top (mixedUpdate u v x (dir,i)) =
      mixedUpdate (reflectValues top u) (reflectValues top v)
        (reflectValues top x) (!dir,i.rev) := by
  have huv : (u i < v i) ↔ reflectValues top v i.rev < reflectValues top u i.rev := by
    simp only [reflectValues, Fin.rev_rev]
    have h1 := hu i
    have h2 := hv i
    omega
  have hvu : (v i < u i) ↔ reflectValues top u i.rev < reflectValues top v i.rev := by
    simp only [reflectValues, Fin.rev_rev]
    have h1 := hu i
    have h2 := hv i
    omega
  cases dir
  · change reflectValues top (if v i < u i then greedyDown x i (v i) else x) =
      (if reflectValues top u i.rev < reflectValues top v i.rev then
        greedyUp (reflectValues top x) i.rev (reflectValues top v i.rev) else reflectValues top x)
    by_cases h : v i < u i
    · rw [if_pos h, if_pos (hvu.1 h), reflect_greedyDown]
      simp only [reflectValues, Fin.rev_rev]
    · rw [if_neg h, if_neg (fun hh => h (hvu.2 hh))]
  · change reflectValues top (if u i < v i then greedyUp x i (v i) else x) =
      (if reflectValues top v i.rev < reflectValues top u i.rev then
        greedyDown (reflectValues top x) i.rev (reflectValues top v i.rev) else reflectValues top x)
    by_cases h : u i < v i
    · rw [if_pos h, if_pos (huv.1 h), reflect_greedyUp]
      simp only [reflectValues, Fin.rev_rev]
    · rw [if_neg h, if_neg (fun hh => h (huv.2 hh))]

theorem reflect_mixed_fold {k : ℕ} (top : ℕ) (u v x : Fin k → ℕ)
    (hu : ∀ i, u i ≤ top) (hv : ∀ i, v i ≤ top) (trace : List (Bool × Fin k)) :
    reflectValues top (trace.foldl (mixedUpdate u v) x) =
      (reflectEvents trace).foldl (mixedUpdate (reflectValues top u) (reflectValues top v))
        (reflectValues top x) := by
  induction trace generalizing x with
  | nil => rfl
  | cons ev rest ih =>
    obtain ⟨dir,i⟩ := ev
    simp only [List.foldl_cons, reflectEvents, List.map_cons]
    rw [ih, reflect_mixedUpdate top u v x hu hv]
    rfl

end TokenSlidingDistances
