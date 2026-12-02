import TokenSlidingDistances.Shortest.Lift
import TokenSlidingDistances.Shortest.Reflection
import TokenSlidingDistances.Shortest.Projection
namespace TokenSlidingDistances

/-- An updated coordinate remains ordered when it lies between its neighbors. -/
theorem monotone_of_one_change {k : ℕ} {x y : Fin k → ℕ} {i : Fin k}
    (hx : Monotone x) (hf : ∀ j, j ≠ i → y j = x j)
    (hbelow : ∀ j < i, x j ≤ y i) (habove : ∀ j > i, y i ≤ x j) :
    Monotone y := by
  intro j l hjl
  by_cases hj : j = i <;> by_cases hl : l = i
  · subst j
    subst l
    rfl
  · subst j
    rw [hf l hl]
    exact habove l (lt_of_le_of_ne hjl (fun he => hl he.symm))
  · subst l
    rw [hf j hj]
    exact hbelow j (lt_of_le_of_ne hjl hj)
  · rw [hf j hj, hf l hl]
    exact hx hjl

theorem greedyUp_fit {k : ℕ} (x : Fin k → ℕ) (i : Fin k) (cap : ℕ)
    (hx : Monotone x) (hc : x i ≤ cap) :
    LevelStep true i x (greedyUp x i cap) ∧ greedyUp x i cap i ≤ cap := by
  let y := greedyUp x i cap
  have hframe : ∀ j, j ≠ i → y j = x j := fun j hj => greedy_up_frozen x i j cap hj
  have hl : x i ≤ y i := (greedy_up_level x i cap (x i)).2
    ⟨hc, fun h => hx (show i ≤ (⟨i.val + 1, h⟩ : Fin k) from Nat.le_succ _)⟩
  have hu : y i ≤ cap := ((greedy_up_level x i cap (y i)).1 le_rfl).1
  have hm : Monotone y := monotone_of_one_change hx hframe
    (fun j hj => (hx hj.le).trans hl) (fun j hj => by
      have hn : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hj
      have hn' : i.val + 1 < k := hn.trans_lt j.isLt
      exact (((greedy_up_level x i cap (y i)).1 le_rfl).2 hn').trans
        (hx (show (⟨i.val + 1, hn'⟩ : Fin k) ≤ j from hn)))
  exact ⟨⟨hm, hframe, hl⟩, hu⟩

/-- Move down toward the cap while retaining the predecessor. -/
def greedyDown {k : ℕ} (x : Fin k → ℕ) (i : Fin k) (cap : ℕ) : Fin k → ℕ :=
  Function.update x i
    (if hi : 0 < i.val then max cap (x ⟨i.val - 1, by omega⟩) else cap)

theorem greedyDown_fit {k : ℕ} (x : Fin k → ℕ) (i : Fin k) (cap : ℕ)
    (hx : Monotone x) (hc : cap ≤ x i) :
    LevelStep false i x (greedyDown x i cap) ∧ cap ≤ greedyDown x i cap i := by
  let y := greedyDown x i cap
  have hframe : ∀ j, j ≠ i → y j = x j := fun j hj => Function.update_of_ne hj _ _
  have hval : y i = if hi : 0 < i.val then max cap (x ⟨i.val - 1, by omega⟩) else cap := by
    exact Function.update_self _ _ _
  have hu : y i ≤ x i := by
    rw [hval]
    split
    · refine max_le hc (hx ?_)
      change i.val - 1 ≤ i.val
      omega
    · exact hc
  have hl : cap ≤ y i := by
    rw [hval]
    split
    · exact le_max_left _ _
    · rfl
  have hm : Monotone y := monotone_of_one_change hx hframe (fun j hj => by
      have hi : 0 < i.val := by exact Nat.zero_lt_of_lt hj
      have hp : j ≤ (⟨i.val - 1, by omega⟩ : Fin k) := by
        change j.val ≤ i.val - 1
        have : j.val < i.val := hj
        omega
      rw [hval, dif_pos hi]
      exact (hx hp).trans (le_max_right _ _))
    (fun j hj => hu.trans (hx hj.le))
  exact ⟨⟨hm, hframe, hu⟩, hl⟩

def endpointBox {k : ℕ} (u v x : Fin k → ℕ) : Prop :=
  ∀ j, min (u j) (v j) ≤ x j ∧ x j ≤ max (u j) (v j)

/-- Process a directional event using the appropriate endpoint monotonicity direction. -/
def mixedUpdate {k : ℕ} (u v x : Fin k → ℕ) (event : Bool × Fin k) : Fin k → ℕ :=
  if event.1 then
    if u event.2 < v event.2 then greedyUp x event.2 (v event.2) else x
  else
    if v event.2 < u event.2 then greedyDown x event.2 (v event.2) else x

private theorem same_level_step {k : ℕ} (x : Fin k → ℕ) (hx : Monotone x)
    (event : Bool × Fin k) : LevelStep event.1 event.2 x x := by
  exact ⟨hx, fun _ _ => rfl, by cases event.1 <;> exact le_rfl⟩

theorem mixed_level_step {k : ℕ} {u v x : Fin k → ℕ} (hx : Monotone x)
    (hbox : endpointBox u v x) (event : Bool × Fin k) :
    LevelStep event.1 event.2 x (mixedUpdate u v x event) ∧ endpointBox u v
      (mixedUpdate u v x event) := by
  obtain ⟨dir, i⟩ := event
  cases dir
  · by_cases h : v i < u i
    · have hc : v i ≤ x i := (min_eq_right h.le) ▸ (hbox i).1
      have ⟨hs, hl⟩ := greedyDown_fit x i (v i) hx hc
      change LevelStep false i x (if v i < u i then greedyDown x i (v i) else x) ∧
        endpointBox u v (if v i < u i then greedyDown x i (v i) else x)
      rw [if_pos h]
      refine ⟨hs, ?_⟩
      intro j
      by_cases hj : j = i
      · subst j
        rw [min_eq_right h.le, max_eq_left h.le]
        exact ⟨hl, hs.direction.trans ((max_eq_left h.le) ▸ (hbox i).2)⟩
      · rw [hs.unchanged j hj]
        exact hbox j
    · simpa only [mixedUpdate, Bool.false_eq_true, if_false, if_neg h] using
        And.intro (same_level_step x hx (false,i)) hbox
  · by_cases h : u i < v i
    · have hc : x i ≤ v i := (max_eq_right h.le) ▸ (hbox i).2
      have ⟨hs, hu⟩ := greedyUp_fit x i (v i) hx hc
      change LevelStep true i x (if u i < v i then greedyUp x i (v i) else x) ∧
        endpointBox u v (if u i < v i then greedyUp x i (v i) else x)
      rw [if_pos h]
      refine ⟨hs, ?_⟩
      intro j
      by_cases hj : j = i
      · subst j
        rw [min_eq_left h.le, max_eq_right h.le]
        exact ⟨((min_eq_left h.le) ▸ (hbox i).1).trans hs.direction, hu⟩
      · rw [hs.unchanged j hj]
        exact hbox j
    · simpa only [mixedUpdate, if_true, if_neg h] using
        And.intro (same_level_step x hx (true,i)) hbox

/-- Every mixed greedy trace keeps the box and realizes all of its labeled coordinate moves. -/
theorem mixed_trace_legal {k : ℕ} (trace : List (Bool × Fin k)) {u v x : Fin k → ℕ}
    (hx : Monotone x) (hbox : endpointBox u v x) :
    LevelTrace trace x (trace.foldl (mixedUpdate u v) x) ∧
      endpointBox u v (trace.foldl (mixedUpdate u v) x) := by
  induction trace generalizing x with
  | nil => exact ⟨LevelTrace.nil x, hbox⟩
  | cons ev rest ih =>
    have h := mixed_level_step hx hbox ev
    have hr := ih h.1.ordered h.2
    exact ⟨LevelTrace.cons h.1 hr.1, hr.2⟩

end TokenSlidingDistances
