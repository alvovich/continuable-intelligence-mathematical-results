import TokenSlidingDistances.Shortest.MixedReflect
open scoped List

namespace TokenSlidingDistances

/-- Collect all increasing slots; at any fixed level the pending subset is one interval. -/
def increasingSlots {k : ℕ} (u v : Fin k → ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i => u i < v i

theorem mem_increasingSlots {k : ℕ} {u v : Fin k → ℕ} {i : Fin k} :
    i ∈ increasingSlots u v ↔ u i < v i := by
  simp [increasingSlots]

theorem all_increasing_slots_isUpRun {k : ℕ} (u v : Fin k → ℕ) :
    IsUpRun (increasingSlots u v) u v := by
  refine ⟨fun _ hi => mem_increasingSlots.mp hi, ?_⟩
  intro i hi h hn
  exact le_of_not_gt (fun hlt => hn (mem_increasingSlots.mpr hlt))

def endpointWord {k : ℕ} (u v : Fin k → ℕ) (c : ℕ) : List (Fin k) :=
  descendingWord (pendingUp (increasingSlots u v) v u c)

theorem upward_demand_mem {k : ℕ} {u v : Fin k → ℕ} {c : ℕ} {i : Fin k} :
    i ∈ pendingUp (increasingSlots u v) v u c ↔ u i < c ∧ c ≤ v i := by
  constructor
  · intro h
    exact (mem_pendingUp.mp h).2
  · intro h
    exact mem_pendingUp.mpr ⟨mem_increasingSlots.mpr (h.1.trans_le h.2), h⟩

def serviceRequirements {k : ℕ} (top : ℕ) (u v : Fin k → ℕ)
    (trace : List (Bool × Fin k)) : Prop :=
  (∀ c, endpointWord u v c <+ upIndices trace) ∧
  (∀ c, endpointWord (reflectValues top u) (reflectValues top v) c <+
    upIndices (reflectEvents trace))

theorem level_trace_has_service_requirements {k top : ℕ} {u v : Fin k → ℕ}
    {trace : List (Bool × Fin k)} (h : LevelTrace trace u v) :
    serviceRequirements top u v trace := by
  constructor
  · intro c
    exact first_hits_word_sublist h _ _ (fun _ hi => (upward_demand_mem.mp hi).1)
      (fun _ hi => (upward_demand_mem.mp hi).2)
  · intro c
    exact first_hits_word_sublist (reflected_level_trace h) _ _
      (fun _ hi => (upward_demand_mem.mp hi).1) (fun _ hi => (upward_demand_mem.mp hi).2)

theorem reflectValues_monotone {k top : ℕ} {u : Fin k → ℕ} (hu : Monotone u) :
    Monotone (reflectValues top u) := by
  intro i j hij
  exact Nat.sub_le_sub_left (hu (Fin.rev_le_rev.mpr hij)) _

theorem initial_endpointBox {k : ℕ} (u v : Fin k → ℕ) : endpointBox u v u :=
  fun _ => ⟨min_le_left _ _, le_max_left _ _⟩

/-- If every upward and reflected downward threshold word appears, the greedy trace attains
the entire prescribed endpoint profile. -/
theorem mixed_update_reaches_profile {k top : ℕ} {u v : Fin k → ℕ}
    (hu : Monotone u) (hv : Monotone v)
    (hub : ∀ i, u i ≤ top) (hvb : ∀ i, v i ≤ top)
    (trace : List (Bool × Fin k)) (hs : serviceRequirements top u v trace) :
    trace.foldl (mixedUpdate u v) u = v := by
  let z := trace.foldl (mixedUpdate u v) u
  have hbox : endpointBox u v z := (mixed_trace_legal trace hu (initial_endpointBox u v)).2
  have hr : reflectValues top z =
      (reflectEvents trace).foldl
        (mixedUpdate (reflectValues top u) (reflectValues top v)) (reflectValues top u) :=
    reflect_mixed_fold top u v u hub hvb trace
  have hu' : Monotone (reflectValues top u) := reflectValues_monotone hu
  have hv' : Monotone (reflectValues top v) := reflectValues_monotone hv
  funext i
  change z i = v i
  by_cases hinc : u i < v i
  · have hi := mem_increasingSlots.mpr hinc
    have ht := (mixed_trace_up_attains_iff (all_increasing_slots_isUpRun u v) hv hu
      (initial_endpointBox u v) (v i) trace).mpr (hs.1 (v i)) i hi le_rfl
    have hh : z i ≤ v i := (max_eq_right hinc.le) ▸ (hbox i).2
    exact le_antisymm hh ht
  · by_cases hdec : v i < u i
    · have hvtop := hvb i
      have hutop := hub i
      have hip : reflectValues top u i.rev < reflectValues top v i.rev := by
        simp only [reflectValues, Fin.rev_rev]
        omega
      have hi' := mem_increasingSlots.mpr hip
      have hword := (mixed_trace_up_attains_iff
        (all_increasing_slots_isUpRun (reflectValues top u) (reflectValues top v)) hv' hu'
        (initial_endpointBox _ _) (reflectValues top v i.rev) (reflectEvents trace)).mpr
          (hs.2 (reflectValues top v i.rev)) i.rev hi' le_rfl
      rw [← hr] at hword
      simp only [reflectValues, Fin.rev_rev] at hword
      have hlo : v i ≤ z i := (min_eq_right hdec.le) ▸ (hbox i).1
      have hhi : z i ≤ u i := (max_eq_left hdec.le) ▸ (hbox i).2
      omega
    · have he : u i = v i := le_antisymm (le_of_not_gt hdec) (le_of_not_gt hinc)
      have hb := hbox i
      rw [he, min_self, max_self] at hb
      exact le_antisymm hb.2 hb.1

/-- The exact necessary and sufficient word test for any finite ordered coordinate trace.
The geometric position of the head is imposed independently by the split walk. -/
theorem level_trace_iff_service_requirements {k top : ℕ} {u v : Fin k → ℕ}
    (hu : Monotone u) (hv : Monotone v)
    (hub : ∀ i, u i ≤ top) (hvb : ∀ i, v i ≤ top)
    (trace : List (Bool × Fin k)) :
    LevelTrace trace u v ↔ serviceRequirements top u v trace := by
  constructor
  · exact level_trace_has_service_requirements
  · intro hs
    have hc := (mixed_trace_legal trace hu (initial_endpointBox u v)).1
    rwa [mixed_update_reaches_profile hu hv hub hvb trace hs] at hc

end TokenSlidingDistances
