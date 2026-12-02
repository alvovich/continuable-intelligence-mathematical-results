import ProgressFibers.Basic

/-!
# Global adjacency can miss a violation

The automaton and the memory table of Example 3 of the note. Finite facts about the fixed
tables are checked by `decide`; facts about infinite words are proved on the definitions of
`ProgressFibers.Basic`.
-/

namespace ProgressFibers

namespace GlobalExample

open Set

/-- The alphabet `{a, b, c}`. -/
inductive Letter where
  | a | b | c
  deriving DecidableEq

/-- The objective states `0, 1, 2, 3`. -/
inductive St where
  | q0 | q1 | q2 | q3
  deriving DecidableEq

/-- The memory states `s, t`. -/
inductive Mem where
  | s | t
  deriving DecidableEq

open Letter St Mem

instance : Fintype Letter := ⟨⟨[a, b, c], by decide⟩, fun x => by cases x <;> decide⟩

instance : Fintype St := ⟨⟨[q0, q1, q2, q3], by decide⟩, fun x => by cases x <;> decide⟩

instance : Fintype Mem := ⟨⟨[s, t], by decide⟩, fun x => by cases x <;> decide⟩

/-- The numerical order on objective states. -/
def St.rank : St → ℕ
  | q0 => 0
  | q1 => 1
  | q2 => 2
  | q3 => 3

/-- The objective table of Example 3. -/
def objStep : St → Letter → St
  | q0, a => q2
  | q0, b => q1
  | q0, c => q0
  | q1, a => q2
  | q1, b => q1
  | q1, c => q3
  | q2, a => q2
  | q2, b => q3
  | q2, c => q3
  | q3, _ => q3

/-- The memory table of Example 3. -/
def memStep : Mem → Letter → Mem
  | s, a => s
  | s, b => t
  | s, c => s
  | t, a => s
  | t, b => t
  | t, c => t

/-- The objective automaton: initial state `0`, absorbing final state `3`. -/
def obj : DFA Letter St where
  step := objStep
  start := q0
  accept := {q3}

/-- The chromatic memory structure, starting at `s`. -/
def mem : Memory Letter Mem where
  step := memStep
  start := s

theorem obj_absorbing : Absorbing obj := by
  intro z hz x
  have hz' : z = q3 := hz
  subst z
  rfl

theorem mem_accept_iff (z : St) : z ∈ obj.accept ↔ z = q3 := Iff.rfl

theorem not_accept {z : St} (h : z ≠ q3) : z ∉ obj.accept := h

/-- The transitions are monotone for the numerical order. -/
theorem objStep_monotone :
    ∀ z z' x, z.rank ≤ z'.rank → (objStep z x).rank ≤ (objStep z' x).rank := by
  decide

theorem evalFrom_rank_le {z z' : St} (h : z.rank ≤ z'.rank) (u : List Letter) :
    (obj.evalFrom z u).rank ≤ (obj.evalFrom z' u).rank := by
  induction u generalizing z z' with
  | nil => exact h
  | cons x u ih => exact ih (objStep_monotone z z' x h)

/-- Monotone transitions give nested winning languages. -/
theorem winning_nested {z z' : St} (h : z.rank ≤ z'.rank) :
    winning obj z ⊆ winning obj z' := by
  rintro y ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hz : obj.evalFrom z (initialSegment y n) = q3 := hn
  have hle := evalFrom_rank_le h (initialSegment y n)
  rw [hz] at hle
  change obj.evalFrom z' (initialSegment y n) = q3
  generalize obj.evalFrom z' (initialSegment y n) = r at hle
  cases r <;> first | rfl | (simp [St.rank] at hle)

theorem initialSegment_const (x : Letter) (n : ℕ) :
    initialSegment (fun _ => x) n = List.replicate n x := by
  simp [initialSegment, List.ofFn_const]

theorem evalFrom_replicate_fixed {z : St} {x : Letter} (h : objStep z x = z) (n : ℕ) :
    obj.evalFrom z (List.replicate n x) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    change obj.evalFrom (objStep z x) (List.replicate n x) = z
    rw [h, ih]

/-- A constant stream loses from a nonaccepting state that the letter fixes. -/
theorem const_not_winning {z : St} {x : Letter} (h : objStep z x = z) (hz : z ≠ q3) :
    (fun _ => x) ∉ winning obj z := by
  rintro ⟨n, hn⟩
  rw [initialSegment_const, evalFrom_replicate_fixed h] at hn
  exact hz hn

/-- A constant stream wins from a state that the letter sends to `3`. -/
theorem const_winning {z : St} {x : Letter} (h : objStep z x = q3) :
    (fun _ => x) ∈ winning obj z :=
  ⟨1, by rw [initialSegment_const]; exact h⟩

theorem winning_q3 : winning obj q3 = univ :=
  eq_univ_of_forall fun _ => ⟨0, rfl⟩

/-- The stream `c^ω` witnesses strictness of `0 ≺ 1`. -/
theorem strict_q0_q1 :
    (fun _ => c) ∈ winning obj q1 ∧ (fun _ => c) ∉ winning obj q0 :=
  ⟨const_winning rfl, const_not_winning rfl (by decide)⟩

/-- The stream `b^ω` witnesses strictness of `1 ≺ 2`. -/
theorem strict_q1_q2 :
    (fun _ => b) ∈ winning obj q2 ∧ (fun _ => b) ∉ winning obj q1 :=
  ⟨const_winning rfl, const_not_winning rfl (by decide)⟩

/-- The stream `a^ω` witnesses strictness of `2 ≺ 3`. -/
theorem strict_q2_q3 :
    (fun _ => a) ∈ winning obj q3 ∧ (fun _ => a) ∉ winning obj q2 :=
  ⟨winning_q3 ▸ mem_univ _, const_not_winning rfl (by decide)⟩

theorem improves_q0_q1 : Improves obj q0 q1 :=
  ⟨winning_nested (by decide), fun h => strict_q0_q1.2 (h strict_q0_q1.1)⟩

theorem improves_q1_q2 : Improves obj q1 q2 :=
  ⟨winning_nested (by decide), fun h => strict_q1_q2.2 (h strict_q1_q2.1)⟩

theorem improves_q2_q3 : Improves obj q2 q3 :=
  ⟨winning_nested (by decide), fun h => strict_q2_q3.2 (h strict_q2_q3.1)⟩

theorem improves_q0_q2 : Improves obj q0 q2 :=
  ⟨improves_q0_q1.1.trans improves_q1_q2.1,
    fun h => strict_q0_q1.2 (h (improves_q1_q2.1 strict_q0_q1.1))⟩

/-- Distinct objective states have distinct winning languages. -/
theorem residualSeparated : ResidualSeparated obj := by
  intro z z' h
  have key : ∀ z z' : St, z.rank < z'.rank → winning obj z ≠ winning obj z' := by
    intro z z' hlt heq
    have hcases : (z = q0 ∨ z = q1 ∨ z = q2) ∧ z'.rank = z.rank + 1 ∨
        z.rank + 1 < z'.rank := by
      cases z <;> cases z' <;> simp_all [St.rank]
    rcases hcases with ⟨hz, hsucc⟩ | hgap
    · rcases hz with rfl | rfl | rfl
      · have : z' = q1 := by cases z' <;> simp_all [St.rank]
        subst this; exact improves_q0_q1.2 heq.ge
      · have : z' = q2 := by cases z' <;> simp_all [St.rank]
        subst this; exact improves_q1_q2.2 heq.ge
      · have : z' = q3 := by cases z' <;> simp_all [St.rank]
        subst this; exact improves_q2_q3.2 heq.ge
    · have hz : z = q0 ∨ z = q1 := by cases z <;> cases z' <;> simp_all [St.rank]
      rcases hz with rfl | rfl
      · have hz' : z' = q2 ∨ z' = q3 := by cases z' <;> simp_all [St.rank]
        rcases hz' with rfl | rfl
        · exact improves_q0_q2.2 heq.ge
        · exact improves_q0_q2.2 (heq ▸ winning_nested (by decide))
      · have : z' = q3 := by cases z' <;> simp_all [St.rank]
        subst this
        exact improves_q1_q2.2 (heq ▸ winning_nested (by decide))
  by_contra hne
  rcases lt_trichotomy z.rank z'.rank with hlt | heq | hgt
  · exact key z z' hlt h
  · exact hne (by cases z <;> cases z' <;> simp_all [St.rank])
  · exact key z' z hgt h.symm

/-- Pairs that are reachable nonaccepting, or have accepting objective state. -/
def invariant : Mem → St → Bool
  | s, q0 => true
  | t, q1 => true
  | s, q2 => true
  | _, q3 => true
  | _, _ => false

/-- The displayed transitions preserve the reachable set until acceptance. -/
theorem invariant_step :
    ∀ ms z x, invariant ms z = true → invariant (memStep ms x) (objStep z x) = true := by
  decide

theorem invariant_eval {ms : Mem} {z : St} (h : invariant ms z = true) (u : List Letter) :
    invariant (mem.eval ms u) (obj.evalFrom z u) = true := by
  induction u generalizing ms z with
  | nil => exact h
  | cons x u ih => exact ih (invariant_step ms z x h)

theorem invariant_of_reachable {ms : Mem} {z : St} (h : Reachable obj mem ms z) :
    invariant ms z = true := by
  obtain ⟨u, hu, hz⟩ := h
  rw [← hu, ← hz]
  exact invariant_eval (ms := s) (z := q0) rfl u

theorem reachable_s_q0 : Reachable obj mem s q0 := ⟨[], rfl, rfl⟩

theorem reachable_t_q1 : Reachable obj mem t q1 := ⟨[b], rfl, rfl⟩

theorem reachable_s_q2 : Reachable obj mem s q2 := ⟨[a], rfl, rfl⟩

/-- The reachable nonaccepting pairs are exactly `(s,0)`, `(t,1)` and `(s,2)`. -/
theorem reachable_nonaccepting_iff (ms : Mem) (z : St) :
    Reachable obj mem ms z ∧ z ∉ obj.accept ↔
      (ms = s ∧ z = q0) ∨ (ms = t ∧ z = q1) ∨ (ms = s ∧ z = q2) := by
  constructor
  · rintro ⟨hr, hz⟩
    have hinv := invariant_of_reachable hr
    have hz' : z ≠ q3 := hz
    cases ms <;> cases z <;> simp_all [invariant]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨reachable_s_q0, not_accept (by decide)⟩
    · exact ⟨reachable_t_q1, not_accept (by decide)⟩
    · exact ⟨reachable_s_q2, not_accept (by decide)⟩

/-- The pairs of the global adjacent pair `(0,1)` never lie in one fiber. -/
theorem not_same_fiber_q0_q1 (ms : Mem) :
    ¬ (Reachable obj mem ms q0 ∧ Reachable obj mem ms q1) := by
  rintro ⟨h0, h1⟩
  have := invariant_of_reachable h0
  have := invariant_of_reachable h1
  cases ms <;> simp_all [invariant]

/-- The pairs of the global adjacent pair `(1,2)` never lie in one fiber. -/
theorem not_same_fiber_q1_q2 (ms : Mem) :
    ¬ (Reachable obj mem ms q1 ∧ Reachable obj mem ms q2) := by
  rintro ⟨h1, h2⟩
  have := invariant_of_reachable h1
  have := invariant_of_reachable h2
  cases ms <;> simp_all [invariant]

/-- The lower endpoint of a lasso and its upper endpoint lie in the same fiber. -/
theorem badPair_reachable_upper {ms : Mem} {z z' : St} (h : BadPair obj mem ms z z') :
    Reachable obj mem ms z' := by
  obtain ⟨⟨u, hu, hz⟩, _, _, w, hw, hzw, _⟩ := h
  refine ⟨u ++ w, ?_, ?_⟩
  · rw [Memory.eval_append, hu, hw]
  · rw [DFA.eval, DFA.evalFrom_of_append]
    change obj.evalFrom (obj.eval u) w = z'
    rw [hz, hzw]

/-- No lasso uses the global adjacent pair `(0,1)`. -/
theorem no_badPair_q0_q1 (ms : Mem) : ¬ BadPair obj mem ms q0 q1 := fun h =>
  not_same_fiber_q0_q1 ms ⟨h.1, badPair_reachable_upper h⟩

/-- No lasso uses the global adjacent pair `(1,2)`. -/
theorem no_badPair_q1_q2 (ms : Mem) : ¬ BadPair obj mem ms q1 q2 := fun h =>
  not_same_fiber_q1_q2 ms ⟨h.1, badPair_reachable_upper h⟩

/-- The upper state of the global adjacent pair `(2,3)` is accepting. -/
theorem q3_accepting : q3 ∈ obj.accept := rfl

theorem no_badPair_q2_q3 (ms : Mem) : ¬ BadPair obj mem ms q2 q3 := fun h =>
  h.2.2.1 q3_accepting

/-- The test restricted to global adjacent pairs `(0,1)`, `(1,2)`, `(2,3)` finds no lasso. -/
theorem globalAdjacent_test_passes (ms : Mem) (z z' : St) (hadj : z'.rank = z.rank + 1) :
    ¬ BadPair obj mem ms z z' := by
  cases z <;> cases z' <;> simp [St.rank] at hadj
  · exact no_badPair_q0_q1 ms
  · exact no_badPair_q1_q2 ms
  · exact no_badPair_q2_q3 ms

/-- The word `a` witnesses the lasso condition (1) for `(s,0,2)`. -/
theorem badPair_s_q0_q2 : BadPair obj mem s q0 q2 :=
  ⟨reachable_s_q0, improves_q0_q2, not_accept (by decide), [a], rfl, rfl, rfl⟩

theorem not_progressConsistent : ¬ ProgressConsistent obj mem :=
  badPair_s_q0_q2.not_progressConsistent obj_absorbing

/-- In the fiber of `s`, the reachable predecessor of `2` is `0`, that is `b_s(2) = 0`. -/
theorem reachablePredecessor_s_q0_q2 : ReachablePredecessor obj mem s q0 q2 := by
  refine ⟨reachable_s_q0, improves_q0_q2, ?_⟩
  intro r hr hrq
  have hinv := invariant_of_reachable hr
  cases r with
  | q0 => exact subset_rfl
  | q1 => simp [invariant] at hinv
  | q2 => exact (hrq.2 subset_rfl).elim
  | q3 => exact (hrq.2 (winning_nested (by decide))).elim

/-- The reachable predecessor test detects the violation at `(s, 2)` with the word `a`. -/
theorem predecessor_test_detects :
    ReachablePredecessor obj mem s q0 q2 ∧ Reachable obj mem s q2 ∧ q2 ∉ obj.accept ∧
      mem.eval s [a] = s ∧ obj.evalFrom q0 [a] = q2 ∧ obj.evalFrom q2 [a] = q2 :=
  ⟨reachablePredecessor_s_q0_q2, reachable_s_q2, not_accept (by decide), rfl, rfl, rfl⟩

end GlobalExample

end ProgressFibers
