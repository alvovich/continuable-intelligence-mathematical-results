import ProgressFibers.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Relation

/-!
# Universality by cycles, and the quotient by finite right languages

A state has universal winning language exactly when no cycle outside the accepting set is
reachable from it along paths outside that set. After good-prefix normalization, equality of
finite right languages is a transition congruence with well-defined acceptance; the quotient
automaton preserves every winning language and separates states by their winning languages.
-/

namespace ProgressFibers

open Set Relation

variable {A Q M : Type*}

section Universality

/-- An edge between two states outside the accepting set. -/
def OutsideEdge (D : DFA A Q) (x y : Q) : Prop :=
  x ∉ D.accept ∧ y ∉ D.accept ∧ ∃ a, D.step x a = y

theorem exists_word_of_reflTransGen {D : DFA A Q} {x y : Q}
    (h : ReflTransGen (OutsideEdge D) x y) : ∃ u, D.evalFrom x u = y := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hyz ih =>
    obtain ⟨u, rfl⟩ := ih
    obtain ⟨-, -, a, rfl⟩ := hyz
    exact ⟨u ++ [a], by rw [DFA.evalFrom_append_singleton]⟩

theorem exists_word_of_transGen {D : DFA A Q} {x y : Q}
    (h : TransGen (OutsideEdge D) x y) : ∃ w, w ≠ [] ∧ D.evalFrom x w = y ∧ x ∉ D.accept := by
  induction h with
  | single hxy =>
    obtain ⟨hx, -, a, rfl⟩ := hxy
    exact ⟨[a], List.cons_ne_nil _ _, rfl, hx⟩
  | tail _ hyz ih =>
    obtain ⟨w, -, rfl, hx⟩ := ih
    obtain ⟨-, -, a, rfl⟩ := hyz
    exact ⟨w ++ [a], by simp, by rw [DFA.evalFrom_append_singleton], hx⟩

theorem initialSegment_succ (x : ℕ → A) (n : ℕ) :
    initialSegment x (n + 1) = initialSegment x n ++ [x n] := by
  rw [prefix_add]
  simp [initialSegment, List.ofFn_succ]

/-- A reachable cycle outside the accepting set gives a stream that never reaches acceptance;
any stream that never reaches acceptance gives such a cycle by finiteness. -/
theorem winning_eq_univ_iff_no_cycle [Finite Q] {D : DFA A Q} (hD : Absorbing D) (p : Q) :
    winning D p = univ ↔
      ¬ ∃ c, ReflTransGen (OutsideEdge D) p c ∧ TransGen (OutsideEdge D) c c := by
  constructor
  · rintro huniv ⟨c, hpc, hcc⟩
    obtain ⟨u, hu⟩ := exists_word_of_reflTransGen hpc
    obtain ⟨w, hw, hcw, hc⟩ := exists_word_of_transGen hcc
    have hwin : prepend u (periodic w hw) ∈ winning D p := huniv ▸ mem_univ _
    rw [winning_prepend_iff hD, hu, periodic_winning_iff hD c w hw] at hwin
    obtain ⟨n, hn⟩ := hwin
    have hfix (k : ℕ) : D.evalFrom c (blocks w k) = c := by
      induction k with
      | zero => rfl
      | succ k ih => rw [blocks_succ, DFA.evalFrom_of_append, ih, hcw]
    exact hc (hfix n ▸ hn)
  · intro hno
    by_contra hne
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).mp hne
    let r (n : ℕ) : Q := D.evalFrom p (initialSegment x n)
    have hr (n : ℕ) : r n ∉ D.accept := fun h => hx ⟨n, h⟩
    have hrs (n : ℕ) : r (n + 1) = D.step (r n) (x n) := by
      simp only [r, initialSegment_succ, DFA.evalFrom_append_singleton]
    have hedge (n : ℕ) : OutsideEdge D (r n) (r (n + 1)) :=
      ⟨hr n, hr (n + 1), x n, (hrs n).symm⟩
    have hpath (i k : ℕ) : ReflTransGen (OutsideEdge D) (r i) (r (i + k)) := by
      induction k with
      | zero => exact ReflTransGen.refl
      | succ k ih => exact ih.tail (hedge (i + k))
    have hcyc (i k : ℕ) : TransGen (OutsideEdge D) (r i) (r (i + k + 1)) :=
      TransGen.tail' (hpath i k) (hedge (i + k))
    have hr0 : r 0 = p := rfl
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite r
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      refine hno ⟨r i, hr0 ▸ (Nat.zero_add i ▸ hpath 0 i), ?_⟩
      exact heq ▸ hcyc i k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      refine hno ⟨r j, hr0 ▸ (Nat.zero_add j ▸ hpath 0 j), ?_⟩
      exact heq.symm ▸ hcyc j k

end Universality

section Quotient

/-- Equality of finite right languages in the good-prefix automaton. -/
def rightSetoid (D : DFA A Q) : Setoid Q where
  r p q := ∀ u : List A, (goodPrefixDFA D).evalFrom p u ∈ (goodPrefixDFA D).accept ↔
    (goodPrefixDFA D).evalFrom q u ∈ (goodPrefixDFA D).accept
  iseqv := ⟨fun _ _ => Iff.rfl, fun h u => (h u).symm, fun h₁ h₂ u => (h₁ u).trans (h₂ u)⟩

/-- After normalization, equal finite right languages mean equal winning languages. -/
theorem rightSetoid_iff {D : DFA A Q} (hD : Absorbing D) (p q : Q) :
    (rightSetoid D).r p q ↔ winning D p = winning D q := by
  constructor
  · intro h
    exact Subset.antisymm ((goodPrefix_finite_order_iff hD p q).mp fun u => (h u).mp)
      ((goodPrefix_finite_order_iff hD q p).mp fun u => (h u).mpr)
  · intro h u
    exact ⟨(goodPrefix_finite_order_iff hD p q).mpr h.le u,
      (goodPrefix_finite_order_iff hD q p).mpr h.ge u⟩

/-- Equality of finite right languages is a transition congruence. -/
theorem rightSetoid_step {D : DFA A Q} {p q : Q} (h : (rightSetoid D).r p q) (a : A) :
    (rightSetoid D).r (D.step p a) (D.step q a) :=
  fun u => h (a :: u)

/-- Acceptance is constant on classes. -/
theorem rightSetoid_accept {D : DFA A Q} {p q : Q} (h : (rightSetoid D).r p q) :
    p ∈ (goodPrefixDFA D).accept ↔ q ∈ (goodPrefixDFA D).accept :=
  h []

/-- The class of a state in the quotient. -/
def cls (D : DFA A Q) (p : Q) : Quotient (rightSetoid D) :=
  Quotient.mk (rightSetoid D) p

/-- The quotient of the good-prefix automaton by equality of finite right languages. -/
def quotientDFA (D : DFA A Q) : DFA A (Quotient (rightSetoid D)) where
  step x a := Quotient.map (fun p => D.step p a) (fun _ _ h => rightSetoid_step h a) x
  start := cls D D.start
  accept := {x | Quotient.lift (fun p => p ∈ (goodPrefixDFA D).accept)
    (fun _ _ h => propext (rightSetoid_accept h)) x}

theorem quotient_start (D : DFA A Q) : (quotientDFA D).start = cls D D.start := rfl

theorem quotient_step (D : DFA A Q) (p : Q) (a : A) :
    (quotientDFA D).step (cls D p) a = cls D (D.step p a) := rfl

theorem mem_quotient_accept (D : DFA A Q) (p : Q) :
    cls D p ∈ (quotientDFA D).accept ↔ p ∈ (goodPrefixDFA D).accept := Iff.rfl

theorem quotient_evalFrom (D : DFA A Q) (p : Q) (u : List A) :
    (quotientDFA D).evalFrom (cls D p) u = cls D (D.evalFrom p u) := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih => exact ih (D.step p a)

theorem quotient_eval (D : DFA A Q) (u : List A) :
    (quotientDFA D).eval u = cls D (D.eval u) :=
  quotient_evalFrom D D.start u

/-- The quotient keeps the winning language of every state. -/
theorem winning_quotient {D : DFA A Q} (hD : Absorbing D) (p : Q) :
    winning (quotientDFA D) (cls D p) = winning D p := by
  rw [← winning_goodPrefix hD p]
  ext x
  change (∃ n, (quotientDFA D).evalFrom (cls D p) (initialSegment x n) ∈ _) ↔ _
  simp only [quotient_evalFrom, mem_quotient_accept]
  rfl

/-- The quotient preserves the objective. -/
theorem winning_quotient_start {D : DFA A Q} (hD : Absorbing D) :
    winning (quotientDFA D) (quotientDFA D).start = winning D D.start :=
  winning_quotient hD D.start

theorem quotient_absorbing {D : DFA A Q} (hD : Absorbing D) : Absorbing (quotientDFA D) := by
  intro x hx a
  induction x using Quotient.inductionOn with
  | h p => exact goodPrefix_absorbing hD p hx a

/-- The quotient identifies two states exactly when their winning languages agree. -/
theorem cls_eq_iff {D : DFA A Q} (hD : Absorbing D) (p q : Q) :
    cls D p = cls D q ↔ winning D p = winning D q := by
  rw [cls, cls, Quotient.eq]
  exact rightSetoid_iff hD p q

/-- Distinct states of the quotient have distinct winning languages. -/
theorem quotient_residualSeparated {D : DFA A Q} (hD : Absorbing D) :
    ResidualSeparated (quotientDFA D) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | h p =>
    induction y using Quotient.inductionOn with
    | h q =>
      have h' : winning (quotientDFA D) (cls D p) = winning (quotientDFA D) (cls D q) := h
      rw [winning_quotient hD, winning_quotient hD] at h'
      exact (cls_eq_iff hD p q).mpr h'

/-- Progress consistency is the same for the automaton and for its quotient. -/
theorem progressConsistent_quotient_iff {D : DFA A Q} (hD : Absorbing D) (m : Memory A M) :
    ProgressConsistent (quotientDFA D) m ↔ ProgressConsistent D m := by
  simp only [ProgressConsistent, Improves, quotient_eval, quotient_start, winning_quotient hD]

/-- The reduction of Section 3: Lemma 1 applies to every absorbing finite automaton through
its quotient, without assuming separation by residuals. -/
theorem progressConsistent_iff_no_badPair_quotient [Finite Q] {D : DFA A Q}
    (hD : Absorbing D) (m : Memory A M) :
    ProgressConsistent D m ↔ ∀ s x y, ¬ BadPair (quotientDFA D) m s x y :=
  (progressConsistent_quotient_iff hD m).symm.trans
    (progressConsistent_iff_no_badPair (quotient_absorbing hD) (quotient_residualSeparated hD))

end Quotient

namespace NormalizationExample

open State

theorem winning_raw_r : winning raw r = univ :=
  eq_univ_of_forall fun x => ⟨1, by
    simp only [initialSegment, List.ofFn_succ, List.ofFn_zero]
    rfl⟩

theorem winning_raw_final : winning raw final = univ :=
  eq_univ_of_forall fun _ => ⟨0, rfl⟩

private theorem eval_no_a {z : State} (hz : z = p ∨ z = q) (x : ℕ → Bool) :
    ∀ n, (∀ j < n, x j = false) →
      raw.evalFrom z (initialSegment x n) = p ∨ raw.evalFrom z (initialSegment x n) = q := by
  intro n
  induction n with
  | zero => intro _; exact hz
  | succ n ih =>
    intro hx
    rw [initialSegment_succ, DFA.evalFrom_append_singleton, hx n (Nat.lt_succ_self n)]
    rcases ih (fun j hj => hx j (Nat.lt_succ_of_lt hj)) with h | h <;> rw [h] <;>
      exact Or.inr rfl

private theorem winning_pq_eq {z : State} (hz : z = p ∨ z = q) :
    winning raw z = {x | ∃ i, x i = true} := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    by_contra hno
    have hall : ∀ j < n, x j = false := fun j _ => by
      cases hxj : x j
      · rfl
      · exact (hno ⟨j, hxj⟩).elim
    rcases eval_no_a hz x n hall with h | h <;> rw [h] at hn <;> exact State.noConfusion hn
  · rintro ⟨i, hi⟩
    refine ⟨i + 2, ?_⟩
    rw [initialSegment_succ, initialSegment_succ, DFA.evalFrom_append_singleton,
      DFA.evalFrom_append_singleton, hi]
    generalize raw.evalFrom z (initialSegment x i) = t
    generalize x (i + 1) = c
    cases t <;> cases c <;> rfl

/-- From `p`, a stream wins exactly when it contains the letter `a`. -/
theorem winning_raw_p : winning raw p = {x | ∃ i, x i = true} := winning_pq_eq (Or.inl rfl)

/-- From `q`, a stream wins exactly when it contains the letter `a`. -/
theorem winning_raw_q : winning raw q = {x | ∃ i, x i = true} := winning_pq_eq (Or.inr rfl)

/-- Each strict semantic improvement leads to a state with universal winning language. -/
theorem improves_target_universal {z z' : State} (h : Improves raw z z') :
    winning raw z' = univ := by
  have hnon : winning raw z ≠ univ := fun he =>
    h.2 (by rw [he]; exact subset_univ _)
  cases z with
  | r => exact (hnon winning_raw_r).elim
  | final => exact (hnon winning_raw_final).elim
  | p =>
    cases z' with
    | p => exact (h.2 subset_rfl).elim
    | q => exact (h.2 (by rw [winning_raw_p, winning_raw_q])).elim
    | r => exact winning_raw_r
    | final => exact winning_raw_final
  | q =>
    cases z' with
    | p => exact (h.2 (by rw [winning_raw_p, winning_raw_q])).elim
    | q => exact (h.2 subset_rfl).elim
    | r => exact winning_raw_r
    | final => exact winning_raw_final

/-- Good-prefix normalization makes `r` accepting. -/
theorem goodPrefix_r_accepting : r ∈ (goodPrefixDFA raw).accept := winning_raw_r

/-- After normalization, `p` and `q` have equal finite right languages. -/
theorem goodPrefix_rightLanguage_p_q : (rightSetoid raw).r p q :=
  (rightSetoid_iff raw_absorbing p q).mpr raw_semantic_eq

/-- The quotient identifies `p` and `q`. -/
theorem quotient_identifies_p_q : cls raw p = cls raw q :=
  (cls_eq_iff raw_absorbing p q).mpr raw_semantic_eq

end NormalizationExample

end ProgressFibers
