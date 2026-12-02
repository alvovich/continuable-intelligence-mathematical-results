import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Nat

/-!
# Reachable predecessors for progress consistency

The comparison of states uses winning infinite continuations. A finite block
test for progress consistency then needs only the greatest reachable lower
residual in each memory state.
-/

namespace ProgressFibers

open Set

variable {A Q M : Type*}

/-- The first n letters of an infinite word. -/
def initialSegment (x : ℕ → A) (n : ℕ) : List A :=
  List.ofFn fun i : Fin n => x i

theorem prefix_add (x : ℕ → A) (m n : ℕ) :
    initialSegment x (m + n) = initialSegment x m ++ initialSegment (fun i => x (m + i)) n := by
  simp [initialSegment, List.ofFn_add, Fin.natAdd]

/-- Winning continuations from an objective state. -/
def winning (D : DFA A Q) (p : Q) : Set (ℕ → A) :=
  {x | ∃ n, D.evalFrom p (initialSegment x n) ∈ D.accept}

/-- Acceptance persists after any letter. -/
def Absorbing (D : DFA A Q) : Prop :=
  ∀ p ∈ D.accept, ∀ a, D.step p a ∈ D.accept

theorem accepts_append {D : DFA A Q} (hD : Absorbing D) {p : Q}
    {u : List A} (hu : D.evalFrom p u ∈ D.accept) (v : List A) :
    D.evalFrom p (u ++ v) ∈ D.accept := by
  rw [DFA.evalFrom_of_append]
  generalize D.evalFrom p u = q at hu ⊢
  induction v generalizing q with
  | nil => exact hu
  | cons a v ih => exact ih (D.step q a) (hD q hu a)

theorem accepts_later_prefix {D : DFA A Q} (hD : Absorbing D)
    (p : Q) (x : ℕ → A) {m n : ℕ} (hmn : m ≤ n)
    (hm : D.evalFrom p (initialSegment x m) ∈ D.accept) :
    D.evalFrom p (initialSegment x n) ∈ D.accept := by
  rw [← Nat.add_sub_of_le hmn, prefix_add]
  exact accepts_append hD hm _

/-- The stream formed by a finite prefix followed by an infinite tail. -/
def prepend (u : List A) (x : ℕ → A) (i : ℕ) : A :=
  if h : i < u.length then u[i] else x (i - u.length)

theorem prefix_prepend (u : List A) (x : ℕ → A) (n : ℕ) :
    initialSegment (prepend u x) (u.length + n) = u ++ initialSegment x n := by
  rw [prefix_add]
  congr 1
  · calc
      initialSegment (prepend u x) u.length = List.ofFn u.get := by
        unfold initialSegment
        congr 1
        funext i
        simp [prepend, i.isLt]
      _ = u := List.ofFn_get u
  · apply congrArg (fun y => initialSegment y n)
    funext i
    simp [prepend]

theorem winning_prepend_iff {D : DFA A Q} (hD : Absorbing D)
    (p : Q) (u : List A) (x : ℕ → A) :
    prepend u x ∈ winning D p ↔ x ∈ winning D (D.evalFrom p u) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := accepts_later_prefix hD p (prepend u x) (Nat.le_add_left n u.length) hn
    simpa only [prefix_prepend, DFA.evalFrom_of_append] using h
  · rintro ⟨n, hn⟩
    exact ⟨u.length + n, by simpa only [prefix_prepend, DFA.evalFrom_of_append] using hn⟩

theorem winning_mono_eval {D : DFA A Q} (hD : Absorbing D) {p q : Q}
    (hpq : winning D p ⊆ winning D q) (u : List A) :
    winning D (D.evalFrom p u) ⊆ winning D (D.evalFrom q u) := by
  intro x hx
  exact (winning_prepend_iff hD q u x).mp (hpq ((winning_prepend_iff hD p u x).mpr hx))

/-- Marking every state with all tails winning gives the good-prefix automaton. -/
def goodPrefixDFA (D : DFA A Q) : DFA A Q :=
  { D with accept := {p | winning D p = univ} }

theorem goodPrefix_absorbing {D : DFA A Q} (hD : Absorbing D) :
    Absorbing (goodPrefixDFA D) := by
  intro p hp a
  change winning D p = univ at hp
  change winning D (D.evalFrom p [a]) = univ
  apply eq_univ_of_forall
  intro x
  exact (winning_prepend_iff hD p [a] x).mp (hp ▸ mem_univ _)

theorem winning_goodPrefix {D : DFA A Q} (hD : Absorbing D) (p : Q) :
    winning (goodPrefixDFA D) p = winning D p := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    change winning D (D.evalFrom p (initialSegment x n)) = univ at hn
    have h := (winning_prepend_iff hD p (initialSegment x n) (fun i => x (n + i))).mpr
      (hn ▸ mem_univ _)
    have hword : prepend (initialSegment x n) (fun i => x (n + i)) = x := by
      funext i
      by_cases hi : i < n
      · simp [prepend, initialSegment, hi]
      · have heq : n + (i - n) = i := Nat.add_sub_of_le (Nat.le_of_not_gt hi)
        simp [prepend, initialSegment, hi, heq]
    rwa [hword] at h
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change winning D (D.evalFrom p (initialSegment x n)) = univ
    exact eq_univ_of_forall fun y => ⟨0, by simpa [initialSegment] using hn⟩

theorem good_prefix_iff_all_tails {D : DFA A Q} (hD : Absorbing D) (p : Q)
    (u : List A) :
    (goodPrefixDFA D).evalFrom p u ∈ (goodPrefixDFA D).accept ↔
      ∀ x, prepend u x ∈ winning D p := by
  change winning D (D.evalFrom p u) = univ ↔ _
  constructor
  · intro h x
    exact (winning_prepend_iff hD p u x).mpr (h ▸ mem_univ _)
  · intro h
    exact eq_univ_of_forall fun x => (winning_prepend_iff hD p u x).mp (h x)

/-- Finite right languages give exactly the semantic order after good-prefix normalization. -/
theorem goodPrefix_finite_order_iff {D : DFA A Q} (hD : Absorbing D) (p q : Q) :
    (∀ u : List A, (goodPrefixDFA D).evalFrom p u ∈ (goodPrefixDFA D).accept →
      (goodPrefixDFA D).evalFrom q u ∈ (goodPrefixDFA D).accept) ↔
      winning D p ⊆ winning D q := by
  constructor
  · intro h x hx
    rw [← winning_goodPrefix hD p] at hx
    rw [← winning_goodPrefix hD q]
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, h (initialSegment x n) hn⟩
  · intro h u hu
    exact (good_prefix_iff_all_tails hD q u).mpr fun x =>
      h ((good_prefix_iff_all_tails hD p u).mp hu x)

/-- A finite block repeated n times. -/
def blocks (w : List A) (n : ℕ) : List A :=
  (List.replicate n w).flatten

theorem blocks_succ (w : List A) (n : ℕ) : blocks w (n + 1) = blocks w n ++ w := by
  simp [blocks, List.replicate_add]

/-- An infinite periodic word with the given nonempty block. -/
def periodic (w : List A) (hw : w ≠ []) (i : ℕ) : A :=
  w[i % w.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hw))

theorem prefix_periodic_blocks (w : List A) (hw : w ≠ []) (n : ℕ) :
    initialSegment (periodic w hw) (n * w.length) = blocks w n := by
  induction n with
  | zero => simp [initialSegment, blocks]
  | succ n ih =>
    rw [Nat.succ_mul, prefix_add, ih, blocks_succ]
    congr 1
    calc
      initialSegment (fun i => periodic w hw (n * w.length + i)) w.length = List.ofFn w.get := by
        unfold initialSegment
        congr 1
        funext i
        have hm : (n * w.length + (i : ℕ)) % w.length = i := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        simp [periodic, hm]
      _ = w := List.ofFn_get w

theorem periodic_winning_iff {D : DFA A Q} (hD : Absorbing D)
    (p : Q) (w : List A) (hw : w ≠ []) :
    periodic w hw ∈ winning D p ↔ ∃ n, D.evalFrom p (blocks w n) ∈ D.accept := by
  constructor
  · rintro ⟨n, hn⟩
    have hlen : 1 ≤ w.length := List.length_pos_iff.mpr hw
    have hle : n ≤ n * w.length := by
      simpa using Nat.mul_le_mul_left n hlen
    have h := accepts_later_prefix hD p (periodic w hw) hle hn
    exact ⟨n, by simpa only [prefix_periodic_blocks] using h⟩
  · rintro ⟨n, hn⟩
    exact ⟨n * w.length, by simpa only [prefix_periodic_blocks] using hn⟩

/-- Chromatic memory updates and their initial state. -/
structure Memory (A M : Type*) where
  step : M → A → M
  start : M

/-- Evaluation in the memory structure. -/
def Memory.eval (m : Memory A M) (s : M) (u : List A) : M :=
  u.foldl m.step s

theorem Memory.eval_append (m : Memory A M) (s : M) (u v : List A) :
    m.eval s (u ++ v) = m.eval (m.eval s u) v := List.foldl_append

/-- The objective states reached jointly with a fixed memory state. -/
def Reachable (D : DFA A Q) (m : Memory A M) (s : M) (p : Q) : Prop :=
  ∃ u, m.eval m.start u = s ∧ D.eval u = p

/-- Strict inclusion of the winning continuation languages. -/
def Improves (D : DFA A Q) (p q : Q) : Prop :=
  winning D p ⊆ winning D q ∧ ¬ winning D q ⊆ winning D p

/-- Progress consistency, in the infinite-word form of Definition 11. -/
def ProgressConsistent (D : DFA A Q) (m : Memory A M) : Prop :=
  ∀ (u w : List A) (hw : w ≠ []),
    m.eval (m.eval m.start u) w = m.eval m.start u →
    Improves D (D.eval u) (D.eval (u ++ w)) →
    prepend u (periodic w hw) ∈ winning D D.start

/-- A lasso witnessing failure of progress consistency, as in Lemma 25. -/
def BadPair (D : DFA A Q) (m : Memory A M) (s : M) (p q : Q) : Prop :=
  Reachable D m s p ∧ Improves D p q ∧ q ∉ D.accept ∧
  ∃ w, m.eval s w = s ∧ D.evalFrom p w = q ∧ D.evalFrom q w = q

/-- A greatest strictly lower residual in the reachable memory fiber. -/
def ReachablePredecessor (D : DFA A Q) (m : Memory A M) (s : M) (p q : Q) : Prop :=
  Reachable D m s p ∧ Improves D p q ∧
    ∀ r, Reachable D m s r → Improves D r q → winning D r ⊆ winning D p

/-- The automaton identifies states exactly by their winning continuation languages. -/
def ResidualSeparated (D : DFA A Q) : Prop := Function.Injective (winning D)

/-- A lasso gives a violation using the prefix and one nonempty loop block. -/
theorem BadPair.not_progressConsistent {D : DFA A Q} {m : Memory A M}
    (hD : Absorbing D) {s : M} {p q : Q} (hbad : BadPair D m s p q) :
    ¬ ProgressConsistent D m := by
  rintro h
  obtain ⟨⟨u, hum, hud⟩, himp, hq, w, hwm, hpw, hqw⟩ := hbad
  have hw : w ≠ [] := by
    intro hw
    subst w
    change p = q at hpw
    subst q
    exact himp.2 Subset.rfl
  have hwin := h u w hw (by rw [hum]; exact hwm) (by
    rw [show D.eval (u ++ w) = q by
      rw [DFA.eval, DFA.evalFrom_of_append]
      change D.evalFrom (D.eval u) w = q
      rw [hud, hpw], hud]
    exact himp)
  have htail := (winning_prepend_iff hD D.start u _).mp hwin
  change periodic w hw ∈ winning D (D.eval u) at htail
  rw [hud] at htail
  obtain ⟨n, hn⟩ := (periodic_winning_iff hD p w hw).mp htail
  cases n with
  | zero =>
    have hp : p ∈ D.accept := hn
    apply hq
    rw [← hpw]
    exact accepts_append hD (u := []) hp w
  | succ n =>
    have hperiod (k : ℕ) : D.evalFrom p (blocks w (k + 1)) = q := by
      induction k with
      | zero => simpa [blocks] using hpw
      | succ k ih => rw [blocks_succ, DFA.evalFrom_of_append, ih, hqw]
    exact hq (hperiod n ▸ hn)

private theorem monotone_orbit_has_fixed_index {D : DFA A Q} [Finite Q]
    (hD : Absorbing D) (hsep : ResidualSeparated D) (p : Q) (w : List A)
    (hprogress : Improves D p (D.evalFrom p w)) :
    ∃ n, D.evalFrom p (blocks w n) = D.evalFrom p (blocks w (n + 1)) := by
  let := Fintype.ofFinite Q
  let f (n : ℕ) := D.evalFrom p (blocks w n)
  have hf (n : ℕ) : f (n + 1) = D.evalFrom (f n) w := by
    simp only [f, blocks_succ, DFA.evalFrom_of_append]
  have hstep (n : ℕ) : winning D (f n) ⊆ winning D (f (n + 1)) := by
    induction n with
    | zero => simpa [f, blocks] using hprogress.1
    | succ n ih =>
      simpa only [← hf n, ← hf (n + 1)] using winning_mono_eval hD ih w
  have hm : Monotone (fun n => winning D (f n)) := monotone_nat_of_le_succ hstep
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card Q + 1) => f k) (by simp)
  have forward (i j : ℕ) (hlt : i < j) (he : f i = f j) : ∃ n, f n = f (n + 1) := by
    refine ⟨i, hsep (Subset.antisymm (hstep i) ?_)⟩
    exact he ▸ hm (show i + 1 ≤ j from hlt)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact forward i j hlt heq
  · exact forward j i hlt heq.symm

/-- The finite lasso characterization, with actual infinite-word residuals. -/
theorem progressConsistent_iff_no_badPair {D : DFA A Q} [Finite Q] {m : Memory A M}
    (hD : Absorbing D) (hsep : ResidualSeparated D) :
    ProgressConsistent D m ↔ ∀ s p q, ¬ BadPair D m s p q := by
  constructor
  · intro h s p q hbad
    exact hbad.not_progressConsistent hD h
  · intro hnobad u w hw hloop himp
    classical
    by_contra hlose
    let s := m.eval m.start u
    let p := D.eval u
    let f (n : ℕ) := D.evalFrom p (blocks w n)
    have hf (n : ℕ) : f (n + 1) = D.evalFrom (f n) w := by
      simp only [f, blocks_succ, DFA.evalFrom_of_append]
    have hi : Improves D p (D.evalFrom p w) := by
      change Improves D (D.eval u) (D.evalFrom (D.eval u) w)
      simpa only [DFA.eval, DFA.evalFrom_of_append] using himp
    have hfix : ∃ n, f n = f (n + 1) := monotone_orbit_has_fixed_index hD hsep p w hi
    let n := Nat.find hfix
    have hn : f n = f (n + 1) := Nat.find_spec hfix
    have hnpos : 0 < n := by
      by_contra! hz
      have hz' : n = 0 := Nat.eq_zero_of_le_zero hz
      have heq : p = D.evalFrom p w := by simpa [hz', f, blocks] using hn
      exact hi.2 (heq ▸ Subset.rfl)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
    have hneq : f k ≠ f (k + 1) := Nat.find_min hfix (by omega)
    have hstep (j : ℕ) : winning D (f j) ⊆ winning D (f (j + 1)) := by
      induction j with
      | zero => simpa [f, blocks] using hi.1
      | succ j ih =>
        simpa only [← hf j, ← hf (j + 1)] using winning_mono_eval hD ih w
    have hstrict : Improves D (f k) (f (k + 1)) :=
      ⟨hstep k, fun hrev => hneq (hsep (Subset.antisymm (hstep k) hrev))⟩
    have hnonaccept : f (k + 1) ∉ D.accept := by
      intro h
      exact hlose ((winning_prepend_iff hD D.start u _).mpr
        ((periodic_winning_iff hD p w hw).mpr ⟨k + 1, h⟩))
    have hmem (j : ℕ) : m.eval s (blocks w j) = s := by
      induction j with
      | zero => rfl
      | succ j ih => rw [blocks_succ, Memory.eval_append, ih]; exact hloop
    apply hnobad s (f k) (f (k + 1))
    refine ⟨⟨u ++ blocks w k, ?_, ?_⟩, hstrict, hnonaccept, w, hloop,
      (hf k).symm, ?_⟩
    · exact (m.eval_append _ _ _).trans (hmem k)
    · exact DFA.evalFrom_of_append _ _ _ _
    · rw [← hf]
      have hn' : f (k + 1) = f (k + 1 + 1) := by simpa only [hk] using hn
      exact hn'.symm

/-- Monotonicity transports a bad pair to the greatest reachable lower residual. -/
theorem badPair_at_predecessor {D : DFA A Q} {m : Memory A M}
    (hD : Absorbing D) (hsep : ResidualSeparated D) {s : M} {r p q : Q}
    (hbad : BadPair D m s r q) (hpred : ReachablePredecessor D m s p q) :
    BadPair D m s p q := by
  obtain ⟨hr, hrq, hn, w, hwm, hrw, hqw⟩ := hbad
  obtain ⟨hp, hpq, hgreat⟩ := hpred
  have hlow := winning_mono_eval hD (hgreat r hr hrq) w
  have hhigh := winning_mono_eval hD hpq.1 w
  rw [hrw] at hlow
  rw [hqw] at hhigh
  exact ⟨hp, hpq, hn, w, hwm, hsep (Subset.antisymm hhigh hlow), hqw⟩

/-- The reduced test works whenever each nonempty reachable lower fiber has a greatest member. -/
theorem progressConsistent_iff_predecessor_test {D : DFA A Q} [Finite Q] {m : Memory A M}
    (hD : Absorbing D) (hsep : ResidualSeparated D)
    (hmax : ∀ s r q, Reachable D m s r → Improves D r q →
      ∃ p, ReachablePredecessor D m s p q) :
    ProgressConsistent D m ↔ ∀ s p q, ReachablePredecessor D m s p q → ¬ BadPair D m s p q := by
  rw [progressConsistent_iff_no_badPair hD hsep]
  constructor
  · intro h s p q _
    exact h s p q
  · intro h s r q hr
    obtain ⟨p, hp⟩ := hmax s r q hr.1 hr.2.1
    exact h s p q hp (badPair_at_predecessor hD hsep hr hp)

/-- A finite, totally ordered lower fiber has a greatest residual. -/
theorem exists_predecessor_of_total_lower_fiber {D : DFA A Q} [Finite Q] {m : Memory A M}
    {s : M} {r q : Q} (hr : Reachable D m s r) (hrq : Improves D r q)
    (htotal : ∀ p p', Reachable D m s p → Improves D p q →
      Reachable D m s p' → Improves D p' q →
      winning D p ⊆ winning D p' ∨ winning D p' ⊆ winning D p) :
    ∃ p, ReachablePredecessor D m s p q := by
  classical
  let := Fintype.ofFinite Q
  let lower : Finset Q := Finset.univ.filter fun p => Reachable D m s p ∧ Improves D p q
  have hm (p : Q) : p ∈ lower ↔ Reachable D m s p ∧ Improves D p q := by simp [lower]
  have hne : lower.Nonempty := ⟨r, (hm r).mpr ⟨hr, hrq⟩⟩
  let included (p : Q) : Finset Q := lower.filter fun z => winning D z ⊆ winning D p
  obtain ⟨p, hp, hcard⟩ := Finset.exists_max_image lower (fun p => (included p).card) hne
  refine ⟨p, (hm p).mp hp |>.1, (hm p).mp hp |>.2, ?_⟩
  intro x hx hxq
  rcases htotal x p hx hxq ((hm p).mp hp).1 ((hm p).mp hp).2 with h | h
  · exact h
  · by_contra hn
    have hs : included p ⊆ included x := by
      intro z hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz₁, hz₂.trans h⟩
    have hxmem : x ∈ lower := (hm x).mpr ⟨hx, hxq⟩
    have ht : included p ⊂ included x := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hs, ?_⟩
      intro heq
      have hxx : x ∈ included x := Finset.mem_filter.mpr ⟨hxmem, Subset.rfl⟩
      exact hn (Finset.mem_filter.mp (heq ▸ hxx : x ∈ included p)).2
    exact (not_lt_of_ge (hcard x hxmem)) (Finset.card_lt_card ht)

/-- Totality only within each reachable lower fiber suffices for the reduced test. -/
theorem progressConsistent_iff_total_lower_fiber_test {D : DFA A Q} [Finite Q]
    {m : Memory A M} (hD : Absorbing D) (hsep : ResidualSeparated D)
    (htotal : ∀ s q p p', Reachable D m s p → Improves D p q →
      Reachable D m s p' → Improves D p' q →
      winning D p ⊆ winning D p' ∨ winning D p' ⊆ winning D p) :
    ProgressConsistent D m ↔ ∀ s p q, ReachablePredecessor D m s p q → ¬ BadPair D m s p q :=
  progressConsistent_iff_predecessor_test hD hsep fun s _ q hr hrq =>
    exists_predecessor_of_total_lower_fiber hr hrq (fun p p' => htotal s q p p')

/-- Under total residual inclusion, one reachable predecessor per upper state suffices. -/
theorem progressConsistent_iff_total_order_test {D : DFA A Q} [Finite Q] {m : Memory A M}
    (hD : Absorbing D) (hsep : ResidualSeparated D)
    (htotal : ∀ p q, winning D p ⊆ winning D q ∨ winning D q ⊆ winning D p) :
    ProgressConsistent D m ↔ ∀ s p q, ReachablePredecessor D m s p q → ¬ BadPair D m s p q :=
  progressConsistent_iff_predecessor_test hD hsep fun _ _ _ hr hrq =>
    exists_predecessor_of_total_lower_fiber hr hrq (fun p p' _ _ _ _ => htotal p p')

/-- The exact graph-search test with a jointly reachable, nonaccepting upper state. -/
theorem progressConsistent_iff_reachable_predecessor_test {D : DFA A Q} [Finite Q]
    {m : Memory A M} (hD : Absorbing D) (hsep : ResidualSeparated D)
    (hmax : ∀ s r q, Reachable D m s r → Improves D r q →
      ∃ p, ReachablePredecessor D m s p q) :
    ProgressConsistent D m ↔
      ∀ s p q, ReachablePredecessor D m s p q → Reachable D m s q → q ∉ D.accept →
        ¬ ∃ w, m.eval s w = s ∧ D.evalFrom p w = q ∧ D.evalFrom q w = q := by
  rw [progressConsistent_iff_predecessor_test hD hsep hmax]
  constructor
  · intro h s p q hp _ hn hw
    exact h s p q hp ⟨hp.1, hp.2.1, hn, hw⟩
  · intro h s p q hp hbad
    obtain ⟨⟨u, hum, hud⟩, _, hn, w, hwm, hpw, hqw⟩ := hbad
    have hreach : Reachable D m s q := by
      refine ⟨u ++ w, ?_, ?_⟩
      · rw [Memory.eval_append, hum, hwm]
      · simp only [DFA.eval, DFA.evalFrom_of_append]
        change D.evalFrom (D.eval u) w = q
        rw [hud, hpw]
    exact h s p q hp hreach hn ⟨w, hwm, hpw, hqw⟩

namespace NormalizationExample

inductive State where
  | p | q | r | final
  deriving DecidableEq

open State

/-- True is the letter a and false is the letter b. -/
def raw : DFA Bool State where
  start := p
  accept := {final}
  step
    | p, true => r
    | p, false => q
    | q, true => final
    | q, false => q
    | r, _ => final
    | final, _ => final

theorem raw_absorbing : Absorbing raw := by
  intro z hz a
  have hz' : z = final := hz
  subst z
  rfl

private def Paired (z z' : State) : Prop :=
  z = z' ∨ (z = p ∧ z' = q) ∨ (z = r ∧ z' = final)

private theorem paired_step {z z' : State} (h : Paired z z') (a : Bool) :
    Paired (raw.step z a) (raw.step z' a) := by
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (congrArg (fun t => raw.step t a) h)
  · cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl rfl

private theorem paired_eval {z z' : State} (h : Paired z z') (u : List Bool) :
    Paired (raw.evalFrom z u) (raw.evalFrom z' u) := by
  induction u generalizing z z' with
  | nil => exact h
  | cons a u ih => exact ih (paired_step h a)

/-- The raw finite right languages are strictly ordered. -/
theorem raw_finite_strict :
    (∀ u, raw.evalFrom p u ∈ raw.accept → raw.evalFrom q u ∈ raw.accept) ∧
    ∃ u, raw.evalFrom q u ∈ raw.accept ∧ raw.evalFrom p u ∉ raw.accept := by
  constructor
  · intro u hu
    have hz : raw.evalFrom p u = final := hu
    rcases paired_eval (Or.inr (Or.inl ⟨rfl, rfl⟩) : Paired p q) u with he | ⟨hp, _⟩ | ⟨hr, _⟩
    · exact he ▸ hu
    · cases hz.symm.trans hp
    · cases hz.symm.trans hr
  · exact ⟨[true], rfl, State.noConfusion⟩

/-- Despite the strict finite comparison, p and q have the same winning streams. -/
theorem raw_semantic_eq : winning raw p = winning raw q := by
  apply Subset.antisymm
  · rintro x ⟨n, hn⟩
    exact ⟨n, raw_finite_strict.1 _ hn⟩
  · rintro x ⟨n, hn⟩
    have hz : raw.evalFrom q (initialSegment x n) = final := hn
    rcases paired_eval (Or.inr (Or.inl ⟨rfl, rfl⟩) : Paired p q)
      (initialSegment x n) with he | ⟨_, hq⟩ | ⟨hr, _⟩
    · exact ⟨n, he.symm ▸ hn⟩
    · cases hz.symm.trans hq
    · refine ⟨n + 1, ?_⟩
      rw [prefix_add, DFA.evalFrom_of_append, hr]
      have hsingle : initialSegment (fun i => x (n + i)) 1 = [x n] := by
        simp [initialSegment, List.ofFn_succ]
      rw [hsingle]
      rfl

/-- The block b gives a raw lasso that fails the required semantic strictness. -/
theorem false_raw_witness :
    raw.evalFrom p [false] = q ∧ raw.evalFrom q [false] = q ∧ q ∉ raw.accept ∧
      ¬ Improves raw p q := by
  refine ⟨rfl, rfl, State.noConfusion, ?_⟩
  intro h
  exact h.2 (raw_semantic_eq ▸ Subset.rfl)

private theorem raw_r_universal : winning raw r = univ := by
  apply eq_univ_of_forall
  intro x
  refine ⟨1, ?_⟩
  simp only [initialSegment, List.ofFn_succ, List.ofFn_zero]
  rfl

private theorem raw_final_universal : winning raw final = univ :=
  eq_univ_of_forall fun _ => ⟨0, rfl⟩

private theorem raw_improvement_wins {z z' : State} (h : Improves raw z z') :
    winning raw z' = univ := by
  have hnon : winning raw z ≠ univ := fun he =>
    h.2 (by rw [he]; exact subset_univ _)
  cases z with
  | r => exact (hnon raw_r_universal).elim
  | final => exact (hnon raw_final_universal).elim
  | p =>
    cases z' with
    | p => exact (h.2 Subset.rfl).elim
    | q => exact (false_raw_witness.2.2.2 h).elim
    | r => exact raw_r_universal
    | final => exact raw_final_universal
  | q =>
    cases z' with
    | p => exact (h.2 (by rw [raw_semantic_eq])).elim
    | q => exact (h.2 Subset.rfl).elim
    | r => exact raw_r_universal
    | final => exact raw_final_universal

/-- Even trivial memory satisfies semantic progress consistency in this example. -/
theorem raw_progressConsistent (m : Memory Bool Unit) : ProgressConsistent raw m := by
  intro u w hw _ h
  apply (winning_prepend_iff raw_absorbing raw.start u _).mpr
  have hwhole : prepend w (periodic w hw) = periodic w hw := by
    funext i
    by_cases hi : i < w.length
    · simp [prepend, periodic, hi, Nat.mod_eq_of_lt hi]
    · have hie : i - w.length + w.length = i := Nat.sub_add_cancel (Nat.le_of_not_gt hi)
      have hmod : (i - w.length) % w.length = i % w.length := by
        nth_rw 2 [← hie]
        simp
      simp [prepend, periodic, hi, hmod]
  rw [← hwhole]
  apply (winning_prepend_iff raw_absorbing (raw.eval u) w _).mpr
  change periodic w hw ∈ winning raw (raw.evalFrom (raw.eval u) w)
  have hwin := raw_improvement_wins h
  rw [DFA.eval, DFA.evalFrom_of_append] at hwin
  change winning raw (raw.evalFrom (raw.eval u) w) = univ at hwin
  rw [hwin]
  exact mem_univ _

end NormalizationExample

end ProgressFibers
