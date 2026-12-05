import BCMPK11.K3.Sanity

/-!
# Lexicographically nondecreasing sequences in `{0,1}^ω` (Lemma 15 of the note)

Here "the note" is the accompanying note on Theorem R (same authors).

* `lex_stab`, `lex_limit`: a sequence `f : ℕ → (ℕ → Bool)` that is nondecreasing in the
  lexicographic order converges pointwise (every finite prefix is eventually constant) to a limit
  `α`, and `α` dominates every term.
* `eventually_eq_of_finite_true`: if the limit has no `true` from `K` on, the sequence is
  eventually equal to the limit.
* `infinite_true_of_frequently_lt` (used in Lemmas 17 and 18 of the note): if the sequence
  increases strictly at
  arbitrarily late steps, the limit has infinitely many `true`.
* `eventually_const_of_finite_lt` (used in Lemma 18 of the note): with finitely many strict
  increases the sequence
  is eventually constant.
-/

set_option autoImplicit false

namespace BCMPK3

/-- Every finite prefix of a lexicographically nondecreasing sequence is eventually constant. -/
theorem lex_stab (f : ℕ → ℕ → Bool) (hf : Monotone fun n => toLex (f n)) (L : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ j < L, f n j = f N j := by
  induction L with
  | zero => exact ⟨0, fun n _ j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨N, hN⟩ := ih
    -- From `N` on the prefix below `L` is fixed, so bit `L` is nondecreasing.
    have hbit : ∀ n m, N ≤ n → n ≤ m → f n L = true → f m L = true := by
      intro n m hn hnm hnL
      by_contra hmL
      have hlt : toLex (f m) < toLex (f n) := (lexLt_iff (f m) (f n)).2
        ⟨L, fun j hj => by rw [hN m (hn.trans hnm) j hj, hN n hn j hj], by simpa using hmL, hnL⟩
      exact absurd (hf hnm) (not_le.2 hlt)
    by_cases hex : ∃ n ≥ N, f n L = true
    · obtain ⟨n0, hn0, hn0L⟩ := hex
      refine ⟨n0, fun n hn j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · rw [hN n (hn0.trans hn) j hj, hN n0 hn0 j hj]
      · rw [hj, hbit n0 n hn0 hn hn0L, hn0L]
    · simp only [not_exists, not_and] at hex
      refine ⟨N, fun n hn j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact hN n hn j hj
      · rw [hj]
        have h1 := hex n hn
        have h2 := hex N le_rfl
        revert h1 h2
        cases f n L <;> cases f N L <;> decide

/-- **Lemma 15 of the note, first part.** A lexicographically nondecreasing sequence in `ℕ → Bool`
converges pointwise to a
limit `α` (every prefix of length `L` eventually agrees with `α`), and `α` is at least every
term. -/
theorem lex_limit (f : ℕ → ℕ → Bool) (hf : Monotone fun n => toLex (f n)) :
    ∃ α : ℕ → Bool, (∀ L, ∃ N, ∀ n ≥ N, ∀ j < L, f n j = α j) ∧
      ∀ n, toLex (f n) ≤ toLex α := by
  choose N hN using lex_stab f hf
  let α : ℕ → Bool := fun j => f (N (j + 1)) j
  have key : ∀ L j, j < L → f (N L) j = α j := by
    intro L j hj
    have h1 := hN L (max (N L) (N (j + 1))) (le_max_left _ _) j hj
    have h2 := hN (j + 1) (max (N L) (N (j + 1))) (le_max_right _ _) j (Nat.lt_succ_self j)
    rw [← h1, h2]
  have hconv : ∀ L, ∃ N', ∀ n ≥ N', ∀ j < L, f n j = α j :=
    fun L => ⟨N L, fun n hn j hj => by rw [hN L n hn j hj, key L j hj]⟩
  refine ⟨α, hconv, fun n => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨i, hi, hαi, hfi⟩ := (lexLt_iff _ _).1 hlt
  obtain ⟨N', hN'⟩ := hconv (i + 1)
  have hle := hf (le_max_left n N')
  have hlt' : toLex (f (max n N')) < toLex (f n) := (lexLt_iff _ _).2
    ⟨i, fun j hj => by rw [hN' _ (le_max_right _ _) j (by omega), hi j hj],
      by rw [hN' _ (le_max_right _ _) i (by omega)]; exact hαi, hfi⟩
  exact absurd hle (not_le.2 hlt')

/-- If the limit `α` has no `true` from `K` on and the terms agree with `α` below `K` from `N` on,
then the terms equal `α` from `N` on. -/
theorem eventually_eq_of_finite_true (f : ℕ → ℕ → Bool) (α : ℕ → Bool)
    (hdom : ∀ n, toLex (f n) ≤ toLex α) (K N : ℕ) (hK : ∀ j ≥ K, α j = false)
    (hN : ∀ n ≥ N, ∀ j < K, f n j = α j) : ∀ n ≥ N, f n = α := by
  classical
  intro n hn
  by_contra hne
  have hex : ∃ j, f n j ≠ α j := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hne (funext h)
  have hj : f n (Nat.find hex) ≠ α (Nat.find hex) := Nat.find_spec hex
  have hjmin : ∀ k < Nat.find hex, f n k = α k := fun k hk => by
    have := Nat.find_min hex hk
    simpa using this
  have hjK : K ≤ Nat.find hex := by
    by_contra h
    exact hj (hN n hn _ (by omega))
  have hαj := hK _ hjK
  have hfj : f n (Nat.find hex) = true := by
    revert hj
    rw [hαj]
    cases f n (Nat.find hex) <;> decide
  exact absurd (hdom n)
    (not_le.2 ((lexLt_iff _ _).2 ⟨Nat.find hex, fun k hk => (hjmin k hk).symm, hαj, hfj⟩))

/-- If a sequence with limit `α` (pointwise, dominating) increases strictly at arbitrarily late
steps, then `α` has infinitely many `true`. -/
theorem infinite_true_of_frequently_lt (f : ℕ → ℕ → Bool) (α : ℕ → Bool)
    (hconv : ∀ L, ∃ N, ∀ n ≥ N, ∀ j < L, f n j = α j)
    (hdom : ∀ n, toLex (f n) ≤ toLex α)
    (hfreq : ∀ N, ∃ n ≥ N, toLex (f n) < toLex (f (n + 1))) : {j | α j = true}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨K, hK⟩ := hfin.bddAbove
  obtain ⟨N, hN⟩ := hconv (K + 1)
  have hK' : ∀ j ≥ K + 1, α j = false := fun j hj => by
    by_contra h
    have := hK (show j ∈ {j | α j = true} by simpa using h)
    omega
  have heq := eventually_eq_of_finite_true f α hdom (K + 1) N hK' hN
  obtain ⟨n, hn, hlt⟩ := hfreq N
  rw [heq n hn, heq (n + 1) (by omega)] at hlt
  exact lt_irrefl _ hlt

/-- A lexicographically nondecreasing sequence with finitely many strict increases is eventually
constant. -/
theorem eventually_const_of_finite_lt (f : ℕ → ℕ → Bool) (hf : Monotone fun n => toLex (f n))
    (hfin : ¬ {n | toLex (f n) < toLex (f (n + 1))}.Infinite) : ∃ N, ∀ n ≥ N, f n = f N := by
  rw [Set.not_infinite] at hfin
  obtain ⟨K, hK⟩ := hfin.bddAbove
  refine ⟨K + 1, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hle := hf (Nat.le_succ n)
    have hnlt : ¬ toLex (f n) < toLex (f (n + 1)) := fun h => by
      have := hK (show n ∈ {n | toLex (f n) < toLex (f (n + 1))} from h)
      omega
    rw [← ih]
    exact toLex_inj.1 (le_antisymm (not_lt.1 hnlt) hle)

end BCMPK3
