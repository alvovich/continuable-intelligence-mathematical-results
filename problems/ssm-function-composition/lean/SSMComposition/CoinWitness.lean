import SSMComposition.CoinMain

set_option autoImplicit false

/-!
# The hypotheses of the statement on internal randomness are satisfiable
-/

namespace SSMComposition

theorem randomness_witness :
    (∃ (L N r : ℕ) (_ : 1 ≤ L) (_ : 1 ≤ N) (_ : 3 * N ≤ r * (L * (L + 1))), True) ∧
    (∃ (L N d m p : ℕ) (S : SSM L d m) (_ : 1 ≤ L) (_ : Solves S (composition N L))
      (_ : HasPrecision S (composition N L) p) (_ : S.IsDiagonal), True) ∧
    (∃ (L N : ℕ) (_ : 1 ≤ L) (_ : 2 ≤ N) (_ : L ^ 2 ≤ N), True) ∧ ∃ _ : ℕ, True := by
  obtain ⟨m, S, h0, h1, h2⟩ := diagonal_upper 2 4 (by omega) (by omega)
  exact ⟨⟨2, 4, 2, by omega, by omega, by omega, trivial⟩,
    ⟨2, 4, 4, m, _, S, by omega, h1, h2.hasPrecision, h0, trivial⟩,
    ⟨2, 4, by omega, by omega, by omega, trivial⟩, 0, trivial⟩

/-- Deterministic SSMs solving the task exist at every `L` and `N`, so the gaps are not vacuous. -/
theorem deterministic_exists (L N : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) :
    ∃ (d m p : ℕ) (S : SSM L d m), S.IsDiagonal ∧ Solves S (composition N L) ∧
      HasPrecision S (composition N L) p := by
  obtain ⟨m, S, h0, h1, h2⟩ := diagonal_upper L N hL hN
  exact ⟨N, m, _, S, h0, h1, h2.hasPrecision⟩

end SSMComposition
