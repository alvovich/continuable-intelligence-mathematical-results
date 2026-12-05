import SSMComposition.Square
import SSMComposition.Width

set_option autoImplicit false

/-!
# The hypotheses of the statements are satisfiable
-/

namespace SSMComposition

theorem width_witness : (∃ (L N ρ : ℕ) (_ : 1 ≤ L) (_ : 1 ≤ N) (_ : N ≤ ρ ^ 16), True) ∧
    ∃ L : ℕ, ∃ (_ : 1 ≤ L), True :=
  ⟨⟨2, 3, 2, by omega, by omega, by norm_num, trivial⟩, 1, le_rfl, trivial⟩

theorem square_witness : ∃ k : ℕ,
    (∃ (N d m p : ℕ) (S : SSM (k + 1) d m) (_ : Solves S (booleanComposition N k))
      (_ : HasPrecision S (booleanComposition N k) p), True) ∧ ∃ (N : ℕ) (_ : 1 ≤ N), True := by
  obtain ⟨m, S, h1, h2⟩ := square_upper 1 9 3 (by omega) (by omega)
  exact ⟨1, ⟨9, 9, m, 1, S, h1, h2.hasPrecision, trivial⟩, 1, le_rfl, trivial⟩

theorem depth_witness : ∃ (K L N d m p : ℕ) (S : SSM L d m) (_ : 1 ≤ L) (_ : L ≤ K)
    (_ : Solves S (composition N K)) (_ : HasPrecision S (composition N K) p), True := by
  obtain ⟨m, S, h1, h2⟩ := width_upper 2 3 2 (by omega) (by omega) (by norm_num)
  exact ⟨5, 2, 3, _, m, _, S, by omega, by omega, h1, h2.hasPrecision, trivial⟩

theorem diagonal_witness :
    (∃ (K L N d m p : ℕ) (S : SSM L d m) (_ : S.IsDiagonal) (_ : 1 ≤ L) (_ : L ≤ K)
      (_ : Solves S (composition N K)) (_ : HasPrecision S (composition N K) p), True) ∧
    ∃ (L N : ℕ) (_ : 1 ≤ L) (_ : 1 ≤ N), True := by
  obtain ⟨m, S, h0, h1, h2⟩ := diagonal_upper 2 3 (by omega) (by omega)
  exact ⟨⟨2, 2, 3, 3, m, _, S, h0, by omega, le_rfl, h1, h2.hasPrecision, trivial⟩,
    1, 1, le_rfl, le_rfl, trivial⟩

end SSMComposition
