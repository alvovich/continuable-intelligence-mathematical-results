import SSMComposition.Statement

set_option autoImplicit false

/-!
# Internal randomness helps

A randomised SSM is a finite family of SSMs with the uniform law on the index; the decoder is fixed.
The statement: at `K = L` (as many functions as layers) randomised diagonal SSMs solve function
composition with resources that no deterministic SSM can have.
-/

namespace SSMComposition

/-- A randomised SSM (a uniformly random member of the finite family `S`) solves a task: with one
fixed decoder, on every instance the answer is right with probability at least `2 / 3`. -/
def SolvesRandomly {Ω : Type} [Fintype Ω] {L d m : ℕ} (S : Ω → SSM L d m) (T : Task) : Prop :=
  ∃ dec : (Fin m → ℝ) → ℕ, ∀ I, 2 * Fintype.card Ω ≤
    3 * (Finset.univ.filter fun ω => dec ((S ω).y (T.stream I) L T.length) = T.answer I).card

/-- Some randomised `L`-layer SSM of state dimension `d` with diagonal transitions, every member of
which has full precision `p`, solves the task. -/
def HasRandomDiagonal (L d p : ℕ) (T : Task) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (m : ℕ) (S : Ω → SSM L d m),
    (∀ ω, (S ω).IsDiagonal) ∧ (∀ ω, HasFullPrecision (S ω) T p) ∧ SolvesRandomly S T

/-- Internal randomness helps on the composition of `L` functions by `L` layers.
* Randomised diagonal SSMs of dimension `2 r + 2` with `log₂ N + 1` bits solve the task as soon as
  `3 N ≤ r L (L + 1)`.
* Every deterministic SSM solving the task satisfies `N ≤ 2 L (d² + d) p + 1`, and
  `N ≤ 4 L d p + 1` if its transitions are diagonal.
* Diagonal gap: if `2 ≤ N` and `L² ≤ N`, some randomised diagonal SSM with parameters `d`, `p` beats
  every deterministic diagonal one, with parameters `d'`, `p'`, by the factor
  `L / (80 (log₂ N + 1))`: `L d p ≤ 80 (log₂ N + 1) d' p'`.
* Unbounded gap: for every `C` there are `L` and `N` such that some randomised diagonal SSM with
  `d = 8` beats every deterministic SSM, with arbitrary transitions, by more than the factor `C`,
  both in `d p` and in `d² p`. -/
def RandomnessHelpsStatement : Prop :=
  (∀ L N r : ℕ, 1 ≤ L → 1 ≤ N → 3 * N ≤ r * (L * (L + 1)) →
    HasRandomDiagonal L (2 * r + 2) (Nat.log 2 N + 1) (composition N L)) ∧
  (∀ (L N d m p : ℕ) (S : SSM L d m), 1 ≤ L → Solves S (composition N L) →
    HasPrecision S (composition N L) p →
      N ≤ 2 * L * (d ^ 2 + d) * p + 1 ∧ (S.IsDiagonal → N ≤ 4 * L * d * p + 1)) ∧
  (∀ L N : ℕ, 1 ≤ L → 2 ≤ N → L ^ 2 ≤ N → ∃ d p : ℕ,
    HasRandomDiagonal L d p (composition N L) ∧
      ∀ (d' m' p' : ℕ) (S : SSM L d' m'), S.IsDiagonal → Solves S (composition N L) →
        HasPrecision S (composition N L) p' →
          L * (d * p) ≤ 80 * (Nat.log 2 N + 1) * (d' * p')) ∧
  ∀ C : ℕ, ∃ L N p : ℕ, 1 ≤ L ∧ 1 ≤ N ∧ HasRandomDiagonal L 8 p (composition N L) ∧
    ∀ (d' m' p' : ℕ) (S : SSM L d' m'), Solves S (composition N L) →
      HasPrecision S (composition N L) p' →
        C * (8 * p) < d' * p' ∧ C * (8 ^ 2 * p) < d' ^ 2 * p'

end SSMComposition
