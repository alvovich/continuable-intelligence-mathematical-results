import APQuadratic.Main
import APQuadratic.ErrorExponent
import APQuadratic.Line

/-!
# The definitions on simple objects

The sets of the two classes are closed and convex (`IsCPSet.convex`, `IsCPSet.isClosed`), nearest
points of such sets are unique (`IsNearest.unique`), a nearest point exists, and sequences of cyclic
projections exist from every starting point. In dimension two the right exponent for quadratic
functions is `1 / 2`.
-/

set_option autoImplicit false

namespace APQuadratic

open Finset

/-- Nearest points exist for nonempty sets of this kind. -/
theorem exists_isNearest {d n : ℕ} {S : Set (E n)} (hS : IsCPSet d S) (hne : S.Nonempty)
    (x : E n) : ∃ y, IsNearest S x y := by
  obtain ⟨y, hy, h⟩ := hS.isClosed.exists_infDist_eq_dist hne x
  refine ⟨y, hy, fun z hz => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← h]
  exact Metric.infDist_le_dist_of_mem hz

/-- Sequences of cyclic projections exist from every starting point. -/
theorem exists_isCyclic {d n m : ℕ} (C : Fin (m + 1) → Set (E n)) (hC : ∀ i, IsCPSet d (C i))
    (hne : ∀ i, (C i).Nonempty) (x₀ : E n) : ∃ x : ℕ → E n, x 0 = x₀ ∧ IsCyclic C x := by
  choose f hf using fun i x => exists_isNearest (hC i) (hne i) x
  exact ⟨fun k => Nat.rec x₀ (fun k x => f (Fin.ofNat (m + 1) k) x) k, rfl, fun k => hf _ _⟩

/-- The right exponent for quadratic functions in dimension two. -/
theorem right_exponent_two (θ : ℝ) : ValidExponent 2 IsConvexQuadraticSet θ ↔ θ ≤ 1 / 2 := by
  have h := main 2 θ le_rfl
  have e : (1 : ℝ) / ((2 : ℝ) ^ 2 - 2) = 1 / 2 := by norm_num
  rwa [e] at h

/-- All hypotheses of `Statement` hold together for a half-plane. -/
theorem hypotheses_quadratic : ∃ (n : ℕ) (_ : ℝ) (_ : 2 ≤ n) (m : ℕ) (C : Fin (m + 1) → Set (E n))
    (_ : ∀ i, IsConvexQuadraticSet (C i)) (_ : (⋂ i, C i).Nonempty) (x : ℕ → E n)
    (_ : IsCyclic C x) (k : ℕ), 1 ≤ k := by
  have hB := isConvexQuadraticSet_setB 1
  have hne : (setB 1).Nonempty := ⟨base 0 1 0, base_mem 0 1 0⟩
  obtain ⟨x, -, hx⟩ := exists_isCyclic (m := 0) (fun _ => setB 1) (fun _ => hB.isCPSet)
    (fun _ => hne) 0
  refine ⟨2, 0, le_rfl, 0, fun _ => setB 1, fun _ => hB, ?_, x, hx, 1, le_rfl⟩
  rwa [Set.iInter_const]

/-- All hypotheses of `StatementDegree` hold together for a half-plane. -/
theorem hypotheses_polynomial : ∃ (n d : ℕ) (_ : ℝ) (_ : 2 ≤ n) (_ : 2 ≤ d) (m : ℕ)
    (C : Fin (m + 1) → Set (E n)) (_ : ∀ i, IsConvexPolynomialSet d (C i))
    (_ : (⋂ i, C i).Nonempty) (x : ℕ → E n) (_ : IsCyclic C x) (k : ℕ), 1 ≤ k := by
  have hB := isConvexPolynomialSet_setB 3 1 (by norm_num)
  have hne : (setB 1).Nonempty := ⟨base 0 1 0, base_mem 0 1 0⟩
  obtain ⟨x, -, hx⟩ := exists_isCyclic (m := 0) (fun _ => setB 1) (fun _ => hB.isCPSet)
    (fun _ => hne) 0
  refine ⟨2, 3, 0, le_rfl, by norm_num, 0, fun _ => setB 1, fun _ => hB, ?_, x, hx, 1, le_rfl⟩
  rwa [Set.iInter_const]

/-- The side condition of `Statement` holds for a dimension. -/
theorem main_witness : ∃ (n : ℕ) (_ : ℝ) (_ : 2 ≤ n), True := ⟨2, 0, le_rfl, trivial⟩

/-- The side conditions of `StatementDegree` hold for a dimension and a degree. -/
theorem main_degree_witness : ∃ (n d : ℕ) (_ : ℝ) (_ : 2 ≤ n) (_ : 2 ≤ d), True :=
  ⟨2, 3, 0, le_rfl, by norm_num, trivial⟩

/-- The side conditions of `StatementExact` hold for a dimension and a degree. -/
theorem main_exact_witness : ∃ (n m : ℕ) (_ : 2 ≤ n) (_ : 1 ≤ m), True :=
  ⟨2, 1, le_rfl, le_rfl, trivial⟩

/-- The side conditions of `StatementErrorBound` hold for a dimension and a degree. -/
theorem main_error_witness : ∃ (n d : ℕ) (_ : ℝ) (_ : 1 ≤ n) (_ : 2 ≤ d), True :=
  ⟨1, 2, 0, le_rfl, le_rfl, trivial⟩

end APQuadratic
