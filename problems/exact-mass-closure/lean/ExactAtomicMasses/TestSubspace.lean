import ExactAtomicMasses.CompactMatrixLift
import OrderConvexMasses.MeasuredMinimality
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Finite coordinates of the original subspace of matrix tests -/

open Matrix Set MeasureTheory Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ExactAtomicMasses

open OrderConvexMasses
open MatrixMeasureSupport
attribute [local instance] ResolventParameters.matrixRealNormedSpace

variable {X n ι : Type*} [Fintype n]
local notation "Mat" => Matrix n n ℂ

private theorem pair_comm (A B : Mat) : pair A B = pair B A := by
  unfold pair
  rw [trace_mul_comm]

private theorem traceTest_add_left (A B f : X → Mat) :
    traceTest (A + B) f = traceTest A f + traceTest B f := by
  ext x
  change pair (A x + B x) (f x) = pair (A x) (f x) + pair (B x) (f x)
  rw [pair_comm (A x + B x), OrderConvexMasses.pair_add,
    pair_comm (f x) (A x), pair_comm (f x) (B x)]

private theorem traceTest_smul_left (r : ℝ) (A f : X → Mat) :
    traceTest (r • A) f = r • traceTest A f := by
  ext x
  change pair (r • A x) (f x) = r * pair (A x) (f x)
  rw [pair_comm, pair_smul, pair_comm (f x) (A x)]

variable [MeasurableSpace X] [DecidableEq n]

/-- A spanning family of tests recovers precisely the original positive representing measures. -/
theorem representsMeasured_subspace_iff_spanning (E : Submodule ℝ (X → Mat))
    (Λ : E →ₗ[ℝ] ℝ) (a : ι → E) (ha : Submodule.span ℝ (range a) = ⊤)
    (W : VectorMeasure X Mat) :
    RepresentsMeasured (fun F : E => F.val) (fun F => Λ F) W ↔
      RepresentsMeasured (fun i => (a i).val) (fun i => Λ (a i)) W := by
  constructor
  · rintro ⟨hp, f, hf, hw, h⟩
    exact ⟨hp, f, hf, hw, fun i => h (a i)⟩
  · rintro ⟨hp, f, hf, hw, h⟩
    refine ⟨hp, f, hf, hw, fun F => ?_⟩
    let σ := matrixTraceMeasure W hp
    have hF : F ∈ Submodule.span ℝ (range a) := ha.symm ▸ Submodule.mem_top
    apply Submodule.span_induction (p := fun F _ =>
        Integrable (traceTest F.val f) σ ∧ (∫ x, traceTest F.val f x ∂σ) = Λ F)
      _ _ _ _ hF
    · rintro _ ⟨i, rfl⟩
      exact h i
    · have hzero : traceTest (0 : X → Mat) f = 0 := by
        ext x
        simp [traceTest, pair]
      change Integrable (traceTest 0 f) σ ∧ (∫ x, traceTest 0 f x ∂σ) = Λ 0
      rw [hzero]
      simp
    · intro G H _ _ hG hH
      change Integrable (traceTest (G.val + H.val) f) σ ∧
        (∫ x, traceTest (G.val + H.val) f x ∂σ) = Λ (G + H)
      rw [traceTest_add_left, map_add]
      refine ⟨hG.1.add hH.1, ?_⟩
      change (∫ x, traceTest G.val f x + traceTest H.val f x ∂σ) = Λ G + Λ H
      rw [integral_add hG.1 hH.1, hG.2, hH.2]
    · intro r G _ hG
      change Integrable (traceTest (r • G.val) f) σ ∧
        (∫ x, traceTest (r • G.val) f x ∂σ) = Λ (r • G)
      rw [traceTest_smul_left, map_smul]
      refine ⟨hG.1.smul r, ?_⟩
      change (∫ x, r • traceTest G.val f x ∂σ) = r • Λ G
      rw [integral_smul, hG.2]

/-- Finite test coordinates including the stipulated normalizing test, on the same measures. -/
theorem linearMeasuredMass_eq_basis_with_normalizer (E : Submodule ℝ (X → Mat))
    (Λ : E →ₗ[ℝ] ℝ) (b : Basis ι ℝ E) (e : E) (x₀ : X) :
    LinearMeasuredMass E Λ x₀ =
      MeasuredMass (fun i : Option ι => (i.elim e b).val) (fun i => Λ (i.elim e b)) x₀ := by
  let a := fun i : Option ι => i.elim e b
  have ha : Submodule.span ℝ (range a) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro F ⟨i, rfl⟩
    exact ⟨some i, rfl⟩
  ext A
  exact exists_congr fun W => and_congr_left fun _ =>
    representsMeasured_subspace_iff_spanning E Λ a ha W

end ExactAtomicMasses
