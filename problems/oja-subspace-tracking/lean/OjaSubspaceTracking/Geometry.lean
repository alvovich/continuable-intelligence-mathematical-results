import OjaSubspaceTracking.Tracking
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Topology.MetricSpace.HausdorffDistance

open WithLp Matrix
open scoped Matrix.Norms.Frobenius

namespace OjaSubspaceTracking

variable {r s : Type*} [Fintype r] [Fintype s]

private theorem column_norm {i : Type*} [Fintype i] (x : EuclideanSpace ℂ i) :
    ‖Matrix.replicateCol Unit (ofLp x)‖ = ‖x‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, PiLp.norm_eq_of_L2]
  simp [Matrix.replicateCol_apply]

/-- The Euclidean norm of a matrix-vector product is bounded by the Frobenius norm. -/
theorem norm_mulVec_le_frobenius (Z : Matrix s r ℂ) (x : EuclideanSpace ℂ r) :
    ‖toLp 2 (Z.mulVec (ofLp x))‖ ≤ ‖Z‖ * ‖x‖ := by
  have h : Matrix.replicateCol Unit (Z.mulVec (ofLp x)) =
      Z * Matrix.replicateCol Unit (ofLp x) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, Matrix.replicateCol_apply, dotProduct]
  rw [← column_norm (toLp 2 (Z.mulVec (ofLp x))), ofLp_toLp, h, ← column_norm x]
  exact Matrix.frobenius_norm_mul _ _

/-- The image of a graph vector has a specific comparison vector in the image of the top
coordinate plane. Its distance is bounded by the graph norm and frame condition number. -/
theorem graph_vector_distance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s) →L[ℂ] E)
    (J : E →L[ℂ] WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s))
    (hJP : ∀ v, J (P v) = v) (Z : Matrix s r ℂ) (x : EuclideanSpace ℂ r) :
    let w := toLp 2 (x, toLp 2 (Z.mulVec (ofLp x)))
    let e := toLp 2 (x, (0 : EuclideanSpace ℂ s))
    ‖P w - P e‖ ≤ ‖P‖ * ‖J‖ * ‖Z‖ * ‖P w‖ := by
  dsimp only
  let y : EuclideanSpace ℂ s := toLp 2 (Z.mulVec (ofLp x))
  let w : WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s) := toLp 2 (x, y)
  let e : WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s) := toLp 2 (x, 0)
  change ‖P w - P e‖ ≤ _
  have hs : w - e = toLp 2 ((0 : EuclideanSpace ℂ r), y) := by
    apply (WithLp.equiv _ _).injective
    change (x - x, y - 0) = (0, y)
    simp
  have hw : ‖x‖ ≤ ‖w‖ := WithLp.norm_fst_le (EuclideanSpace ℂ r) w
  have hi : ‖w‖ ≤ ‖J‖ * ‖P w‖ := by simpa only [hJP] using J.le_opNorm (P w)
  calc
    ‖P w - P e‖ = ‖P (w - e)‖ := by rw [map_sub]
    _ ≤ ‖P‖ * ‖w - e‖ := P.le_opNorm _
    _ = ‖P‖ * ‖y‖ := by rw [hs, WithLp.norm_toLp_snd]
    _ ≤ ‖P‖ * (‖Z‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (norm_mulVec_le_frobenius Z x) (norm_nonneg _)
    _ ≤ ‖P‖ * (‖Z‖ * (‖J‖ * ‖P w‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hw.trans hi) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- The condition-number estimate as an inequality for distance to the leading plane. -/
theorem graph_plane_distance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s) →L[ℂ] E)
    (J : E →L[ℂ] WithLp 2 (EuclideanSpace ℂ r × EuclideanSpace ℂ s))
    (hJP : ∀ v, J (P v) = v) (Z : Matrix s r ℂ) (x : EuclideanSpace ℂ r) :
    let w := toLp 2 (x, toLp 2 (Z.mulVec (ofLp x)))
    let Eplus := Set.range (fun v : EuclideanSpace ℂ r ↦
      P (toLp 2 (v, (0 : EuclideanSpace ℂ s))))
    Metric.infDist (P w) Eplus ≤ ‖P‖ * ‖J‖ * ‖Z‖ * ‖P w‖ := by
  dsimp only
  have hx : P (toLp 2 (x, (0 : EuclideanSpace ℂ s))) ∈
      Set.range (fun v : EuclideanSpace ℂ r ↦ P (toLp 2 (v, (0 : EuclideanSpace ℂ s)))) :=
    ⟨x, rfl⟩
  exact (Metric.infDist_le_dist_of_mem hx).trans
    (by simpa only [dist_eq_norm] using graph_vector_distance P J hJP Z x)

end OjaSubspaceTracking
