import BorsukEleven.Main

/-!
# The definitions on simple objects

`projector u` is a symmetric idempotent matrix of trace one; the distance of two projectors is
`√(2 - 2⟨u,v⟩²)`, so the diameter is attained exactly at orthogonal lines. A cover by `m` sets gives
a cover by `m + 1` sets, so the least number of sets is well described by `HasSmallCover`. No single
set is enough.
-/

set_option autoImplicit false

namespace BorsukEleven

open Finset
open scoped InnerProductSpace

/-- The projectors are symmetric of trace one. -/
theorem projectorSet_subset {A : Matrix4} (hA : A ∈ projectorSet) :
    (∀ i j : Fin 4, A (i, j) = A (j, i)) ∧ ∑ i : Fin 4, A (i, i) = 1 := by
  obtain ⟨u, hu, rfl⟩ := hA
  refine ⟨fun i j => by rw [projector_apply, projector_apply, mul_comm], ?_⟩
  have h := sum_sq_of_norm hu
  simp only [projector_apply, Fin.sum_univ_four]
  linarith

/-- The projectors are idempotent. -/
theorem projector_idempotent {u : Vector4} (hu : ‖u‖ = 1) (i j : Fin 4) :
    ∑ k : Fin 4, projector u (i, k) * projector u (k, j) = projector u (i, j) := by
  have h := sum_sq_of_norm hu
  simp only [projector_apply, Fin.sum_univ_four]
  linear_combination (u i * u j) * h

/-- The distance `√2` is attained exactly at orthogonal lines. -/
theorem dist_eq_sqrt_two_iff {u v : Vector4} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (projector u) (projector v) = √2 ↔ ⟪u, v⟫_ℝ = 0 := by
  have h := dist_projector_sq u v hu hv
  constructor
  · intro h1
    rw [h1, Real.sq_sqrt (by norm_num)] at h
    have : ⟪u, v⟫_ℝ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · intro h1
    rw [h1] at h
    have h2 : dist (projector u) (projector v) ^ 2 = 2 := by rw [h]; norm_num
    rw [← h2, Real.sqrt_sq dist_nonneg]

/-- Covers may be padded. -/
theorem HasSmallCover.succ {Y : Set Matrix4} {m : ℕ} (h : HasSmallCover Y m)
    (hY : 0 < Metric.diam Y) :
    HasSmallCover Y (m + 1) := by
  obtain ⟨C, h1, h2, h3⟩ := h
  refine ⟨Fin.cons ∅ C, fun i => ?_, fun y hy => ?_, fun i => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using h1 i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h2 hy)
    exact Set.mem_iUnion.2 ⟨i.succ, by simpa using hi⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hY
    · simpa using h3 i

/-- One set is not enough. -/
theorem not_hasSmallCover_one : ¬ HasSmallCover projectorSet 1 := by
  rintro ⟨C, h1, h2, h3⟩
  have h : C 0 = projectorSet := by
    refine Set.Subset.antisymm (h1 0) fun y hy => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h2 hy)
    rwa [Subsingleton.elim i 0] at hi
  have := h3 0
  rw [h] at this
  exact lt_irrefl _ this

/-- The least number of sets of smaller diameter is at most eleven. -/
theorem borsukNumber_le :
    sInf {m | HasSmallCover projectorSet m} ≤ 11 ∧
      HasSmallCover projectorSet (sInf {m | HasSmallCover projectorSet m}) := by
  have h : 11 ∈ {m | HasSmallCover projectorSet m} := main.2
  exact ⟨Nat.sInf_le h, Nat.sInf_mem ⟨11, h⟩⟩

end BorsukEleven
