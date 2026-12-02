import ExactAtomicMasses.MeasuredLift

/-! # Atomic reduction preserving the full marked matrix mass -/

open Set Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ExactAtomicMasses

open OrderConvexMasses

variable {X n J : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype n] [DecidableEq n] [Nonempty n] [Finite J]

local notation "Mat" => Matrix n n ℂ

open scoped Classical in
/-- A positive representing matrix measure can be replaced by finitely many atoms
preserving every moment and the entire mass at the marked singleton. -/
theorem exists_exact_marked_cubature (H : J → X → Mat) (j₀ : J) (x₀ : X)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ x, ε • (1 : Mat) ≤ H j₀ x)
    {y : J → ℝ} (hy : 0 < y j₀) {W : VectorMeasure X Mat}
    (hW : RepresentsMeasured H y W) :
    ∃ (k : ℕ) (x : Fin k → X) (A : Fin k → Mat),
      (∀ i, (A i).PosSemidef) ∧ (∀ j, ∑ i, pair (H j (x i)) (A i) = y j) ∧
      (∑ i, if x i = x₀ then A i else 0) = W {x₀} := by
  classical
  have h := scaled_exactMass_mem_convexHull H j₀ x₀ hε he hy hW
  obtain ⟨I, _, w, v, hw, _, hv, hsum⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose q hq using hv
  let c := y j₀
  let D (i : I) : Mat := outer (q i).2.val
  let M (i : I) : Mat := (c * (w i * (pair (H j₀ (q i).1) (D i))⁻¹)) • D i
  have hz (i : I) : 0 ≤ (pair (H j₀ (q i).1) (D i))⁻¹ :=
    inv_nonneg.mpr (pair_outer_positive hε (he (q i).1) (q i).2.property).le
  have hM (i : I) : (M i).PosSemidef :=
    (posSemidef_vecMulVec_self_star _).smul (mul_nonneg hy.le (mul_nonneg (hw i) (hz i)))
  change ∀ i, markedLift H j₀ x₀ (q i).1 (D i) = v i at hq
  have hm (j : J) : (∑ i, pair (H j (q i).1) (M i)) = y j := by
    have hs := congrArg (fun p : (J → ℝ) × Mat => p.1 j) hsum
    have heval (i : I) : (w i • v i).1 j =
        w i * ((pair (H j₀ (q i).1) (D i))⁻¹ * pair (H j (q i).1) (D i)) := by
      rw [← hq i]
      rfl
    simp only [Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, smul_eq_mul] at hs
    rw [show (∑ i, pair (H j (q i).1) (M i)) = c * ∑ i, (w i • v i).1 j by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [heval, show M i = _ from rfl, pair_smul]
      ring]
    rw [hs, mul_inv_cancel_left₀ hy.ne']
  have hsingleton : (∑ i, if (q i).1 = x₀ then M i else 0) = W {x₀} := by
    have hs := congrArg Prod.snd hsum
    simp only [Prod.snd_sum, Prod.smul_snd] at hs
    calc
      (∑ i, if (q i).1 = x₀ then M i else 0) = c • ∑ i, w i • (v i).2 := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hq i]
        by_cases hx : (q i).1 = x₀
        · simp [M, markedLift, normalLift, liftedValue, hx, smul_smul]
        · simp [markedLift, normalLift, liftedValue, hx]
      _ = W {x₀} := by rw [hs, smul_smul, mul_inv_cancel₀ hy.ne', one_smul]
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => (q (e.symm i)).1, M ∘ e.symm, fun i => hM (e.symm i), ?_, ?_⟩
  · intro j
    exact (e.symm.sum_comp (fun i => pair (H j (q i).1) (M i))).trans (hm j)
  · exact (e.symm.sum_comp (fun i => if (q i).1 = x₀ then M i else 0)).trans hsingleton

end ExactAtomicMasses
