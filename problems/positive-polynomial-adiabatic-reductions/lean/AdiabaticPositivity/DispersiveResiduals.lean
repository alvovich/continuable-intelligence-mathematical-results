import AdiabaticPositivity.DispersiveOperators

/-! # Actual dynamics and residuals on the fast-diagonal qubit algebra -/

namespace AdiabaticPositivity

open Matrix

theorem dispersiveT_projection :
    dispersiveT.comp coherenceProjection = dispersiveT ∧
    coherenceProjection.comp dispersiveT = dispersiveT := by
  constructor <;> apply LinearMap.ext <;> intro X <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [dispersiveT, coherenceProjection]

theorem dispersiveT_squared :
    dispersiveT.comp dispersiveT = (-4 : ℂ) • coherenceProjection := by
  apply LinearMap.ext
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dispersiveT, coherenceProjection, ← mul_assoc, ← pow_two] <;>
    ring_nf <;> simp [Complex.I_sq]

private theorem quartic_vector {t : ℝ} (X : Qubit) :
    t • dispersiveT (dispersiveY t X) - dispersiveS t (dispersiveG t X) =
      (-12 * t ^ 4) • coherenceProjection X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dispersiveT, coherenceProjection, dispersiveY, dispersiveS, dispersiveG,
      Complex.real_smul, Matrix.sub_apply] <;>
    ring_nf <;> simp [Complex.I_sq]

private theorem cubic_vector {t : ℝ} (X : Qubit) :
    -dispersiveY t X + t • dispersiveT (dispersiveS t X) - dispersiveY t (dispersiveG t X) =
      t ^ 3 • dispersiveT X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dispersiveT, coherenceProjection, dispersiveY, dispersiveS, dispersiveG,
      Complex.real_smul, Matrix.sub_apply, Matrix.add_apply] <;> ring

abbrev FastDiagonal := Qubit × Qubit

/-- Unit-rate reset to the uniform fast state plus the actual opposite commutators. -/
noncomputable def dispersiveDiagonalPlant (t : ℝ) : FastDiagonal →ₗ[ℂ] FastDiagonal :=
  let F : FastDiagonal →ₗ[ℂ] Qubit := LinearMap.fst ℂ Qubit Qubit
  let S : FastDiagonal →ₗ[ℂ] Qubit := LinearMap.snd ℂ Qubit Qubit
  let average := (1 / 2 : ℝ) • (F+S)
  average.prod average - LinearMap.id + t •
    ((dispersiveT.comp F).prod (-(dispersiveT.comp S)))

private theorem dispersiveDiagonalPlant_components (t : ℝ) (X : FastDiagonal) :
    dispersiveDiagonalPlant t X =
      ((1 / 2 : ℝ) • (X.1 + X.2) - X.1 + t • dispersiveT X.1,
        (1 / 2 : ℝ) • (X.1 + X.2) - X.2 - t • dispersiveT X.2) := by
  apply Prod.ext
  · rfl
  · change (1 / 2 : ℝ) • (X.1 + X.2) - X.2 + t • (-dispersiveT X.2) = _
    rw [smul_neg, sub_eq_add_neg]
    rfl

theorem actual_dispersive_sum (t : ℝ) (X : FastDiagonal) :
    (dispersiveDiagonalPlant t X).1 + (dispersiveDiagonalPlant t X).2 =
      t • dispersiveT (X.1-X.2) := by
  rw [dispersiveDiagonalPlant_components, map_sub, smul_sub]
  module

theorem actual_dispersive_difference (t : ℝ) (X : FastDiagonal) :
    (dispersiveDiagonalPlant t X).1 - (dispersiveDiagonalPlant t X).2 =
      -(X.1-X.2) + t • dispersiveT (X.1+X.2) := by
  rw [dispersiveDiagonalPlant_components, map_add, smul_add]
  module

noncomputable def dispersiveInjection (t : ℝ) : Qubit →ₗ[ℂ] FastDiagonal :=
  (dephasingInjectionBlock t (-1)).prod (dephasingInjectionBlock t 1)

noncomputable def dispersiveReduction (t : ℝ) : FastDiagonal →ₗ[ℂ] Qubit :=
  (LinearMap.id + (3 * t ^ 2) • coherenceProjection).comp
    (LinearMap.fst ℂ Qubit Qubit + LinearMap.snd ℂ Qubit Qubit)

theorem dispersiveInjection_acceptance {t : ℝ} (ht : 0 ≤ t) (hthird : t ≤ 1 / 3) :
    MatrixCP (dephasingInjectionBlock t (-1)) ∧ MatrixCP (dephasingInjectionBlock t 1) ∧
      ∀ X, ((dispersiveInjection t X).1).trace + ((dispersiveInjection t X).2).trace =
        X.trace := by
  refine ⟨dephasingInjectionBlock_cp ht hthird (-1) (by norm_num),
    dephasingInjectionBlock_cp ht hthird 1 (by norm_num), ?_⟩
  intro X
  change (dephasingInjectionBlock t (-1) X).trace + (dephasingInjectionBlock t 1 X).trace = _
  rw [dephasingInjectionBlock_trace, dephasingInjectionBlock_trace, ← add_smul]
  norm_num

private theorem dispersiveInjection_sum (t : ℝ) (X : Qubit) :
    (dispersiveInjection t X).1 + (dispersiveInjection t X).2 = dispersiveS t X := by
  change dephasingInjectionBlock t (-1) X + dephasingInjectionBlock t 1 X = _
  rw [dispersiveInjectionBlock_eq_first, dispersiveInjectionBlock_eq_second]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
  module

private theorem dispersiveInjection_difference (t : ℝ) (X : Qubit) :
    (dispersiveInjection t X).1 - (dispersiveInjection t X).2 = dispersiveY t X := by
  change dephasingInjectionBlock t (-1) X - dephasingInjectionBlock t 1 X = _
  rw [dispersiveInjectionBlock_eq_first, dispersiveInjectionBlock_eq_second]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
  module

theorem actual_dispersive_intertwining_residual (t : ℝ) (X : Qubit) :
    let W := dispersiveDiagonalPlant t (dispersiveInjection t X) -
      dispersiveInjection t (dispersiveG t X)
    W.1 + W.2 = (-12 * t ^ 4) • coherenceProjection X ∧
    W.1 - W.2 = t ^ 3 • dispersiveT X := by
  dsimp only
  constructor
  · change ((dispersiveDiagonalPlant t (dispersiveInjection t X)).1 -
        (dispersiveInjection t (dispersiveG t X)).1) +
      ((dispersiveDiagonalPlant t (dispersiveInjection t X)).2 -
        (dispersiveInjection t (dispersiveG t X)).2) = _
    rw [sub_add_sub_comm, actual_dispersive_sum, dispersiveInjection_sum,
      dispersiveInjection_difference, quartic_vector]
  · change ((dispersiveDiagonalPlant t (dispersiveInjection t X)).1 -
        (dispersiveInjection t (dispersiveG t X)).1) -
      ((dispersiveDiagonalPlant t (dispersiveInjection t X)).2 -
        (dispersiveInjection t (dispersiveG t X)).2) = _
    rw [sub_sub_sub_comm, actual_dispersive_difference, dispersiveInjection_sum,
      dispersiveInjection_difference, dispersiveInjection_difference]
    exact cubic_vector X

theorem actual_dispersive_inverse_residual (t : ℝ) (X : Qubit) :
    dispersiveReduction t (dispersiveInjection t X) - X =
      (-9 * t ^ 4) • coherenceProjection X := by
  change ((LinearMap.id : Qubit →ₗ[ℂ] Qubit) + (3 * t ^ 2) • coherenceProjection)
      ((dispersiveInjection t X).1 + (dispersiveInjection t X).2) - X = _
  rw [dispersiveInjection_sum]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dispersiveS, coherenceProjection, Complex.real_smul, Matrix.add_apply,
      Matrix.sub_apply] <;> ring

end AdiabaticPositivity
