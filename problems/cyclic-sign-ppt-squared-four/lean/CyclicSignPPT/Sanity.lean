import CyclicSignPPT.Statement
import CyclicSignPPT.Psd

/-! # Checks of the definitions -/

set_option autoImplicit false

namespace CyclicSignPPT

open Matrix
open scoped ComplexOrder

/-- The signed cyclic permutations are orthogonal. -/
theorem signedShift_mul_transpose (k : ZMod 4) (ε : ZMod 4 → ℤˣ) :
    signedShift k ε * (signedShift k ε)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h : ∀ m, signedShift k ε i m * (signedShift k ε)ᵀ m j =
      if m = i - k then (if i = j then 1 else 0) else 0 := by
    intro m
    simp only [signedShift, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hm : m = i - k
    · subst hm
      by_cases hij : i = j
      · subst hij
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      · simp [hij, Ne.symm hij]
    · have : i ≠ m + k := fun h => hm (by rw [h, add_sub_cancel_right])
      simp [hm, this]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The shift without signs moves the basis vector `j` to `j + k`. -/
theorem signedShift_single (k i j : ZMod 4) :
    signedShift k 1 i j = if i = j + k then 1 else 0 := by
  simp [signedShift]

/-- The map `X ↦ tr X · 1`. -/
noncomputable def traceMap : Mat →ₗ[ℂ] Mat :=
  (Matrix.traceLinearMap (ZMod 4) ℂ ℂ).smulRight 1

theorem traceMap_apply (X : Mat) : traceMap X = X.trace • (1 : Mat) := rfl

theorem traceMap_covariant : CyclicSignCovariant traceMap := by
  intro k ε X
  have h : (signedShift k ε)ᵀ * signedShift k ε = 1 :=
    mul_eq_one_comm.1 (signedShift_mul_transpose k ε)
  rw [traceMap_apply, traceMap_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    signedShift_mul_transpose, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem choi_traceMap : choi traceMap = 1 := by
  ext x y
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := y
  rw [choi, Matrix.of_apply, traceMap_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Matrix.trace_single_eq_of_ne]

theorem partialTranspose_one : partialTranspose 1 = 1 := by
  ext x y
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := y
  simp only [partialTranspose, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, eq_comm (a := l)]

theorem traceMap_ppt : IsPPT traceMap := by
  rw [IsPPT, choi_traceMap, partialTranspose_one]
  exact ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one⟩

/-- The identity is covariant and not PPT. -/
theorem id_covariant : CyclicSignCovariant LinearMap.id := fun _ _ _ => rfl

theorem id_not_ppt : ¬ IsPPT LinearMap.id := by
  intro h
  have h1 := psd_minor h.2 (0, 1) (1, 0)
  have e1 : partialTranspose (choi LinearMap.id) (0, 1) (1, 0) = 1 := by
    simp [partialTranspose, choi]
  have e2 : partialTranspose (choi LinearMap.id) (0, 1) (0, 1) = 0 := by
    simp [partialTranspose, choi, Matrix.single_apply, (by decide : ¬ (0 : ZMod 4) = 1)]
  rw [e1, e2] at h1
  norm_num at h1

/-- The identity composed with itself is not entanglement breaking (from the probe of the
statement reader). -/
theorem id_not_eb : ¬ EntanglementBreaking (LinearMap.id ∘ₗ LinearMap.id) := by
  rintro ⟨n, v, w, h⟩
  have h00 := h 0 1 0 1
  simp only [choi, Matrix.of_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Matrix.single_apply] at h00
  have hz : ∀ r, v r 0 * w r 1 = 0 := by
    have e : ∑ r, ((‖v r 0 * w r 1‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have : ∀ r, v r 0 * w r 1 * star (v r 0 * w r 1) = ((‖v r 0 * w r 1‖ ^ 2 : ℝ) : ℂ) := by
        intro r
        rw [Complex.star_def, Complex.mul_conj']
        push_cast
        rfl
      rw [← Finset.sum_congr rfl fun r _ => this r, ← h00]
      simp [(by decide : ¬ (0 : ZMod 4) = 1)]
    rw [← Complex.ofReal_sum] at e
    have e' := Complex.ofReal_eq_zero.1 e
    intro r
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => by positivity)).1 e' r
      (Finset.mem_univ r)
    simpa using this
  have h01 := h 0 0 1 1
  simp only [choi, Matrix.of_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Matrix.single_apply] at h01
  have : ∑ r, v r 0 * w r 0 * star (v r 1 * w r 1) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    rcases mul_eq_zero.1 (hz r) with h | h <;> simp [h]
  rw [this] at h01
  simp at h01

/-- Covariant maps and PPT maps exist: the hypotheses of `Statement` hold for some maps. -/
theorem main_witness : ∃ Φ Ψ : Mat →ₗ[ℂ] Mat, ∃ (_ : CyclicSignCovariant Φ)
    (_ : CyclicSignCovariant Ψ) (_ : IsPPT Φ) (_ : IsPPT Ψ), True :=
  ⟨traceMap, traceMap, traceMap_covariant, traceMap_covariant, traceMap_ppt, traceMap_ppt, trivial⟩

end CyclicSignPPT
