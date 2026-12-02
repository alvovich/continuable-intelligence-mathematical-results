import OjaSubspaceTracking.Geometry
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Matrix Real Set Filter
open scoped Topology

namespace OjaSubspaceTracking

/-- A uniformly conditioned shear diagonalizes the moving rank-one example. -/
def shear (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; a, 1]

def shearModel (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; a, 0]

theorem shear_diagonalizes (a : ℂ) :
    shearModel a * shear a = shear a * shearModel 0 := by
  simp [shearModel, shear]

theorem shear_inverse (a : ℂ) : shear a * shear (-a) = 1 := by
  simp [shear, Matrix.one_fin_two]

theorem shear_gram_off_diagonal (a : ℂ) :
    ((shear a)ᴴ * shear a) 1 0 = a := by
  simp [shear, Matrix.mul_apply, Fin.sum_univ_two]

theorem shear_gram_differs {a b : ℂ} (h : a ≠ b) :
    (shear a)ᴴ * shear a ≠ (shear b)ᴴ * shear b := by
  intro he
  apply h
  simpa only [shear_gram_off_diagonal] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 0) he

/-- Independent rescalings of the eigenvectors preserve the change from zero to nonzero overlap. -/
theorem rescaled_shear_gram_differs {a : ℂ} (ha : a ≠ 0)
    (c₀ c₁ : Fin 2 → ℂ) (h₀ : c₁ 0 ≠ 0) (h₁ : c₁ 1 ≠ 0) :
    (shear 0 * Matrix.diagonal c₀)ᴴ * (shear 0 * Matrix.diagonal c₀) ≠
      (shear a * Matrix.diagonal c₁)ᴴ * (shear a * Matrix.diagonal c₁) := by
  have hentry (x : ℂ) (c : Fin 2 → ℂ) :
      ((shear x * Matrix.diagonal c)ᴴ * (shear x * Matrix.diagonal c)) 1 0 =
        star (c 1) * x * c 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((shear x)ᴴ), Matrix.diagonal_mul, Matrix.mul_diagonal]
    change star (c 1) * (((shear x)ᴴ * shear x) 1 0 * c 0) = _
    rw [shear_gram_off_diagonal, mul_assoc]
  intro h
  have hh := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 0) h
  rw [hentry, hentry, mul_zero, zero_mul] at hh
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr h₁) ha) h₀ hh.symm

/-- Transverse physical slopes in the autonomous nonnormal example, in fast time. -/
noncomputable def transientFirst (M ρ τ : ℝ) : ℝ :=
  ρ * ((1 + M) * Real.exp (-τ) - M * Real.exp (-2 * τ))

noncomputable def transientSecond (ρ τ : ℝ) : ℝ := ρ * Real.exp (-2 * τ)

noncomputable def transientEnergy (M ρ τ : ℝ) : ℝ :=
  transientFirst M ρ τ ^ 2 + transientSecond ρ τ ^ 2

theorem transient_first_equation (M ρ τ : ℝ) :
    HasDerivAt (transientFirst M ρ) (-transientFirst M ρ τ + M * transientSecond ρ τ) τ := by
  have h₁ := (hasDerivAt_id τ).neg.exp
  have h₂ := ((hasDerivAt_id τ).const_mul (-2)).exp
  have h := ((h₁.const_mul (1 + M)).sub (h₂.const_mul M)).const_mul ρ
  change HasDerivAt (transientFirst M ρ)
    (ρ * ((1 + M) * (Real.exp (-τ) * -1) - M * (Real.exp (-2 * τ) * (-2 * 1)))) τ at h
  rw [show ρ * ((1 + M) * (Real.exp (-τ) * -1) - M * (Real.exp (-2 * τ) * (-2 * 1))) =
    -transientFirst M ρ τ + M * transientSecond ρ τ by
      unfold transientFirst transientSecond
      ring] at h
  exact h

theorem transient_second_equation (ρ τ : ℝ) :
    HasDerivAt (transientSecond ρ) (-2 * transientSecond ρ τ) τ := by
  have h := (((hasDerivAt_id τ).const_mul (-2)).exp).const_mul ρ
  change HasDerivAt (transientSecond ρ) (ρ * (Real.exp (-2 * τ) * (-2 * 1))) τ at h
  rw [show ρ * (Real.exp (-2 * τ) * (-2 * 1)) = -2 * transientSecond ρ τ by
    unfold transientSecond
    ring] at h
  exact h

theorem transient_energy_derivative (M ρ : ℝ) :
    HasDerivAt (transientEnergy M ρ) (2 * ρ ^ 2 * (M - 3)) 0 := by
  have h := ((transient_first_equation M ρ 0).pow 2).add
    ((transient_second_equation ρ 0).pow 2)
  change HasDerivAt (transientEnergy M ρ) _ 0 at h
  norm_num [transientFirst, transientSecond] at h
  convert h using 2; ring

/-- Every positive physical slope radius admits strict short-time growth from its boundary. -/
theorem transient_energy_grows {M ρ : ℝ} (hM : 3 < M) (hρ : 0 < ρ) :
    ∃ τ > 0, transientEnergy M ρ 0 < transientEnergy M ρ τ := by
  have hpos : 0 < 2 * ρ ^ 2 * (M - 3) := by positivity
  have h := (transient_energy_derivative M ρ).tendsto_slope_zero_right
  have hgood := h.eventually (Ioi_mem_nhds hpos)
  have hright : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ, hg, ht⟩ := (hgood.and hright).exists
  change 0 < τ⁻¹ • (transientEnergy M ρ (0 + τ) - transientEnergy M ρ 0) at hg
  simp only [smul_eq_mul, zero_add] at hg
  exact ⟨τ, ht, sub_pos.mp (pos_of_mul_pos_right hg (inv_nonneg.mpr ht.le))⟩

private theorem transient_energy_at_zero (M ρ : ℝ) : transientEnergy M ρ 0 = 2 * ρ ^ 2 := by
  simp [transientEnergy, transientFirst, transientSecond]
  ring

private theorem transient_energy_scale (M ρ τ : ℝ) :
    transientEnergy M ρ τ = ρ ^ 2 * transientEnergy M 1 τ := by
  simp only [transientEnergy, transientFirst, transientSecond, one_mul]
  ring

/-- An initial slope strictly inside any positive energy threshold can leave it. -/
theorem transient_energy_exits {M L : ℝ} (hM : 3 < M) (hL : 0 < L) :
    ∃ ρ > 0, ∃ τ > 0, transientEnergy M ρ 0 < L ∧ L < transientEnergy M ρ τ := by
  obtain ⟨τ, hτ, hgrow⟩ := transient_energy_grows hM (show (0 : ℝ) < 1 by norm_num)
  rw [transient_energy_at_zero, one_pow, mul_one] at hgrow
  let c := transientEnergy M 1 τ
  have hc : 0 < c := lt_trans (by norm_num) hgrow
  have hsep : L / c < L / 2 :=
    div_lt_div_of_pos_left hL (by norm_num) hgrow
  obtain ⟨x, hx, hx'⟩ := exists_between hsep
  have hxpos := (div_pos hL hc).trans hx
  refine ⟨√x, Real.sqrt_pos.2 hxpos, τ, hτ, ?_, ?_⟩
  · rw [transient_energy_at_zero, Real.sq_sqrt hxpos.le]
    linarith
  · rw [transient_energy_scale, Real.sq_sqrt hxpos.le]
    exact (div_lt_iff₀ hc).mp hx

end OjaSubspaceTracking
