import WignerDilation.OperatorProofs.GUETrace
import WignerDilation.OperatorProofs.GaussianTransform

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator

/-- The real-linear GUE normalization map from scalar coordinates. -/
noncomputable def gueMatrixLinear (N : ℕ) : (Fin N × Fin N → ℝ) →ₗ[ℝ]
    Matrix (Fin N) (Fin N) ℂ where
  toFun := gueMatrix
  map_add' x y := by
    ext i j
    change gueMatrix (x + y) i j = gueMatrix x i j + gueMatrix y i j
    by_cases h : i = j
    · simp [gueMatrix, h, add_div]
    · by_cases hlt : i < j
      · apply Complex.ext <;> simp [gueMatrix, h, hlt, add_div]
      · apply Complex.ext <;> simp [gueMatrix, h, hlt, add_div, add_comm]
  map_smul' c x := by
    ext i j
    change gueMatrix (c • x) i j = c • gueMatrix x i j
    by_cases h : i = j
    · simp [gueMatrix, h, div_eq_mul_inv, mul_assoc]
    · by_cases hlt : i < j
      · apply Complex.ext <;> simp [gueMatrix, h, hlt, div_eq_mul_inv, mul_assoc]
      · apply Complex.ext <;> simp [gueMatrix, h, hlt, div_eq_mul_inv, mul_assoc]

/-- The law of independent standard real Gaussian coordinates. -/
noncomputable def standardGaussianCoordinates (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem hasLaw_gaussianCoordinates {N : ℕ} {g : Fin N × Fin N → Ω → ℝ}
    (hg : HasGUECoordinates g μ) :
    HasLaw (fun ω p ↦ g p ω) (standardGaussianCoordinates (Fin N × Fin N)) μ := by
  refine ⟨aemeasurable_pi_lambda _ fun p ↦ (hg.2 p).aemeasurable, ?_⟩
  rw [hg.1.map_fun_eq_pi_map (fun p ↦ (hg.2 p).aemeasurable)]
  simp_rw [(hg.2 _).map_eq]
  rfl

/-- A signed linear combination of (d) independent variance-normalized GUE matrices is exactly
(sqrt d) times a variance-normalized GUE matrix, represented by transformed scalar coordinates. -/
theorem signedSum_gue_has_standardCoordinates {d N : ℕ} (hd : 0 < d)
    {g : Fin d × (Fin N × Fin N) → Ω → ℝ} (hi : iIndepFun g μ)
    (hg : ∀ p, HasLaw (g p) (gaussianReal 0 1) μ) (ε : Signs (Fin d)) :
    ∃ h : Fin N × Fin N → Ω → ℝ, HasGUECoordinates h μ ∧
      ∀ ω, signedSum (fun i ↦ gueMatrix (fun p ↦ g (i, p) ω)) ε =
        Real.sqrt d • gueMatrix (fun p ↦ h p ω) := by
  let u (i : Fin d) := sign ε i / Real.sqrt d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd'
  have hu : ∑ i, u i ^ 2 = 1 := by
    have hsign (i : Fin d) : sign ε i ^ 2 = 1 := by rw [pow_two, sign_sq]
    simp only [u, div_pow, Real.sq_sqrt hd'.le, hsign, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hd'.ne'
  let h (p : Fin N × Fin N) (ω : Ω) : ℝ := ∑ i, u i * g (i, p) ω
  have hh : HasGUECoordinates h μ := standardGaussian_independent_columns hi hg u hu
  refine ⟨h, hh, fun ω ↦ ?_⟩
  let L := gueMatrixLinear N
  change (∑ i, sign ε i • L (fun p ↦ g (i, p) ω)) =
    Real.sqrt d • L (fun p ↦ h p ω)
  simp_rw [← map_smul, ← map_sum]
  congr 1
  funext p
  change (∑ i, sign ε i • (fun q ↦ g (i, q) ω)) p = Real.sqrt d * ∑ i, u i * g (i, p) ω
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [u]
  field_simp

omit [IsProbabilityMeasure μ] in
/-- The squared-trace law is the pushforward by a sum of (N^2) independent squared standard
Gaussians, rescaled by (N^{-2}). -/
theorem hasLaw_normalizedTrace_gue_sq {N : ℕ} {g : Fin N × Fin N → Ω → ℝ}
    (hN : 0 < N) (hg : HasGUECoordinates g μ) :
    HasLaw
      (fun ω ↦ normalizedTrace (gueMatrix (fun p ↦ g p ω) * gueMatrix (fun p ↦ g p ω)))
      ((standardGaussianCoordinates (Fin N × Fin N)).map (fun x ↦ (∑ p, x p ^ 2) / (N : ℝ) ^ 2))
      μ := by
  let f (x : Fin N × Fin N → ℝ) := (∑ p, x p ^ 2) / (N : ℝ) ^ 2
  have hf : Measurable f := by
    unfold f
    fun_prop
  have h : HasLaw (fun ω ↦ f (fun p ↦ g p ω))
      ((standardGaussianCoordinates (Fin N × Fin N)).map f) μ :=
    HasLaw.comp ⟨hf.aemeasurable, rfl⟩ (hasLaw_gaussianCoordinates hg)
  simpa only [f, normalizedTrace_gueMatrix_sq hN] using h

end WignerDilation.OperatorProofs
