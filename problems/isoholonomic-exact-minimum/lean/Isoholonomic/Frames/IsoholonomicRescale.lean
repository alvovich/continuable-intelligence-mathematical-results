import Isoholonomic.Frames.IsoholonomicBridge

/-! # The parameter interval of the source: from `[0, τ]` to the unit interval

The source (arXiv 2404.05844v2) parametrizes its
curves on `0 ≤ t ≤ τ`; the dimension-gap theorem is stated on `[0, 1]`. The affine change `t = s τ` carries
the source's hypotheses on `[0, τ]` to a `HorizontalLoop`, keeps the holonomy `(F 0)ᴴ F τ` and
keeps the length `∫ t in 0..τ, √(½ tr (P' t)²)`. -/

namespace Isoholonomic.Frames.IsoholonomicRescale

open Matrix Set IsoholonomicBridge

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem mapsTo_mul {τ : ℝ} (hτ : 0 < τ) : MapsTo (fun u : ℝ => u * τ) (Icc 0 1) (Icc 0 τ) :=
  fun _ hu => ⟨mul_nonneg hu.1 hτ.le, mul_le_of_le_one_left hτ.le hu.2⟩

/-- A curve on `[0, τ]` with the bridge's hypotheses gives a `HorizontalLoop` on `[0, 1]`. -/
theorem horizontalLoop_rescale {τ : ℝ} (hτ : 0 < τ)
    {P P' : ℝ → Matrix ι ι ℂ} {F F' : ℝ → Matrix ι κ ℂ}
    (hP : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r s,
      HasDerivWithinAt (fun u => P u r s) (P' t r s) (Icc 0 τ) t)
    (hP' : ∀ r s, ContinuousOn (fun t => P' t r s) (Icc 0 τ))
    (hF : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r i,
      HasDerivWithinAt (fun u => F u r i) (F' t r i) (Icc 0 τ) t)
    (hlift : ∀ t ∈ Icc (0 : ℝ) τ, P t = F t * (F t)ᴴ)
    (hframe : ∀ t ∈ Icc (0 : ℝ) τ, (F t)ᴴ * F t = 1)
    (hhor : ∀ t ∈ Icc (0 : ℝ) τ, (F t)ᴴ * F' t = 0)
    (hclosed : P τ = P 0) :
    HorizontalLoop (fun s => P (s * τ)) (fun s => τ • P' (s * τ)) (fun s => F (s * τ))
      (fun s => τ • F' (s * τ)) := by
  have hmaps := mapsTo_mul hτ
  have hd : ∀ s : ℝ, HasDerivWithinAt (fun u : ℝ => u * τ) τ (Icc 0 1) s := fun s =>
    (hasDerivAt_mul_const τ).hasDerivWithinAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs r c
    exact (hP (s * τ) (hmaps hs) r c).scomp s (hd s) hmaps
  · intro r c
    exact ((hP' r c).comp (continuous_id.mul continuous_const).continuousOn hmaps).const_smul τ
  · intro s hs r i
    exact (hF (s * τ) (hmaps hs) r i).scomp s (hd s) hmaps
  · intro s hs
    exact hlift (s * τ) (hmaps hs)
  · intro s hs
    exact hframe (s * τ) (hmaps hs)
  · intro s hs
    show (F (s * τ))ᴴ * (τ • F' (s * τ)) = 0
    rw [Matrix.mul_smul, hhor (s * τ) (hmaps hs), smul_zero]
  · show P (1 * τ) = P (0 * τ)
    rw [one_mul, zero_mul]
    exact hclosed

omit [Fintype κ] [DecidableEq κ] in
theorem holonomy_rescale (τ : ℝ) (F : ℝ → Matrix ι κ ℂ) :
    holonomy (fun s => F (s * τ)) = (F 0)ᴴ * F τ := by
  change (F (0 * τ))ᴴ * F (1 * τ) = _
  rw [zero_mul, one_mul]

/-- The length is invariant under the affine change of parameter. -/
theorem length_rescale {τ : ℝ} (hτ : 0 < τ) (P' : ℝ → Matrix ι ι ℂ) :
    length (fun s => τ • P' (s * τ)) =
      ∫ t in (0 : ℝ)..τ, Real.sqrt ((1 / 2 : ℝ) * (P' t * P' t).trace.re) := by
  have hpt : ∀ s : ℝ,
      Real.sqrt ((1 / 2 : ℝ) * ((τ • P' (s * τ)) * (τ • P' (s * τ))).trace.re) =
        τ * Real.sqrt ((1 / 2 : ℝ) * (P' (s * τ) * P' (s * τ)).trace.re) := by
    intro s
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Complex.smul_re,
      smul_eq_mul,
      show (1 / 2 : ℝ) * (τ * τ * (P' (s * τ) * P' (s * τ)).trace.re) =
        τ ^ 2 * ((1 / 2 : ℝ) * (P' (s * τ) * P' (s * τ)).trace.re) by ring,
      Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le]
  have h := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (fun t => Real.sqrt ((1 / 2 : ℝ) * (P' t * P' t).trace.re)) τ
  rw [zero_mul, one_mul, smul_eq_mul] at h
  rw [length, ← h, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => hpt s

end

end Isoholonomic.Frames.IsoholonomicRescale
