import WignerDilation.OperatorProofs.LiteralRangeLimits
import WignerDilation.OperatorProofs.PencilLipschitz
import Mathlib.MeasureTheory.OuterMeasure.AE

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # One almost-sure event for all Hermitian pencils at all finite levels -/

open Filter Finset Metric MeasureTheory
open scoped Topology CStarAlgebra Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {Aseq : ℕ → Type*} [∀ k, CStarAlgebra (Aseq k)] [∀ k, PartialOrder (Aseq k)]
  [∀ k, StarOrderedRing (Aseq k)] {d n : ℕ}

/-- Dense rational testing and a uniform tuple bound give all deterministic pencil limits. -/
theorem affine_norms_of_rational_affine_norms
    {Y : (k : ℕ) → Fin d → Aseq k} {Z : Fin d → A}
    (bounded : ∃ R : ℝ, ∀ᶠ k in atTop, ‖Y k‖ ≤ R)
    (rational : ∀ q : RationalPencilData d n,
      Tendsto (fun k => ‖affineMatrixPencil (Y k) (rationalHermitianPencil q).val‖) atTop
        (𝓝 ‖affineMatrixPencil Z (rationalHermitianPencil q).val‖))
    (C : HermitianPencilCoefficients (Fin d) (Fin n)) :
    Tendsto (fun k => ‖affineMatrixPencil (Y k) C.val‖) atTop
      (𝓝 ‖affineMatrixPencil Z C.val‖) := by
  obtain ⟨R₀, hR₀⟩ := bounded
  let R := max R₀ ‖Z‖
  have hR : 0 ≤ R := (norm_nonneg Z).trans (le_max_right _ _)
  let L := 1 + (d : ℝ) * R
  have hL : 0 < L := by dsimp [L]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (3 * L)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp (rationalHermitianPencil_dense d n) C δ hδ
  let D := rationalHermitianPencil q
  have step := Metric.tendsto_nhds.mp (rational q) (ε / 3) (by positivity)
  filter_upwards [step, hR₀] with k near bound
  have bk (i : Fin d) : ‖Y k i‖ ≤ R :=
    (norm_le_pi_norm (Y k) i).trans (bound.trans (le_max_left _ _))
  have bZ (i : Fin d) : ‖Z i‖ ≤ R :=
    (norm_le_pi_norm Z i).trans (le_max_right _ _)
  have hdist : L * dist C D < ε / 3 := by
    calc
      _ < L * δ := mul_lt_mul_of_pos_left hq hL
      _ = ε / 3 := by dsimp [δ]; field_simp
  let a := ‖affineMatrixPencil (Y k) C.val‖
  let b := ‖affineMatrixPencil (Y k) D.val‖
  let c := ‖affineMatrixPencil Z D.val‖
  let e := ‖affineMatrixPencil Z C.val‖
  have hcoe : dist C.val D.val = dist C D := rfl
  have h₁ : dist a b ≤ L * dist C D := by
    have h := affineMatrixPencil_norm_dist_le (Y k) C.val D.val bk
    rw [Fintype.card_fin, hcoe] at h
    exact h
  have h₂ : dist c e ≤ L * dist C D := by
    have h := affineMatrixPencil_norm_dist_le Z C.val D.val bZ
    rw [Fintype.card_fin, hcoe] at h
    rw [dist_comm c e]
    exact h
  change dist b c < ε / 3 at near
  have tri := (dist_triangle a b e).trans
    (add_le_add_right (dist_triangle b c e) (dist a b))
  change dist a e < ε
  linarith

variable [Nontrivial A] [∀ k, Nontrivial (Aseq k)]
  {Ω : Type*} [MeasurableSpace Ω]

/-- Countably many almost-sure rational tests suffice for a common event of
Hausdorff convergence of the literal matrix ranges at every fixed positive level. -/
theorem ae_generatedMatrixRange_hausdorff_of_rational_affine_norms
    (μ : Measure Ω) {Y : (k : ℕ) → Ω → Fin d → Aseq k} {Z : Fin d → A}
    (selfY : ∀ᵐ ω ∂μ, ∀ k i, IsSelfAdjoint (Y k ω i))
    (selfZ : ∀ i, IsSelfAdjoint (Z i))
    (bounded : ∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ᶠ k in atTop, ‖Y k ω‖ ≤ R)
    (rational : ∀ n : ℕ, 0 < n → ∀ q : RationalPencilData d n,
      ∀ᵐ ω ∂μ,
        Tendsto (fun k => ‖affineMatrixPencil (Y k ω) (rationalHermitianPencil q).val‖) atTop
          (𝓝 ‖affineMatrixPencil Z (rationalHermitianPencil q).val‖)) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 < n →
      Tendsto (fun k => Metric.hausdorffDist (generatedMatrixRange (Y k ω) n)
        (generatedMatrixRange Z n)) atTop (𝓝 0) := by
  have simultaneous : ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 < n → ∀ q : RationalPencilData d n,
      Tendsto (fun k => ‖affineMatrixPencil (Y k ω) (rationalHermitianPencil q).val‖) atTop
        (𝓝 ‖affineMatrixPencil Z (rationalHermitianPencil q).val‖) := by
    apply ae_all_iff.mpr
    intro n
    by_cases h : 0 < n
    · exact (ae_all_iff.mpr (rational n h)).mono fun _ all _ => all
    · exact Eventually.of_forall fun _ impossible => (h impossible).elim
  filter_upwards [selfY, bounded, simultaneous] with ω hs bound cnt
  intro n hn
  exact generatedMatrixRange_hausdorff_of_affine_norms hn hs selfZ
    (affine_norms_of_rational_affine_norms bound (cnt n hn))

end WignerDilation.OperatorProofs
