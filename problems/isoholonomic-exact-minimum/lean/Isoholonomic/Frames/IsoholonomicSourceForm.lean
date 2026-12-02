import Isoholonomic.Frames.IsoholonomicRescale
import Isoholonomic.Frames.IsoholonomicArguments

/-! # The isoholonomic dimension gap in the source's own symbols

The dimension-gap theorem
(`IsoholonomicBridge.isoholonomic_dimension_gap`) states its margin through `sigma`, an excluded
eigenvalue of the binary target matrix. Here the same inequality is restated so that it
mentions only what the source (arXiv 2404.05844v2) names: the curve of projections on `[0, τ]`,
its horizontal lift, the dimensions `n` and `N`, the number `k` of eigenvalues `1` of the gate,
and the absolute principal arguments of the eigenvalues of the gate.

The restatement is obtained from the dimension-gap theorem by implication: the affine change of
parameter (`IsoholonomicRescale`) and the spectral identities `sigma_eq_absArgDesc`,
`isoBoundSq_eq_absArgs`, `absArgDesc_pos_iff` (`IsoholonomicArguments`). No analytic step of the
bridge is repeated. -/

namespace Isoholonomic.Frames.IsoholonomicSourceForm

open Matrix Set IsoholonomicSpectrum IsoholonomicBridge IsoholonomicArguments
  IsoholonomicRescale
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A frame of `n` orthonormal vectors exists only in dimension `N ≥ n`. -/
theorem card_le_of_frame {A : Matrix ι κ ℂ} (h : Aᴴ * A = 1) :
    Fintype.card κ ≤ Fintype.card ι := by
  have h1 : (Aᴴ * A).rank = Fintype.card κ := by rw [h, Matrix.rank_one]
  have h2 := Matrix.rank_mul_le_left Aᴴ A
  have h3 := Matrix.rank_le_card_width Aᴴ
  omega

/-- **The dimension gap through principal arguments** (parameter interval `[0, 1]`). For a
horizontal loop with gate `Γ = holonomy F`, with `θ↓` the absolute principal arguments of the
eigenvalues of `Γ` in non-increasing order (indices from `0`) and `k` the number of eigenvalues
equal to `1`:

* `n ≤ N`;
* `θ↓_{N-n} > 0` exactly when `N < 2n - k`;
* `length² ≥ Σ θ (2π - θ) + (θ↓_{N-n})² / 9`;
* `length² ≥ Σ θ (2π - θ) + 4π² ((√(2 + 3 θ↓_{N-n} / π) - √2) / 3)²`. -/
theorem isoholonomic_gap_arguments {Q Q' : ℝ → Matrix ι ι ℂ} {F F' : ℝ → Matrix ι κ ℂ}
    (hL : HorizontalLoop Q Q' F F') :
    Fintype.card κ ≤ Fintype.card ι ∧
    (0 < absArgDesc (holonomy F) (Fintype.card ι - Fintype.card κ) ↔
      Fintype.card ι + unitCount (holonomy F) < 2 * Fintype.card κ) ∧
    ((absArgs (holonomy F)).map fun a => a * (2 * Real.pi - a)).sum +
        absArgDesc (holonomy F) (Fintype.card ι - Fintype.card κ) ^ 2 / 9 ≤ length Q' ^ 2 ∧
    ((absArgs (holonomy F)).map fun a => a * (2 * Real.pi - a)).sum + 4 * Real.pi ^ 2 *
        ((Real.sqrt (2 + 3 * absArgDesc (holonomy F) (Fintype.card ι - Fintype.card κ) / Real.pi)
          - Real.sqrt 2) / 3) ^ 2 ≤ length Q' ^ 2 := by
  have hΓ := hL.holonomy_mem_unitary
  have hn : Fintype.card κ ≤ Fintype.card ι :=
    card_le_of_frame (hL.frame 0 (left_mem_Icc.2 zero_le_one))
  have hσ := sigma_eq_absArgDesc (holonomy F) hΓ (Fintype.card ι) hn
  obtain ⟨h1, h2⟩ := isoholonomic_dimension_gap Q Q' F F' hL.hasDeriv_Q hL.continuous_Q'
    hL.hasDeriv_F hL.lift hL.frame hL.horizontal hL.closed
  rw [hσ, isoBoundSq_eq_absArgs] at h1 h2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨hn, ?_, ?_, ?_⟩
  · rw [absArgDesc_pos_iff _ hΓ]
    omega
  · have e : 4 * Real.pi ^ 2 *
        (absArgDesc (holonomy F) (Fintype.card ι - Fintype.card κ) / (2 * Real.pi)) ^ 2 / 9 =
        absArgDesc (holonomy F) (Fintype.card ι - Fintype.card κ) ^ 2 / 9 := by
      field_simp
      ring
    rw [e] at h1
    exact h1
  · have e : 6 * (absArgDesc (holonomy F) (Fintype.card ι - Fintype.card κ) / (2 * Real.pi)) =
        3 * absArgDesc (holonomy F) (Fintype.card ι - Fintype.card κ) / Real.pi := by
      field_simp
      ring
    rw [e] at h2
    exact h2

/-- **The isoholonomic dimension gap in the source's symbols.** Let `P : [0, τ] → ` projections
of `ℂ^N` be a continuously differentiable closed curve with a horizontal lift `F` (frames of `n`
orthonormal vectors, `P = F Fᴴ`, `Fᴴ F' = 0`), and let `Γ = (F 0)ᴴ F τ` be its gate in the
frame `F 0`. With `k` the multiplicity of the eigenvalue `1` of `Γ`, `θ` the multiset of
absolute principal arguments of the eigenvalues of `Γ`, `L² = Σ θ (2π - θ)` the source's
isoholonomic bound squared, `θc` the entry of index `N - n` (from `0`) of `θ` in non-increasing
order, and `len = ∫₀^τ √(½ tr (P'²))` the source's length:

* `Γ` is unitary and `n ≤ N`;
* `θc > 0` exactly when `N < 2n - k`;
* `len² ≥ L² + θc² / 9`;
* `len² ≥ L² + 4π² ((√(2 + 3 θc / π) - √2) / 3)²`. -/
theorem isoholonomic_gap_source_form {τ : ℝ} (hτ : 0 < τ)
    (P P' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ)
    (hP : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r s,
      HasDerivWithinAt (fun u => P u r s) (P' t r s) (Icc 0 τ) t)
    (hP' : ∀ r s, ContinuousOn (fun t => P' t r s) (Icc 0 τ))
    (hF : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r i,
      HasDerivWithinAt (fun u => F u r i) (F' t r i) (Icc 0 τ) t)
    (hlift : ∀ t ∈ Icc (0 : ℝ) τ, P t = F t * (F t)ᴴ)
    (hframe : ∀ t ∈ Icc (0 : ℝ) τ, (F t)ᴴ * F t = 1)
    (hhor : ∀ t ∈ Icc (0 : ℝ) τ, (F t)ᴴ * F' t = 0)
    (hclosed : P τ = P 0) :
    let Γ : Matrix κ κ ℂ := (F 0)ᴴ * F τ
    let n : ℕ := Fintype.card κ
    let N : ℕ := Fintype.card ι
    let k : ℕ := Γ.charpoly.roots.count 1
    let θ : Multiset ℝ := Γ.charpoly.roots.map fun z => |Complex.arg z|
    let Lsq : ℝ := (θ.map fun a => a * (2 * Real.pi - a)).sum
    let θc : ℝ := (θ.sort (· ≥ ·)).getD (N - n) 0
    let len : ℝ := ∫ t in (0 : ℝ)..τ, Real.sqrt ((1 / 2 : ℝ) * (P' t * P' t).trace.re)
    Γ ∈ unitary (Matrix κ κ ℂ) ∧ n ≤ N ∧ (0 < θc ↔ N + k < 2 * n) ∧
      Lsq + θc ^ 2 / 9 ≤ len ^ 2 ∧
      Lsq + 4 * Real.pi ^ 2 *
        ((Real.sqrt (2 + 3 * θc / Real.pi) - Real.sqrt 2) / 3) ^ 2 ≤ len ^ 2 := by
  intro Γ n N k θ Lsq θc len
  have hL := horizontalLoop_rescale hτ hP hP' hF hlift hframe hhor hclosed
  have h := isoholonomic_gap_arguments hL
  have hΓ := hL.holonomy_mem_unitary
  rw [holonomy_rescale] at h hΓ
  rw [length_rescale hτ] at h
  exact ⟨hΓ, h⟩

end Isoholonomic.Frames.IsoholonomicSourceForm
