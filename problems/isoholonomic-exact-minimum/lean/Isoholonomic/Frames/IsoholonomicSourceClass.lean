import Isoholonomic.Frames.IsoholonomicRescale
import Isoholonomic.Frames.IsoholonomicInvariance
import Isoholonomic.Frames.IsoholonomicSourceForm
import Isoholonomic.Frames.IsoholonomicDichotomy

/-! # Attainment and the equal-dimension case on an arbitrary parameter interval

The class of `isoholonomic_gap_source_form` is a continuously differentiable closed curve of
projections on `[0, τ]` with a horizontal lift. `HorizontalLoopOn τ` names its seven hypotheses,
and `HorizontalLoop` is the class at `τ = 1` (`horizontalLoop_iff_horizontalLoopOn_one`). Three
statements of the layer, declared on `[0, 1]`, are stated here for every `τ > 0`, with the gate,
the length, the bound and the multiplicity of the eigenvalue `1` written in Mathlib objects:

* the source's bound is attained by a curve of the class exactly when `2n ≤ N + k`
  (`bound_attained_iff_any_interval`);
* when `N = n` the gate is `1` (`holonomy_eq_one_of_card_eq_any_interval`);
* when `N = n` no curve of the class has `N + k < 2n` (`not_below_threshold_of_card_eq`).

Each follows from declarations of the layer: `isoholonomic_gap_source_form`,
`bound_attained_iff`, `horizontalLoop_rescale`, `holonomy_rescale` and
`holonomy_eq_one_of_card_eq`. -/

namespace Isoholonomic.Frames.IsoholonomicSourceClass

open Matrix Set IsoholonomicSpectrum IsoholonomicBridge IsoholonomicArguments
  IsoholonomicRescale IsoholonomicInvariance IsoholonomicSourceForm IsoholonomicDichotomy
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The class of curves on `[0, τ]`, written in Mathlib objects only: the seven hypotheses of
`isoholonomic_gap_source_form`. -/
def HorizontalLoopOn (τ : ℝ) (P P' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) τ, ∀ r s,
    HasDerivWithinAt (fun u => P u r s) (P' t r s) (Icc 0 τ) t) ∧
  (∀ r s, ContinuousOn (fun t => P' t r s) (Icc 0 τ)) ∧
  (∀ t ∈ Icc (0 : ℝ) τ, ∀ r i,
    HasDerivWithinAt (fun u => F u r i) (F' t r i) (Icc 0 τ) t) ∧
  (∀ t ∈ Icc (0 : ℝ) τ, P t = F t * (F t)ᴴ) ∧
  (∀ t ∈ Icc (0 : ℝ) τ, (F t)ᴴ * F t = 1) ∧
  (∀ t ∈ Icc (0 : ℝ) τ, (F t)ᴴ * F' t = 0) ∧
  P τ = P 0

/-- `HorizontalLoop` is the class at `τ = 1`. -/
theorem horizontalLoop_iff_horizontalLoopOn_one (Q Q' : ℝ → Matrix ι ι ℂ)
    (F F' : ℝ → Matrix ι κ ℂ) :
    HorizontalLoop Q Q' F F' ↔ HorizontalLoopOn 1 Q Q' F F' :=
  ⟨fun h => ⟨h.hasDeriv_Q, h.continuous_Q', h.hasDeriv_F, h.lift, h.frame, h.horizontal,
    h.closed⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- **Attainment on an arbitrary parameter interval.** For a unitary gate `Γ` on `ℂ^n` with `k`
eigenvalues equal to `1`: a curve of the class on some `[0, τ]`, `τ > 0`, with gate `Γ` whose
squared length is the source's squared isoholonomic bound exists exactly when `2n ≤ N + k`. -/
theorem bound_attained_iff_any_interval (Γ : Matrix κ κ ℂ)
    (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) :
    (∃ τ : ℝ, 0 < τ ∧
      ∃ (P P' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ),
      HorizontalLoopOn τ P P' F F' ∧ (F 0)ᴴ * F τ = Γ ∧
      (∫ t in (0 : ℝ)..τ, Real.sqrt ((1 / 2 : ℝ) * (P' t * P' t).trace.re)) ^ 2 =
        (Γ.charpoly.roots.map fun z =>
          |Complex.arg z| * (2 * Real.pi - |Complex.arg z|)).sum) ↔
      2 * Fintype.card κ ≤ Fintype.card ι + Γ.charpoly.roots.count 1 := by
  constructor
  · rintro ⟨τ, hτ, P, P', F, F', ⟨h1, h2, h3, h4, h5, h6, h7⟩, rfl, hlen⟩
    by_contra hlt
    have h := isoholonomic_gap_source_form hτ P P' F F' h1 h2 h3 h4 h5 h6 h7
    dsimp only at h
    obtain ⟨-, -, hpos, hgap, -⟩ := h
    have hθ := hpos.2 (by omega)
    have e : ((((F 0)ᴴ * F τ).charpoly.roots.map fun z => |Complex.arg z|).map
        fun a => a * (2 * Real.pi - a)).sum =
        (((F 0)ᴴ * F τ).charpoly.roots.map fun z =>
          |Complex.arg z| * (2 * Real.pi - |Complex.arg z|)).sum := by
      rw [Multiset.map_map]
      rfl
    rw [e, ← hlen] at hgap
    have h9 := div_pos (pow_pos hθ 2) (by norm_num : (0 : ℝ) < 9)
    linarith
  · intro h
    obtain ⟨Q, Q', F, F', hL, hhol, hlen⟩ := (bound_attained_iff (ι := ι) Γ hΓ).2 h
    exact ⟨1, one_pos, Q, Q', F, F',
      (horizontalLoop_iff_horizontalLoopOn_one Q Q' F F').1 hL, hhol, hlen⟩

/-- **The equal-dimension case.** For every `τ > 0`: if `N = n`, the gate of a curve of the
class on `[0, τ]` is `1`. -/
theorem holonomy_eq_one_of_card_eq_any_interval {τ : ℝ} (hτ : 0 < τ)
    (P P' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ)
    (hP : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r s,
      HasDerivWithinAt (fun u => P u r s) (P' t r s) (Icc 0 τ) t)
    (hP' : ∀ r s, ContinuousOn (fun t => P' t r s) (Icc 0 τ))
    (hF : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r i,
      HasDerivWithinAt (fun u => F u r i) (F' t r i) (Icc 0 τ) t)
    (hlift : ∀ t ∈ Icc (0 : ℝ) τ, P t = F t * (F t)ᴴ)
    (hframe : ∀ t ∈ Icc (0 : ℝ) τ, (F t)ᴴ * F t = 1)
    (hhor : ∀ t ∈ Icc (0 : ℝ) τ, (F t)ᴴ * F' t = 0)
    (hclosed : P τ = P 0)
    (hcard : Fintype.card ι = Fintype.card κ) :
    (F 0)ᴴ * F τ = 1 := by
  have hL := horizontalLoop_rescale hτ hP hP' hF hlift hframe hhor hclosed
  have h1 := holonomy_eq_one_of_card_eq hL hcard
  rwa [holonomy_rescale] at h1

/-- **No curve below the threshold in equal dimension.** For every `τ > 0`: with `N = n` no
curve of the class on `[0, τ]` has `N + k < 2n`, where `k` is the multiplicity of the eigenvalue
`1` of its gate. -/
theorem not_below_threshold_of_card_eq {τ : ℝ} (hτ : 0 < τ)
    (P P' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ)
    (hP : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r s,
      HasDerivWithinAt (fun u => P u r s) (P' t r s) (Icc 0 τ) t)
    (hP' : ∀ r s, ContinuousOn (fun t => P' t r s) (Icc 0 τ))
    (hF : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r i,
      HasDerivWithinAt (fun u => F u r i) (F' t r i) (Icc 0 τ) t)
    (hlift : ∀ t ∈ Icc (0 : ℝ) τ, P t = F t * (F t)ᴴ)
    (hframe : ∀ t ∈ Icc (0 : ℝ) τ, (F t)ᴴ * F t = 1)
    (hhor : ∀ t ∈ Icc (0 : ℝ) τ, (F t)ᴴ * F' t = 0)
    (hclosed : P τ = P 0)
    (hcard : Fintype.card ι = Fintype.card κ) :
    ¬ Fintype.card ι + ((F 0)ᴴ * F τ).charpoly.roots.count 1 < 2 * Fintype.card κ := by
  have h1 := holonomy_eq_one_of_card_eq_any_interval hτ P P' F F' hP hP' hF hlift hframe hhor
    hclosed hcard
  have hX : (Polynomial.X - 1 : Polynomial ℂ) = Polynomial.X - Polynomial.C 1 := by
    rw [Polynomial.C_1]
  rw [h1, Matrix.charpoly_one, hX, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton, Multiset.count_replicate_self, hcard]
  omega

end Isoholonomic.Frames.IsoholonomicSourceClass
