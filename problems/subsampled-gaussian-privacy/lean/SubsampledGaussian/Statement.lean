import Mathlib

/-!
# Privacy profiles of the subsampled Gaussian mechanism

Dominating pairs, hockey-stick divergence, privacy curves, and two conjectures:
Conjecture 4.3 of Chua, Ghazi, Kamath, Kumar, Manurangsi, Sinha, Zhang (arXiv:2403.17673v2) and
Conjecture 12 of Lebeda, Regehr, Kamath, Steinke (arXiv:2405.20769v2).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SubsampledGaussian

/-- `D_α(P ‖ Q) = sup_E (P(E) - α Q(E))`, the supremum over measurable sets. -/
noncomputable def hockeyStick {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (P Q : Measure Ω) : ℝ :=
  ⨆ E : {E : Set Ω // MeasurableSet E}, (P.real E - α * Q.real E)

/-- `N(μ, σ²)` on the line. -/
noncomputable def gaussian (μ σ : ℝ) : Measure ℝ :=
  gaussianReal μ (σ ^ 2).toNNReal

/-- `(1 - γ) N(0, σ²) + γ N(1, σ²)`. -/
noncomputable def subsampled (γ σ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - γ) • gaussian 0 σ + ENNReal.ofReal γ • gaussian 1 σ

/-- The `k`-fold product of a measure on the line. -/
noncomputable def power (k : ℕ) (μ : Measure ℝ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => μ

/-- The curve of a tightly dominating pair: `max {D_{e^ε}(P ‖ Q), D_{e^ε}(Q ‖ P)}`. -/
noncomputable def profile {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) (ε : ℝ) : ℝ :=
  max (hockeyStick (Real.exp ε) P Q) (hockeyStick (Real.exp ε) Q P)

/-! ### Conjecture 4.3: deterministic batches against Poisson batches, one epoch -/

/-- `δ_D(ε)`: the curve of `(N(1, σ²), N(0, σ²))`. -/
noncomputable def deltaD (σ ε : ℝ) : ℝ :=
  profile (gaussian 1 σ) (gaussian 0 σ) ε

/-- `δ_P(ε)`: the curve of `(A^{⊗T}, B^{⊗T})`, `A = (1 - 1/T) N(0, σ²) + (1/T) N(1, σ²)`,
`B = N(0, σ²)`. -/
noncomputable def deltaP (σ : ℝ) (T : ℕ) (ε : ℝ) : ℝ :=
  profile (power T (subsampled (1 / T) σ)) (power T (gaussian 0 σ)) ε

/-- `ε₀` and `ε₁` serve in Theorem 4.2 for the parameters `σ`, `T`. -/
def Separates (σ : ℝ) (T : ℕ) (ε₀ ε₁ : ℝ) : Prop :=
  (∀ ε, 0 ≤ ε → ε < ε₀ → deltaD σ ε > deltaP σ T ε) ∧ ∀ ε, ε₁ < ε → deltaD σ ε < deltaP σ T ε

/-- Conjecture 4.3: "For all `σ > 0` and `T > 1`, there exist `ε₀, ε₁ ≥ 0` such that, (a) for all
`ε ∈ [0, ε₀)`, it holds that `δ_D(ε) > δ_P(ε)`, and (b) for all `ε > ε₁`, it holds that
`δ_D(ε) < δ_P(ε)`" holds for `ε₀ = ε₁`. -/
def StatementCrossing : Prop :=
  ∀ σ : ℝ, 0 < σ → ∀ T : ℕ, 1 < T → ∃ ε₀ ε₁ : ℝ, 0 ≤ ε₀ ∧ 0 ≤ ε₁ ∧ ε₀ = ε₁ ∧ Separates σ T ε₀ ε₁

/-! ### Conjecture 12: the remove relation against the add relation under composition -/

/-- `δ^R(ε)`: the curve under the remove relation, `H_{e^ε}(P^k ‖ Q^k)`. -/
noncomputable def deltaRemove (σ γ : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  hockeyStick (Real.exp ε) (power k (subsampled γ σ)) (power k (gaussian 0 σ))

/-- `δ^A(ε)`: the curve under the add relation, `H_{e^ε}(Q^k ‖ P^k)`. -/
noncomputable def deltaAdd (σ γ : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  hockeyStick (Real.exp ε) (power k (gaussian 0 σ)) (power k (subsampled γ σ))

/-- `δ^{A/R}(ε)`: the curve under the add/remove relation. -/
noncomputable def deltaAddRemove (σ γ : ℝ) (k : ℕ) (ε : ℝ) : ℝ :=
  max (deltaAdd σ γ k ε) (deltaRemove σ γ k ε)

/-- Conjecture 12: "for all `k > 0`, `γ ∈ [0, 1]`, and `ε ≥ 0` we have
`δ^{A/R}(ε) = δ^R(ε) ≥ δ^A(ε)`", with any `σ`. -/
def StatementAddRemove : Prop :=
  ∀ σ : ℝ, 0 < σ → ∀ k : ℕ, 0 < k → ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 ≤ ε →
    deltaAddRemove σ γ k ε = deltaRemove σ γ k ε ∧ deltaRemove σ γ k ε ≥ deltaAdd σ γ k ε

end SubsampledGaussian
