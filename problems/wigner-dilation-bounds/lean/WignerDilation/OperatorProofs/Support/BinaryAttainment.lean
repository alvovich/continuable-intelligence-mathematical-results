import WignerDilation.OperatorProofs.Support.FiniteMomentFrames
import WignerDilation.OperatorProofs.Support.BinaryMomentConstruction

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Joint attainment by genuine smooth periodic frames -/

namespace WignerDilation.OperatorProofs.Support.BinaryAttainment

open scoped BigOperators ComplexOrder ContDiff
open Matrix MatrixTracePairing TorusFourier TorusMoments BinaryFourierWeights

noncomputable section

variable {m : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The physical energy of every actual frame obeys the universal separate-direction bound. -/
theorem energy_lower_bound {N : Type*} [Fintype N] [DecidableEq N]
    (P : Fin m → Matrix Q Q ℂ) (hP : ∀ a, (P a).IsHermitian)
    (X : Curve (Fin m) N Q) (G : Fin m → Curve (Fin m) N Q) (hX : SmoothFrame P X G) :
    baseline P ≤ TorusEnergy.totalEnergy X G := by
  have hc := fun a => TorusEnergy.normalized_connection X (G a) (P a) (hX.2.2.2 a)
  rw [TorusEnergy.total_energy_eq X G P hP hc, baseline]
  have hn := (RCLike.nonneg_iff.mp (TorusEnergy.excess_positive X G hX.2.1).trace_nonneg).1
  change 0 ≤ (TorusEnergy.excess X G).trace.re at hn
  have hs : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  nlinarith

/-- Every attaining frame supplies binary weights, using its actual Fourier coefficients. -/
theorem attaining_compatible {N : Type*} [Fintype N] [DecidableEq N]
    (P : Fin m → Matrix Q Q ℂ) (hP : ∀ a, (P a).IsHermitian)
    (X : Curve (Fin m) N Q) (G : Fin m → Curve (Fin m) N Q) (hX : SmoothFrame P X G)
    (he : TorusEnergy.totalEnergy X G = baseline P) : PositiveDilation.Compatible P := by
  have hc := fun a => TorusEnergy.normalized_connection X (G a) (P a) (hX.2.2.2 a)
  have hz := (TorusEnergy.energy_equality_iff X G hX.2.1 P hP hc).mp he
  exact zero_excess_compatible X G hX.2.1 P hX.2.2.1 hc hz

/-- Common binary weights explicitly construct a smooth frame attaining every directional bound. -/
theorem compatible_attained (P : Fin m → Matrix Q Q ℂ)
    (hP : ∀ a, (P a).IsHermitian) (h : PositiveDilation.Compatible P) :
    baseline P ∈ energyValues P := by
  classical
  obtain ⟨W, hW, hw, hm, ht⟩ := BinaryMomentConstruction.binary_moments P h
  have he := FiniteMomentFrames.realize P hP frequency W hW hw hm
  rw [ht] at he
  simpa only [baseline, ← tr_apply, map_sub, Finset.sum_sub_distrib] using he

/-- The minimum is the separate-direction bound exactly when the common binary witness exists.
`IsLeast` includes attainment, so no unattained infimum is silently promoted to a minimum. -/
theorem minimum_iff_compatible (P : Fin m → Matrix Q Q ℂ) (hP : ∀ a, (P a).IsHermitian) :
    IsLeast (energyValues P) (baseline P) ↔ PositiveDilation.Compatible P := by
  constructor
  · rintro ⟨⟨d, X, G, hX, he⟩, _⟩
    exact attaining_compatible P hP X G hX he
  · intro h
    refine ⟨compatible_attained P hP h, ?_⟩
    rintro z ⟨d, X, G, hX, rfl⟩
    exact energy_lower_bound P hP X G hX

/-- A common isometric compression of commuting orthogonal projections in a finite space.
A sigma of finite row blocks is itself an ordinary finite-dimensional external space. -/
def HasCommutingDilation (P : Fin m → Matrix Q Q ℂ) : Prop :=
  ∃ r : (Fin m → Bool) → ℕ,
  ∃ E : Matrix (Σ b : Fin m → Bool, Fin (r b)) Q ℂ,
  ∃ T : Fin m → Matrix (Σ b : Fin m → Bool, Fin (r b))
    (Σ b : Fin m → Bool, Fin (r b)) ℂ,
    E.conjTranspose * E = 1 ∧ (∀ a, IsStarProjection (T a)) ∧
      (∀ a b, Commute (T a) (T b)) ∧ ∀ a, E.conjTranspose * T a * E = P a

omit [Fintype Q] in
/-- The common positive witness is equivalent to a literal commuting projection dilation. -/
theorem compatible_iff_dilation [Finite Q] (P : Fin m → Matrix Q Q ℂ) :
    PositiveDilation.Compatible P ↔ HasCommutingDilation P := by
  constructor
  · exact PositiveDilation.compatible_has_dilation P
  · rintro ⟨r, E, T, hE, hT, hc, hp⟩
    exact PositiveDilation.dilation_compatible P E T hE hT hc hp

/-- The attained physical minimum, the common binary weights,
and a common commuting projection dilation are equivalent.
Hermitian data suffice; positive-contraction assumptions follow whenever these conditions hold. -/
theorem joint_attainment_criterion (P : Fin m → Matrix Q Q ℂ)
    (hP : ∀ a, (P a).IsHermitian) :
    (IsLeast (energyValues P) (baseline P) ↔ PositiveDilation.Compatible P) ∧
      (PositiveDilation.Compatible P ↔ HasCommutingDilation P) :=
  ⟨minimum_iff_compatible P hP, compatible_iff_dilation P⟩

end

end WignerDilation.OperatorProofs.Support.BinaryAttainment
