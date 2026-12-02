import WignerDilation.Support.FiniteMomentFrames
import WignerDilation.Support.BinaryMomentConstruction

/-! # Joint attainment by genuine smooth periodic frames -/

namespace WignerDilation.Support.BinaryAttainment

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

/-- Common binary weights explicitly construct a smooth frame attaining every directional bound. -/
theorem compatible_attained (P : Fin m → Matrix Q Q ℂ)
    (hP : ∀ a, (P a).IsHermitian) (h : PositiveDilation.Compatible P) :
    baseline P ∈ energyValues P := by
  classical
  obtain ⟨W, hW, hw, hm, ht⟩ := BinaryMomentConstruction.binary_moments P h
  have he := FiniteMomentFrames.realize P hP frequency W hW hw hm
  rw [ht] at he
  simpa only [baseline, ← tr_apply, map_sub, Finset.sum_sub_distrib] using he

/-- A common isometric compression of commuting orthogonal projections in a finite space.
A sigma of finite row blocks is itself an ordinary finite-dimensional external space. -/
def HasCommutingDilation (P : Fin m → Matrix Q Q ℂ) : Prop :=
  ∃ r : (Fin m → Bool) → ℕ,
  ∃ E : Matrix (Σ b : Fin m → Bool, Fin (r b)) Q ℂ,
  ∃ T : Fin m → Matrix (Σ b : Fin m → Bool, Fin (r b))
    (Σ b : Fin m → Bool, Fin (r b)) ℂ,
    E.conjTranspose * E = 1 ∧ (∀ a, IsStarProjection (T a)) ∧
      (∀ a b, Commute (T a) (T b)) ∧ ∀ a, E.conjTranspose * T a * E = P a

end

end WignerDilation.Support.BinaryAttainment
