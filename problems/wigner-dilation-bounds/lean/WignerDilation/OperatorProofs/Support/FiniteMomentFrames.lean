import WignerDilation.OperatorProofs.Support.TorusFrameModel
import WignerDilation.Support.MatrixTracePairing

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Exact smooth realization of every finite positive Fourier moment family -/

namespace WignerDilation.OperatorProofs.Support.FiniteMomentFrames

open Matrix MatrixTracePairing TorusFourier TorusMoments BinaryAttainment
open scoped BigOperators ComplexOrder ContDiff

noncomputable section

variable {m : ℕ} {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι]

/-- Finite positive moment weights construct a genuine C∞ frame with exactly the prescribed
connections and energy. Repeated frequencies and zero-rank blocks are permitted. -/
theorem realize (P : Fin m → Matrix Q Q ℂ) (hP : ∀ a, (P a).IsHermitian)
    (n : ι → Fin m → ℤ) (W : ι → Matrix Q Q ℂ) (hW : ∀ i, (W i).PosSemidef)
    (hw : ∑ i, W i = 1) (hp : ∀ a, ∑ i, (n i a : ℝ) • W i = P a) :
    (4 * Real.pi ^ 2) * ((∑ i, (∑ a, (n i a : ℝ) ^ 2) * tr (W i)) -
      ∑ a, tr (P a * P a)) ∈ energyValues P := by
  classical
  choose r _ C hC using fun i => MinimumGramFactor.exists_minimum_factor (W i) (hW i)
  let N := Σ i : ι, Fin (r i)
  let X₀ := FourierFrameConstruction.curve r n C
  let G₀ := FourierFrameConstruction.derivative r n C
  let e : Fin (Fintype.card N) ≃ N := (Fintype.equivFin N).symm
  let X : Curve (Fin m) (Fin (Fintype.card N)) Q := fun j i => X₀ (e j) i
  let G (a : Fin m) : Curve (Fin m) (Fin (Fintype.card N)) Q := fun j i => G₀ a (e j) i
  have hd : ∀ a, IsDerivative X (G a) a := fun a j i =>
    FourierFrameConstruction.isDerivative r n C a (e j) i
  have hc : ∀ a x, (value X x).conjTranspose * value (normalizedDerivative (G a)) x = P a := by
    intro a x
    change (value (fun j i => X₀ (e j) i) x).conjTranspose *
      value (fun j i => normalizedDerivative (G₀ a) (e j) i) x = P a
    rw [row_reindex_gram e X₀ (normalizedDerivative (G₀ a))]
    simpa only [hC, hp] using FourierFrameConstruction.normalized_connection r n C a x
  have hh : ∀ a,
      integratedGram (normalizedDerivative (G a)) (normalizedDerivative (G a)) =
        ∑ i, (n i a : ℝ) ^ 2 • W i := by
    intro a
    apply integratedGram_eq
    intro x
    change (value (fun j i => normalizedDerivative (G₀ a) (e j) i) x).conjTranspose *
      value (fun j i => normalizedDerivative (G₀ a) (e j) i) x = _
    rw [row_reindex_gram e (normalizedDerivative (G₀ a)) (normalizedDerivative (G₀ a))]
    simpa only [hC] using FourierFrameConstruction.normalized_second_moment r n C a x
  refine ⟨Fintype.card N, X, G, ?_, ?_⟩
  · refine ⟨?_, hd, ?_, ?_⟩
    · intro j i
      exact FourierFrameConstruction.smooth r n C (e j) i
    · intro x
      rw [row_reindex_gram e X₀ X₀]
      exact FourierFrameConstruction.frame_normalization r n C (by simpa [hC] using hw) x
    · intro a x
      rw [TorusEnergy.derivative_value (G a) x, Matrix.mul_smul, hc]
  · rw [TorusEnergy.total_energy_eq X G P hP hc]
    congr 1
    rw [TorusEnergy.excess]
    simp only [hh, integratedGram_eq X _ _ (hc _)]
    change (∑ a, tr (P a - P a * P a)) +
      tr (∑ a, ((∑ i, (n i a : ℝ) ^ 2 • W i) - P a)) = _
    simp only [map_sum, map_sub, map_smul, smul_eq_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.sum_mul]
    ring

end

end WignerDilation.OperatorProofs.Support.FiniteMomentFrames
