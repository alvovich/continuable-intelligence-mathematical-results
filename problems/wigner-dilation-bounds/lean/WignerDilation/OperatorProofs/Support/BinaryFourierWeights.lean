import WignerDilation.OperatorProofs.Support.TorusMoments
import WignerDilation.OperatorProofs.Support.PositiveDilation

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # From zero excess of a real torus frame to its common binary witness -/

namespace WignerDilation.OperatorProofs.Support.BinaryFourierWeights

open scoped BigOperators ComplexOrder
open Matrix TorusFourier TorusMoments

noncomputable section

/-- Integer frequencies corresponding to the finite binary cube. -/
def frequency {d : Type*} (b : d → Bool) : d → ℤ := fun a => if b a then 1 else 0

theorem frequency_injective {d : Type*} : Function.Injective (frequency (d := d)) := by
  intro a b h
  funext i
  have hi := congrFun h i
  cases ha : a i <;> cases hb : b i <;> simp_all [frequency]

/-- The image is exactly the zero-cost lattice. -/
theorem frequency_range {d : Type*} (n : d → ℤ) :
    n ∈ Set.range frequency ↔ ∀ a, n a = 0 ∨ n a = 1 := by
  classical
  constructor
  · rintro ⟨b, rfl⟩ a
    simp only [frequency]
    split_ifs <;> simp
  · intro h
    refine ⟨fun a => decide (n a = 1), ?_⟩
    funext a
    rcases h a with ha | ha <;> simp [frequency, ha]

/-- Restriction of a genuine convergent Fourier sum to binary support. -/
theorem sum_binary {d V : Type*} [Fintype d] [DecidableEq d] [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [T2Space V] (f : (d → ℤ) → V) (S : V)
    (hS : HasSum f S) (hs : ∀ n, (∃ a, n a ≠ 0 ∧ n a ≠ 1) → f n = 0) :
    (∑ b : d → Bool, f (frequency b)) = S := by
  have hz (n : d → ℤ) (hn : n ∉ Set.range frequency) : f n = 0 := by
    rw [frequency_range] at hn
    push Not at hn
    exact hs n hn
  exact (hasSum_fintype (fun b => f (frequency b))).unique
    ((frequency_injective.hasSum_iff hz).mpr hS)

variable {m : ℕ} {N Q : Type*} [Fintype N] [Finite Q] [DecidableEq Q]

/-- An actual normalized torus frame with zero excess determines common positive binary weights. -/
theorem zero_excess_compatible (X : Curve (Fin m) N Q) (G : Fin m → Curve (Fin m) N Q)
    (hd : ∀ a, IsDerivative X (G a) a) (P : Fin m → Matrix Q Q ℂ)
    (hn : ∀ x, (value X x).conjTranspose * value X x = 1)
    (hc : ∀ a x, (value X x).conjTranspose * value (normalizedDerivative (G a)) x = P a)
    (he : (∑ a, (integratedGram (normalizedDerivative (G a)) (normalizedDerivative (G a)) -
      integratedGram X (normalizedDerivative (G a)))) = 0) : PositiveDilation.Compatible P := by
  let W (n : Fin m → ℤ) := (coefficient X n).conjTranspose * coefficient X n
  have hs := (excess_zero_iff X G hd).mp he
  have hw (n : Fin m → ℤ) (h : ∃ a, n a ≠ 0 ∧ n a ≠ 1) : W n = 0 := by
    simp [W, hs n h]
  refine ⟨fun b => W (frequency b), fun _ => Matrix.posSemidef_conjTranspose_mul_self _, ?_, ?_⟩
  · exact sum_binary W 1 (hasSum_weights X hn) hw
  · intro a
    have hp : HasSum (fun n : Fin m → ℤ => (n a : ℝ) • W n) (P a) := by
      convert hasSum_first_moment X (G a) a (hd a) using 1
      exact (integratedGram_eq X (normalizedDerivative (G a)) (P a) (hc a)).symm
    have heq := sum_binary (fun n : Fin m → ℤ => (n a : ℝ) • W n) (P a) hp
      (fun n h => by rw [hw n h, smul_zero])
    convert heq using 1
    apply Finset.sum_congr rfl
    intro b _
    cases hb : b a <;> simp [frequency, hb]

end

end WignerDilation.OperatorProofs.Support.BinaryFourierWeights
