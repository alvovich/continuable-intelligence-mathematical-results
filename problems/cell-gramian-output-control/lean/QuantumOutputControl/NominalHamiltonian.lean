import QuantumOutputControl.SchrodingerFlow

namespace QuantumOutputControl

open QuantumOutputControl MeasureTheory Set Filter Matrix intervalIntegral
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {c n : Type*} [Fintype c] [Fintype n] [DecidableEq n]

/-- The nominal Hamiltonian may use all channels with arbitrary square-integrable real controls. -/
def nominalHamiltonian (H₀ : Matrix n n ℂ) (H : c → Matrix n n ℂ)
    (u : c → ℝ → ℝ) (t : ℝ) : Matrix n n ℂ :=
  H₀ + ∑ k, u k t • H k

omit [Fintype n] [DecidableEq n] in
theorem nominalHamiltonian_hermitian (H₀ : Matrix n n ℂ) (hH₀ : H₀ᴴ = H₀)
    (H : c → Matrix n n ℂ) (hH : ∀ k, (H k)ᴴ = H k) (u : c → ℝ → ℝ) (t : ℝ) :
    (nominalHamiltonian H₀ H u t)ᴴ = nominalHamiltonian H₀ H u t := by
  simp only [nominalHamiltonian, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, star_trivial, hH₀, hH]

/-- Square-integrability on the finite horizon supplies the integrable matrix generator. -/
theorem nominalHamiltonian_integrable {T : ℝ} (hT : 0 ≤ T)
    (H₀ : Matrix n n ℂ) (H : c → Matrix n n ℂ) (u : c → ℝ → ℝ)
    (hu : ∀ k, MemLp (u k) 2 (volume.restrict (Ioc 0 T))) :
    IntervalIntegrable (nominalHamiltonian H₀ H u) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, IntegrableOn]
  let : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) := by infer_instance
  have hi (k : c) : Integrable (fun t ↦ u k t • H k) (volume.restrict (Ioc 0 T)) :=
    ((hu k).integrable one_le_two).smul_const (H k)
  exact (integrable_const H₀).add (integrable_finsetSum Finset.univ fun k _ ↦ hi k)

end

end QuantumOutputControl
