import WignerDilation.OperatorProofs.PencilGaussian

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators

noncomputable section

variable {N : ℕ}

/-- The actual complex coefficient vectors have the normalized identity as their
frame operator on the full complex matrix space. -/
theorem sum_gueEntryCoeff_mul_star (i j k l : Fin N) :
    ∑ q, gueEntryCoeff q i j * star (gueEntryCoeff q k l) =
      if i = k ∧ j = l then (N : ℂ)⁻¹ else 0 := by
  simp_rw [star_gueEntryCoeff_eq]
  exact sum_gueEntryCoeff_mul i j l k

/-- Hilbert–Schmidt pairing of an arbitrary complex probe with one Hermitian
coefficient of the normalized GUE. -/
def gueCoeffPairing (X : Matrix (Fin N) (Fin N) ℂ) (q : Fin N × Fin N) : ℂ :=
  ∑ p : Fin N × Fin N, star (gueEntryCoeff q p.1 p.2) * X p.1 p.2

private theorem star_pairing_mul_pairing (X : Matrix (Fin N) (Fin N) ℂ)
    (q : Fin N × Fin N) :
    star (gueCoeffPairing X q) * gueCoeffPairing X q =
      ∑ p : Fin N × Fin N, ∑ r : Fin N × Fin N,
        (star (X p.1 p.2) * X r.1 r.2) *
          (gueEntryCoeff q p.1 p.2 * star (gueEntryCoeff q r.1 r.2)) := by
  unfold gueCoeffPairing
  rw [star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul, star_star]; ring

/-- Exact Parseval identity on every complex matrix probe, including probes that
are not Hermitian. This is the finite covariance scale needed for fixed pencils. -/
theorem sum_normSq_gueCoeffPairing (X : Matrix (Fin N) (Fin N) ℂ) :
    ∑ q, ‖gueCoeffPairing X q‖ ^ 2 =
      (N : ℝ)⁻¹ * (∑ p : Fin N × Fin N, ‖X p.1 p.2‖ ^ 2) := by
  let B := Fin N × Fin N
  have h (p r : B) :
      ∑ q, gueEntryCoeff q p.1 p.2 * star (gueEntryCoeff q r.1 r.2) =
        if p = r then (N : ℂ)⁻¹ else 0 := by
    rw [sum_gueEntryCoeff_mul_star]
    by_cases he : p = r
    · subst r
      simp
    · have hn : ¬ (p.1 = r.1 ∧ p.2 = r.2) := fun h ↦ he (Prod.ext h.1 h.2)
      rw [if_neg hn, if_neg he]
  have hSq :
      (∑ q, star (gueCoeffPairing X q) * gueCoeffPairing X q) =
        (N : ℂ)⁻¹ * ∑ p : B, star (X p.1 p.2) * X p.1 p.2 := by
    have hs : (∑ q : B, ∑ p : B, ∑ r : B,
      (star (X p.1 p.2) * X r.1 r.2) *
        (gueEntryCoeff q p.1 p.2 * star (gueEntryCoeff q r.1 r.2))) =
        ∑ p : B, ∑ r : B, ∑ q : B,
          (star (X p.1 p.2) * X r.1 r.2) *
            (gueEntryCoeff q p.1 p.2 * star (gueEntryCoeff q r.1 r.2)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hExpanded : (∑ q, star (gueCoeffPairing X q) * gueCoeffPairing X q) =
        ∑ q : B, ∑ p : B, ∑ r : B,
          (star (X p.1 p.2) * X r.1 r.2) *
            (gueEntryCoeff q p.1 p.2 * star (gueEntryCoeff q r.1 r.2)) :=
      Finset.sum_congr rfl fun q _ ↦ star_pairing_mul_pairing X q
    rw [hExpanded, hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    have hOne (r : B) :
        (∑ q : B, (star (X p.1 p.2) * X r.1 r.2) *
          (gueEntryCoeff q p.1 p.2 * star (gueEntryCoeff q r.1 r.2))) =
        (star (X p.1 p.2) * X r.1 r.2) * (if p = r then (N : ℂ)⁻¹ else 0) := by
      rw [← Finset.mul_sum, h]
    simp_rw [hOne]
    rw [Finset.sum_eq_single p]
    · simp [mul_comm (a := (N : ℂ)⁻¹)]
    · intro r _ hr
      simp [Ne.symm hr]
    · exact fun hN ↦ False.elim (hN (Finset.mem_univ p))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp_rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  exact hSq

end

end WignerDilation.OperatorProofs
