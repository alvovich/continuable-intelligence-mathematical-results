import WignerDilation.OperatorProofs.PencilParseval
import WignerDilation.OperatorProofs.GUEPolarization

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix
open scoped BigOperators

noncomputable section

variable {N : ℕ}

/-- The actual Hermitian coefficient of a single real Gaussian coordinate. -/
def gueCoeffMatrix (p : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (gueEntryCoeff p)

theorem gueCoeffMatrix_eq_gueMatrix_single (p : Fin N × Fin N) :
    gueCoeffMatrix p = gueMatrix (Pi.single p 1) := by
  ext i j
  change gueEntryCoeff p i j = gueMatrix (Pi.single p 1) i j
  rw [gueMatrix_entry_eq_sum_coeff, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · exact fun h ↦ False.elim (h (Finset.mem_univ p))

theorem gueCoeffMatrix_hermitian (p : Fin N × Fin N) : (gueCoeffMatrix p).IsHermitian := by
  rw [gueCoeffMatrix_eq_gueMatrix_single]
  exact gueMatrix_isHermitian _

/-- The literal coefficient basis is orthogonal for the ordinary complex trace
pairing, with squared Hilbert–Schmidt norm (1/N). -/
theorem trace_gueCoeffMatrix_mul (hN : 0 < N) (p r : Fin N × Fin N) :
    Matrix.trace (gueCoeffMatrix p * gueCoeffMatrix r) =
      if p = r then (N : ℂ)⁻¹ else 0 := by
  let H := gueCoeffMatrix p
  let K := gueCoeffMatrix r
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hReal := normalizedTrace_gueMatrix_mul hN (Pi.single p 1) (Pi.single r 1)
  rw [← gueCoeffMatrix_eq_gueMatrix_single, ← gueCoeffMatrix_eq_gueMatrix_single] at hReal
  let f (q : Fin N × Fin N) : Fin N × Fin N → ℝ := Pi.single q 1
  have hSum : (∑ b : Fin N × Fin N, f p b * f r b) =
      if p = r then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single p]
    · simp [f, Pi.single_apply]
    · intro b _ hb
      simp [f, hb]
    · exact fun hb ↦ False.elim (hb (Finset.mem_univ p))
  change normalizedTrace (H * K) = (∑ b : Fin N × Fin N, f p b * f r b) / _ at hReal
  rw [hSum] at hReal
  change (Matrix.trace (H * K)).re / (Fintype.card (Fin N) : ℝ) = _ at hReal
  rw [Fintype.card_fin] at hReal
  have ht : star (Matrix.trace (H * K)) = Matrix.trace (H * K) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (gueCoeffMatrix_hermitian p).eq,
      (gueCoeffMatrix_hermitian r).eq, Matrix.trace_mul_comm]
  have hi := congrArg Complex.im ht
  change -(Matrix.trace (H * K)).im = (Matrix.trace (H * K)).im at hi
  have hiz : (Matrix.trace (H * K)).im = 0 := by linarith
  change Matrix.trace (H * K) = _
  by_cases hp : p = r
  · rw [if_pos hp]
    apply Complex.ext
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [if_pos hp] at hReal
      field_simp at hReal ⊢
      linarith
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im, hiz]
  · rw [if_neg hp]
    apply Complex.ext
    · rw [if_neg hp] at hReal
      exact (div_eq_zero_iff.mp (by simpa only [zero_div] using hReal)).resolve_right hNr.ne'
    · exact hiz

/-- Exact depolarizing identity of the full normalized Hermitian coefficient basis. -/
theorem sum_gueCoeffMatrix_mul_mul (X : Matrix (Fin N) (Fin N) ℂ) :
    ∑ q : Fin N × Fin N, gueCoeffMatrix q * X * gueCoeffMatrix q =
      ((N : ℂ)⁻¹ * Matrix.trace X) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  let T (q : Fin N × Fin N) (b a : Fin N) : ℂ :=
    gueEntryCoeff q i a * X a b * gueEntryCoeff q b j
  have hSwap : (∑ q : Fin N × Fin N, ∑ b : Fin N, ∑ a : Fin N, T q b a) =
      ∑ b : Fin N, ∑ a : Fin N, ∑ q : Fin N × Fin N, T q b a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hPair (a b : Fin N) : (∑ q : Fin N × Fin N, T q b a) =
      X a b * (if i = j ∧ a = b then (N : ℂ)⁻¹ else 0) := by
    unfold T
    have hReorder (q : Fin N × Fin N) :
        gueEntryCoeff q i a * X a b * gueEntryCoeff q b j =
          X a b * (gueEntryCoeff q i a * gueEntryCoeff q b j) := by ring
    simp_rw [hReorder, ← Finset.mul_sum, sum_gueEntryCoeff_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply,
    Finset.sum_mul, gueCoeffMatrix, Matrix.of_apply]
  change (∑ q : Fin N × Fin N, ∑ b : Fin N, ∑ a : Fin N, T q b a) = _
  rw [hSwap]
  simp_rw [hPair]
  by_cases hij : i = j
  · simp only [hij, true_and, if_true, mul_one, Matrix.trace, Matrix.diag, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ← Finset.sum_mul]
    exact mul_comm _ _
  · simp [hij]

end

end WignerDilation.OperatorProofs
