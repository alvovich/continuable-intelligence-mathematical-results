import WignerDilation.OperatorProofs.DeterministicLimits

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators

/-- The usual Hermitian GUE matrix with entry variance `1 / N` from `N²` real coordinates.
An off-diagonal upper-triangular entry uses one real coordinate for each of its real and
imaginary parts, normalized by `sqrt (2 * N)`. The lower entry is determined by Hermiticity. -/
noncomputable def gueMatrix {N : ℕ} (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦
    if i = j then
      (g (i, i) / Real.sqrt N : ℝ)
    else if i < j then
      ⟨g (i, j) / Real.sqrt (2 * N), g (j, i) / Real.sqrt (2 * N)⟩
    else
      ⟨g (j, i) / Real.sqrt (2 * N), -(g (i, j) / Real.sqrt (2 * N))⟩

theorem gueMatrix_isHermitian {N : ℕ} (g : Fin N × Fin N → ℝ) :
    (gueMatrix g).IsHermitian := by
  ext i j
  change star (gueMatrix g j i) = gueMatrix g i j
  rcases lt_trichotomy i j with h | rfl | h
  · apply Complex.ext <;> simp [gueMatrix, h.ne, h.ne', h, not_lt.mpr h.le]
  · simp [gueMatrix]
  · apply Complex.ext <;> simp [gueMatrix, h.ne, h.ne', h, not_lt.mpr h.le]

private theorem trace_sq_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) : realTrace (A * A) = ∑ i, ∑ j, Complex.normSq (A i j) := by
  change (Matrix.trace (A * A)).re = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : A j i = star (A i j) := by
    have h := congrFun (congrFun hA j) i
    exact h.symm
  rw [hji]
  change (A i j * (starRingEnd ℂ) (A i j)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re]

private theorem gueMatrix_normSq_pair {N : ℕ} (hN : 0 < N) (g : Fin N × Fin N → ℝ)
    (i j : Fin N) :
    Complex.normSq (gueMatrix g i j) + Complex.normSq (gueMatrix g j i) =
      (g (i, j) ^ 2 + g (j, i) ^ 2) / (N : ℝ) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hNnonneg : (0 : ℝ) ≤ N := hNreal.le
  have h2N : (0 : ℝ) ≤ 2 * N := by positivity
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [gueMatrix, if_neg h.ne, if_neg h.ne', if_pos h, if_neg (not_lt.mpr h.le),
      Complex.normSq_apply]
    simp only [← pow_two, neg_sq, div_pow, Real.sq_sqrt h2N]
    field_simp
    ring
  · simp only [gueMatrix, if_true, Complex.normSq_ofReal]
    simp only [← pow_two, div_pow, Real.sq_sqrt hNnonneg]
    ring
  · simp only [gueMatrix, if_neg h.ne, if_neg h.ne', if_pos h, if_neg (not_lt.mpr h.le),
      Complex.normSq_apply]
    simp only [← pow_two, neg_sq, div_pow, Real.sq_sqrt h2N]
    field_simp
    ring

/-- The exact identity underlying the normalized chi-squared law for the trace of a GUE square. -/
theorem normalizedTrace_gueMatrix_sq {N : ℕ} (hN : 0 < N) (g : Fin N × Fin N → ℝ) :
    normalizedTrace (gueMatrix g * gueMatrix g) = (∑ p, g p ^ 2) / (N : ℝ) ^ 2 := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  rw [normalizedTrace, trace_sq_isHermitian (gueMatrix_isHermitian g), Fintype.card_fin,
    Fintype.sum_prod_type]
  have hp := congrArg (fun f : Fin N → Fin N → ℝ ↦ ∑ i, ∑ j, f i j)
    (funext fun i ↦ funext fun j ↦ gueMatrix_normSq_pair hN g i j)
  simp only [Finset.sum_add_distrib, add_div, ← Finset.sum_div] at hp
  have hg : (∑ i : Fin N, ∑ j : Fin N, g (j, i) ^ 2) = ∑ i : Fin N, ∑ j : Fin N, g (i, j) ^ 2 :=
    Finset.sum_comm
  have hA : (∑ i : Fin N, ∑ j : Fin N, Complex.normSq (gueMatrix g j i)) =
      ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (gueMatrix g i j) := Finset.sum_comm
  rw [hg, hA] at hp
  have hs : (∑ i : Fin N, ∑ j : Fin N, Complex.normSq (gueMatrix g i j)) =
      (∑ i : Fin N, ∑ j : Fin N, g (i, j) ^ 2) / (N : ℝ) := by linarith
  rw [hs, div_div, pow_two]

end WignerDilation.OperatorProofs
