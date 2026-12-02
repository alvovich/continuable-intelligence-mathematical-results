import WignerDilation.OperatorProofs.PencilGaussian

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem norm_entry_le_operatorNorm (A : Matrix ι ι ℂ) (i j : ι) :
    ‖A i j‖ ≤ ‖A‖ := by
  let u := EuclideanSpace.single j (1 : ℂ)
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  have hu : u.ofLp = Pi.single j 1 := by
    ext k
    simp [u, EuclideanSpace.single, Pi.single_apply]
  have hAt : (L u) i = A i j := by
    rw [Matrix.ofLp_toEuclideanCLM, hu, Matrix.mulVec_single_one]
    rfl
  have h := (PiLp.norm_apply_le (L u) i).trans (L.le_opNorm u)
  rw [hAt, show ‖u‖ = 1 from by simp [u, EuclideanSpace.single], mul_one,
    show ‖L‖ = ‖A‖ from Matrix.l2_opNorm_toEuclideanCLM A] at h
  exact h

/-- Normalized trace moments can never exceed the same power of the actual
Hilbert operator norm. The proof works even for a non-Hermitian finite matrix. -/
theorem abs_normalizedTrace_pow_le_opNorm_pow (A : Matrix ι ι ℂ) (p : ℕ) :
    |normalizedTrace (A ^ p)| ≤ ‖A‖ ^ p := by
  by_cases h : Nonempty ι
  · let : Nonempty ι := h
    have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    change |(Matrix.trace (A ^ p)).re / (Fintype.card ι : ℝ)| ≤ _
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc
      _ ≤ ‖Matrix.trace (A ^ p)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : ι, ‖(A ^ p) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖A‖ ^ p :=
        Finset.sum_le_sum fun i _ ↦ (norm_entry_le_operatorNorm _ i i).trans (norm_pow_le A p)
      _ = _ := by simp [mul_comm]
  · have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)
    simp [normalizedTrace, h0]

/-- Convergence of one literal normalized trace moment above (r^p) forces the
operator norm eventually above (r). Applied to all fixed even moments of a
faithful tracial comparator, this is the lower-edge argument for pencils. -/
theorem eventually_lt_operatorNorm_of_normalizedTrace_tendsto
    {J : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (A : (n : ℕ) → Matrix (J n) (J n) ℂ) (p : ℕ) {r m : ℝ}
    (hm : r ^ p < m)
    (h : Tendsto (fun n ↦ normalizedTrace (A n ^ p)) atTop (nhds m)) :
    ∀ᶠ n in atTop, r < ‖A n‖ := by
  filter_upwards [h.eventually (Ioi_mem_nhds hm)] with n hn
  by_contra! hLe
  have hPow := pow_le_pow_left₀ (norm_nonneg (A n)) hLe p
  have hBound := (le_abs_self (normalizedTrace (A n ^ p))).trans
    ((abs_normalizedTrace_pow_le_opNorm_pow (A n) p).trans hPow)
  exact (not_lt_of_ge hBound) hn

end WignerDilation.OperatorProofs
