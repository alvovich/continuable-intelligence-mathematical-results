import AndersonCeiling.Main

/-!
# The block form of the uniform improvement

`block_form`: after a fixed number of steps the residual is smaller than the ceiling allows by a
fixed factor, from every step of every run.
-/

set_option autoImplicit false

namespace AndersonCeiling

open Finset Filter
open scoped Topology InnerProductSpace

variable {n : ℕ}

/-- The rescaled mixed points, with the bound by the residual of the same step. -/
theorem exists_rescaled_le {W : Matrix (Fin n) (Fin n) ℝ} {b : E n} {m : ℕ} {x : ℕ → E n}
    (hx : IsRun W b m x) {w : ℝ} (hw : 0 < w) :
    ∃ y : ℕ → E n, Relations (w⁻¹ • realOp W) w m y ∧ Member (w⁻¹ • realOp W) w m y ∧
      y 0 = residual W b (x 0) ∧ (∀ k, residual W b (x (k + 1)) = realOp W (w ^ k • y k)) ∧
      ∀ k, ‖w ^ k • y k‖ ≤ ‖residual W b (x k)‖ := by
  obtain ⟨y, hR, hM, hy0, hres⟩ := exists_rescaled hx hw
  refine ⟨y, hR, hM, hy0, hres, fun k => ?_⟩
  cases k with
  | zero => rw [pow_zero, one_smul, hy0]
  | succ k =>
    have h := hR k 0 (Nat.zero_le m)
    simp only [add_zero, pow_zero, one_mul] at h
    have hwk : 0 < w ^ k := pow_pos hw k
    have h1 : ‖y (k + 1)‖ ≤ ‖(w⁻¹ • realOp W) (y k)‖ := by
      rcases eq_or_ne (y (k + 1)) 0 with h0 | h0
      · rw [h0, norm_zero]; exact norm_nonneg _
      · have hpos : 0 < ‖y (k + 1)‖ := norm_pos_iff.2 h0
        have h2 := real_inner_le_norm (y (k + 1)) ((w⁻¹ • realOp W) (y k))
        rw [h, sq] at h2
        exact le_of_mul_le_mul_left h2 hpos
    rw [hres k, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (pow_pos hw (k + 1)).le,
      Real.norm_of_nonneg hwk.le]
    rw [smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hw.le] at h1
    calc w ^ (k + 1) * ‖y (k + 1)‖ ≤ w ^ (k + 1) * (w⁻¹ * ‖realOp W (y k)‖) := by gcongr
      _ = w ^ k * ‖realOp W (y k)‖ := by rw [pow_succ]; field_simp

/-- If there is no ceiling orbit, one block length and one factor below one serve all steps of all
runs. -/
theorem block_of_no_orbit (W : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (hw0 : 0 < numericalRadius W) (hw1 : numericalRadius W < 1)
    (hno : ¬ ∃ x, IsCeilingOrbit ((numericalRadius W)⁻¹ • realOp W) (numericalRadius W) m x) :
    ∃ (p : ℕ) (c : ℝ), c < 1 ∧ ∀ (b : E n) (x : ℕ → E n), IsRun W b m x → ∀ k,
      ‖residual W b (x (k + p))‖ ≤ c * numericalRadius W ^ p * ‖residual W b (x k)‖ := by
  set w := numericalRadius W with hw
  have hA : Contr (w⁻¹ • realOp W) :=
    contr_smul_realOp W (by positivity) (by rw [← hw, inv_mul_cancel₀ hw0.ne'])
  obtain ⟨C, hC, htail⟩ := exists_tail_bound hA hw0 hw1 m hno
  have hC0 : (0 : ℝ) < C := by linarith
  set q : ℝ := 1 - 1 / C with hq
  have hq0 : 0 < q := by
    rw [hq, sub_pos, div_lt_one hC0]; linarith
  have hq1 : q < 1 := by
    rw [hq]; have : 0 < 1 / C := by positivity
    linarith
  set σ := √q with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hq0
  have hσ1 : σ < 1 := by
    rw [hσ, Real.sqrt_lt' one_pos]; linarith
  have hσ2 : σ ^ 2 = q := Real.sq_sqrt hq0.le
  have hlim : Tendsto (fun i : ℕ => ‖realOp W‖ * √C / w * σ ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1).const_mul (‖realOp W‖ * √C / w)
  obtain ⟨i, hi⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨i + 1, ‖realOp W‖ * √C / w * σ ^ i, hi, fun b x hx k => ?_⟩
  obtain ⟨y, hR, hM, _, hres, hle⟩ := exists_rescaled_le hx hw0
  have h1 := decay_of_tail hC (fun t => ‖y (k + t)‖ ^ 2) (fun s L => by
    have := htail y hR hM (k + s) L
    simpa only [add_assoc] using this) i
  simp only [add_zero] at h1
  have h2 : ‖y (k + i)‖ ≤ √C * σ ^ i * ‖y k‖ := by
    have e : (√C * σ ^ i * ‖y k‖) ^ 2 = q ^ i * (C * ‖y k‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC0.le, ← pow_mul, mul_comm i 2, pow_mul, hσ2]
      ring
    have h3 : ‖y (k + i)‖ ^ 2 ≤ (√C * σ ^ i * ‖y k‖) ^ 2 := by rw [e]; exact h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
  have h4 := hle k
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h4
  have e1 : k + (i + 1) = k + i + 1 := by omega
  have hwne : w ≠ 0 := hw0.ne'
  calc ‖residual W b (x (k + (i + 1)))‖ = ‖realOp W (w ^ (k + i) • y (k + i))‖ := by rw [e1, hres]
    _ ≤ ‖realOp W‖ * ‖w ^ (k + i) • y (k + i)‖ := (realOp W).le_opNorm _
    _ = ‖realOp W‖ * (w ^ (k + i) * ‖y (k + i)‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖realOp W‖ * (w ^ (k + i) * (√C * σ ^ i * ‖y k‖)) := by gcongr
    _ = ‖realOp W‖ * √C / w * σ ^ i * w ^ (i + 1) * (w ^ k * ‖y k‖) := by
      rw [pow_add, pow_succ]; field_simp
    _ ≤ ‖realOp W‖ * √C / w * σ ^ i * w ^ (i + 1) * ‖residual W b (x k)‖ := by gcongr

/-- The block form for matrices that are not spectraloid. -/
theorem block_form (W : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (h : spectralRadius W < numericalRadius W) (h1 : numericalRadius W < 1) :
    ∃ (p : ℕ) (c : ℝ), c < 1 ∧ ∀ (b : E n) (x : ℕ → E n), IsRun W b m x → ∀ k,
      ‖residual W b (x (k + p))‖ ≤ c * numericalRadius W ^ p * ‖residual W b (x k)‖ :=
  block_of_no_orbit W m ((spectralRadius_nonneg W).trans_lt h) h1
    (no_orbit_of_spectralRadius_lt W m h)

end AndersonCeiling
