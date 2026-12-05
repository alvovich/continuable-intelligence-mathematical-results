import AndersonCeiling.Window

/-!
# From a run of `AA(m)` to the rescaled sequence of mixed points
-/

set_option autoImplicit false

namespace AndersonCeiling

open Finset Filter
open scoped Topology InnerProductSpace

variable {n : ℕ}

/-- A minimiser over an affine set is orthogonal to its directions. -/
theorem inner_eq_zero_of_minimal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (y d : V) (h : ∀ t : ℝ, ‖y‖ ≤ ‖y + t • d‖) : ⟪y, d⟫_ℝ = 0 := by
  by_contra hne
  have hd : 0 < ‖d‖ ^ 2 := by
    rcases eq_or_ne d 0 with rfl | hd
    · rw [inner_zero_right] at hne; exact absurd rfl hne
    · have := norm_pos_iff.2 hd; positivity
  have h1 := h (-⟪y, d⟫_ℝ / ‖d‖ ^ 2)
  have h2 : ‖y‖ ^ 2 ≤ ‖y + (-⟪y, d⟫_ℝ / ‖d‖ ^ 2) • d‖ ^ 2 := by gcongr
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
  have h3 : 2 * (-⟪y, d⟫_ℝ / ‖d‖ ^ 2 * ⟪y, d⟫_ℝ) + (-⟪y, d⟫_ℝ / ‖d‖ ^ 2) ^ 2 * ‖d‖ ^ 2 =
      -(⟪y, d⟫_ℝ ^ 2 / ‖d‖ ^ 2) := by
    field_simp
    ring
  have h4 : 0 < ⟪y, d⟫_ℝ ^ 2 / ‖d‖ ^ 2 := by positivity
  linarith

/-- The mixed points of a run. -/
theorem exists_mixed {W : Matrix (Fin n) (Fin n) ℝ} {b : E n} {m : ℕ} {x : ℕ → E n}
    (hx : IsRun W b m x) :
    ∃ (Y : ℕ → E n) (α : ℕ → ℕ → ℝ), Y 0 = residual W b (x 0) ∧
      (∀ k, residual W b (x (k + 1)) = realOp W (Y k)) ∧
      (∀ k, ∑ j ∈ Icc (k - m) k, α k j = 1) ∧
      (∀ k, Y k = ∑ j ∈ Icc (k - m) k, α k j • residual W b (x j)) ∧
      ∀ k i, i ∈ Icc (k - m) k → ⟪Y k, residual W b (x i)⟫_ℝ = ‖Y k‖ ^ 2 := by
  choose α h1 h2 h3 using hx
  refine ⟨fun k => ∑ j ∈ Icc (k - m) k, α k j • residual W b (x j), α, ?_, ?_, h1,
    fun _ => rfl, ?_⟩
  · have h := h1 0
    simp only [Nat.zero_sub, Icc_self, sum_singleton] at h ⊢
    rw [h, one_smul]
  · intro k
    rw [residual, h3 k, map_sum, map_sum]
    simp only [map_smul, residual, map_add, map_sub, smul_add, smul_sub, sum_add_distrib,
      sum_sub_distrib, ← sum_smul, h1 k, one_smul]
    abel
  · intro k i hi
    set y := ∑ j ∈ Icc (k - m) k, α k j • residual W b (x j) with hy
    have h : ⟪y, residual W b (x i) - y⟫_ℝ = 0 := by
      refine inner_eq_zero_of_minimal _ _ fun t => ?_
      set β : ℕ → ℝ := fun j => α k j + t * ((if j = i then 1 else 0) - α k j) with hβ
      have hβ1 : ∑ j ∈ Icc (k - m) k, β j = 1 := by
        simp only [hβ]
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_eq' (Icc (k - m) k) i, if_pos hi,
          h1 k]
        ring
      have hβ2 : ∑ j ∈ Icc (k - m) k, β j • residual W b (x j) =
          y + t • (residual W b (x i) - y) := by
        simp only [hβ, add_smul, mul_smul, sub_smul, ite_smul, one_smul, zero_smul]
        rw [sum_add_distrib, ← smul_sum, sum_sub_distrib, sum_ite_eq' (Icc (k - m) k) i, if_pos hi]
      rw [← hβ2]
      exact h2 k β hβ1
    rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero] at h
    exact h

/-- The rescaled mixed points satisfy the relations of the window. -/
theorem exists_rescaled {W : Matrix (Fin n) (Fin n) ℝ} {b : E n} {m : ℕ} {x : ℕ → E n}
    (hx : IsRun W b m x) {w : ℝ} (hw : 0 < w) :
    ∃ y : ℕ → E n, Relations (w⁻¹ • realOp W) w m y ∧ Member (w⁻¹ • realOp W) w m y ∧
      y 0 = residual W b (x 0) ∧
      ∀ k, residual W b (x (k + 1)) = realOp W (w ^ k • y k) := by
  obtain ⟨Y, α, hY0, hres, hα, hYα, horth⟩ := exists_mixed hx
  have hw' : w ≠ 0 := hw.ne'
  refine ⟨fun k => w⁻¹ ^ k • Y k, ?_, ?_, ?_, ?_⟩
  · intro s j hj
    have h := horth (s + j + 1) (s + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [hres s] at h
    simp only
    rw [smul_apply, map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, h,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have e : w⁻¹ ^ (s + j + 1) * (w⁻¹ * w⁻¹ ^ s) = w ^ j * (w⁻¹ ^ (s + j + 1)) ^ 2 := by
      have e1 : w ^ j * w⁻¹ ^ j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw', one_pow]
      calc w⁻¹ ^ (s + j + 1) * (w⁻¹ * w⁻¹ ^ s)
          = (w ^ j * w⁻¹ ^ j) * (w⁻¹ ^ (s + j + 1) * (w⁻¹ * w⁻¹ ^ s)) := by rw [e1, one_mul]
        _ = w ^ j * (w⁻¹ ^ (s + j + 1)) ^ 2 := by ring
    rw [← mul_assoc, ← mul_assoc, mul_assoc (w⁻¹ ^ (s + j + 1)), e]
    ring
  · intro s hs
    refine ⟨fun j => α (s + 1) (s + 1 - j), ?_, ?_⟩
    · rw [← hα (s + 1)]
      refine sum_nbij' (fun j => s + 1 - j) (fun i => s + 1 - i) ?_ ?_ ?_ ?_ ?_
      · intro j hj; have := mem_range.1 hj; exact mem_Icc.2 ⟨by omega, by omega⟩
      · intro i hi; have := mem_Icc.1 hi; exact mem_range.2 (by omega)
      · intro j hj; have := mem_range.1 hj; change s + 1 - (s + 1 - j) = j; omega
      · intro i hi; have := mem_Icc.1 hi; change s + 1 - (s + 1 - i) = i; omega
      · intro j _; rfl
    · simp only
      rw [hYα (s + 1), smul_sum]
      symm
      refine sum_nbij' (fun j => s + 1 - j) (fun i => s + 1 - i) ?_ ?_ ?_ ?_ ?_
      · intro j hj; have := mem_range.1 hj; exact mem_Icc.2 ⟨by omega, by omega⟩
      · intro i hi; have := mem_Icc.1 hi; exact mem_range.2 (by omega)
      · intro j hj; have := mem_range.1 hj; change s + 1 - (s + 1 - j) = j; omega
      · intro i hi; have := mem_Icc.1 hi; change s + 1 - (s + 1 - i) = i; omega
      · intro j hj
        have hj' := mem_range.1 hj
        have e1 : s + 1 - j = s - j + 1 := by omega
        rw [e1, hres (s - j), smul_apply, map_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        have e2 : s + 1 = j + 1 + (s - j) := by omega
        calc α (s + 1) (s - j + 1) * w⁻¹ ^ j * w⁻¹ * w⁻¹ ^ (s - j)
            = w⁻¹ ^ (j + 1 + (s - j)) * α (s + 1) (s - j + 1) := by ring
          _ = w⁻¹ ^ (s + 1) * α (s + 1) (s - j + 1) := by rw [← e2]
  · simp [hY0]
  · intro k
    rw [hres k, smul_smul, ← mul_pow, mul_inv_cancel₀ hw', one_pow, one_smul]

/-- A bound for the energy of every tail gives geometric decay. -/
theorem decay_of_tail {C : ℝ} (hC : 2 ≤ C) (a : ℕ → ℝ)
    (h : ∀ k L, ∑ t ∈ range L, a (k + t) ≤ C * a k) (k : ℕ) :
    a k ≤ (1 - 1 / C) ^ k * (C * a 0) := by
  have hC0 : (0 : ℝ) < C := by linarith
  have hq : 0 ≤ 1 - 1 / C := by
    rw [sub_nonneg, div_le_one hC0]; linarith
  have key : ∀ k L, ∑ t ∈ range L, a (k + t) ≤ (1 - 1 / C) ^ k * (C * a 0) := by
    intro k
    induction k with
    | zero => intro L; simpa using h 0 L
    | succ k ih =>
      intro L
      have h1 : ∑ t ∈ range (L + 1), a (k + t) = ∑ t ∈ range L, a (k + 1 + t) + a k := by
        rw [sum_range_succ', add_zero]
        congr 1
        refine sum_congr rfl fun t _ => ?_
        congr 1; omega
      have h2 := h k (L + 1)
      have h3 : ∑ t ∈ range (L + 1), a (k + t) ≤ (1 - 1 / C) ^ k * (C * a 0) := ih (L + 1)
      set S := ∑ t ∈ range (L + 1), a (k + t)
      have h4 : S / C ≤ a k := by rw [div_le_iff₀ hC0]; linarith
      calc ∑ t ∈ range L, a (k + 1 + t) = S - a k := by rw [h1]; ring
        _ ≤ (1 - 1 / C) * S := by
          have : (1 - 1 / C) * S = S - S / C := by ring
          rw [this]; linarith
        _ ≤ (1 - 1 / C) * ((1 - 1 / C) ^ k * (C * a 0)) := by gcongr
        _ = (1 - 1 / C) ^ (k + 1) * (C * a 0) := by ring
  have := key k 1
  simpa using this

/-! ### Errors and residuals -/

theorem norm_inner_realOp_le (W : Matrix (Fin n) (Fin n) ℝ) (e : E n) :
    ⟪e, realOp W e⟫_ℝ ≤ numericalRadius W * ‖e‖ ^ 2 := by
  have h := norm_inner_complexOp_le W (toComplex e 0)
  rw [complexOp_toComplex, inner_toComplex, norm_toComplex_sq] at h
  simp only [inner_zero_left, map_zero, inner_zero_right, add_zero, sub_zero,
    Complex.ofReal_zero, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Complex.norm_real] at h
  exact (le_abs_self _).trans h

theorem error_le (W : Matrix (Fin n) (Fin n) ℝ) (b x z : E n) (hz : residual W b z = 0) :
    (1 - numericalRadius W) * ‖x - z‖ ≤ ‖residual W b x‖ := by
  set e := x - z with he
  have h1 : residual W b x = realOp W e - e := by
    have : residual W b x = residual W b x - residual W b z := by rw [hz, sub_zero]
    rw [this, residual, residual, he, map_sub]; abel
  rcases eq_or_ne e 0 with h0 | h0
  · rw [h0]; simp
  · have hpos : 0 < ‖e‖ := norm_pos_iff.2 h0
    have h2 : (1 - numericalRadius W) * ‖e‖ ^ 2 ≤ ⟪e, e - realOp W e⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have := norm_inner_realOp_le W e
      linarith
    have h3 : ⟪e, e - realOp W e⟫_ℝ ≤ ‖e‖ * ‖residual W b x‖ := by
      rw [h1, ← norm_neg (realOp W e - e), neg_sub]
      exact real_inner_le_norm _ _
    have h4 : ‖e‖ * ((1 - numericalRadius W) * ‖e‖) ≤ ‖e‖ * ‖residual W b x‖ := by
      calc ‖e‖ * ((1 - numericalRadius W) * ‖e‖) = (1 - numericalRadius W) * ‖e‖ ^ 2 := by ring
        _ ≤ _ := h2.trans h3
    exact le_of_mul_le_mul_left h4 hpos

theorem limsup_le_of_geometric (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) {K τ : ℝ} (hK : 0 ≤ K) (hτ : 0 < τ)
    (h : ∀ k, a k ≤ K * τ ^ k) :
    limsup (fun k : ℕ => a k ^ ((1 : ℝ) / k)) atTop ≤ τ := by
  have hlim : Tendsto (fun k : ℕ => (K + 1) ^ ((1 : ℝ) / k) * τ) atTop (𝓝 τ) := by
    have h1 : Tendsto (fun k : ℕ => (K + 1) ^ ((1 : ℝ) / k)) atTop (𝓝 ((K + 1) ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl (by positivity))
    rw [Real.rpow_zero] at h1
    simpa using h1.mul_const τ
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (k : ℕ) ≠ 0 := hk.ne'
    have h1 : a k ≤ (K + 1) * τ ^ k := (h k).trans (by gcongr; linarith)
    calc a k ^ ((1 : ℝ) / k) ≤ ((K + 1) * τ ^ k) ^ ((1 : ℝ) / k) :=
          Real.rpow_le_rpow (ha k) h1 (by positivity)
      _ = (K + 1) ^ ((1 : ℝ) / k) * τ := by
          rw [Real.mul_rpow (by positivity) (by positivity), one_div,
            Real.pow_rpow_inv_natCast hτ.le hk']
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun k => Real.rpow_nonneg (ha k) _

/-- The tail bound gives a uniform factor below `w`. -/
theorem uniformlyBelow_of_no_orbit (W : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (hw0 : 0 < numericalRadius W) (hw1 : numericalRadius W < 1)
    (hno : ¬ ∃ x, IsCeilingOrbit ((numericalRadius W)⁻¹ • realOp W) (numericalRadius W) m x) :
    UniformlyBelow W m (numericalRadius W) := by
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
  set τ := w * σ with hτ
  have hτ0 : 0 < τ := by positivity
  have hτw : τ < w := by rw [hτ]; nlinarith
  set K := max 1 (‖realOp W‖ * √C / τ) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hbound : ∀ (b : E n) (x : ℕ → E n), IsRun W b m x →
      ∀ k, ‖residual W b (x k)‖ ≤ K * τ ^ k * ‖residual W b (x 0)‖ := by
    intro b x hx k
    obtain ⟨y, hR, hM, hy0, hres⟩ := exists_rescaled hx hw0
    cases k with
    | zero =>
      rw [pow_zero, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) hK1
    | succ k =>
      have h1 := decay_of_tail hC (fun k => ‖y k‖ ^ 2)
        (fun k L => htail y hR hM k L) k
      have h2 : ‖y k‖ ≤ √C * σ ^ k * ‖y 0‖ := by
        have e : (√C * σ ^ k * ‖y 0‖) ^ 2 = q ^ k * (C * ‖y 0‖ ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hC0.le, ← pow_mul, mul_comm k 2, pow_mul, hσ2]
          ring
        have h3 : ‖y k‖ ^ 2 ≤ (√C * σ ^ k * ‖y 0‖) ^ 2 := by rw [e]; exact h1
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
      have hτne : τ ≠ 0 := hτ0.ne'
      calc ‖residual W b (x (k + 1))‖ = ‖realOp W (w ^ k • y k)‖ := by rw [hres]
        _ ≤ ‖realOp W‖ * ‖w ^ k • y k‖ := (realOp W).le_opNorm _
        _ = ‖realOp W‖ * (w ^ k * ‖y k‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ ‖realOp W‖ * (w ^ k * (√C * σ ^ k * ‖y 0‖)) := by gcongr
        _ = ‖realOp W‖ * √C / τ * τ ^ (k + 1) * ‖residual W b (x 0)‖ := by
          rw [hy0, pow_succ, hτ, mul_pow]
          field_simp
        _ ≤ K * τ ^ (k + 1) * ‖residual W b (x 0)‖ := by
          gcongr
          exact le_max_right _ _
  refine ⟨K, τ, hτ0, hτw, fun b x hx => ⟨hbound b x hx, fun z hz => ?_⟩⟩
  refine limsup_le_of_geometric (fun k => ‖x k - z‖) (fun _ => norm_nonneg _)
    (K := (1 - w)⁻¹ * (K * ‖residual W b (x 0)‖)) ?_ hτ0 fun k => ?_
  · have : 0 < 1 - w := by linarith
    positivity
  · have h1w : 0 < 1 - w := by linarith
    have h1 := (error_le W b (x k) z hz).trans (hbound b x hx k)
    calc ‖x k - z‖ = (1 - w)⁻¹ * ((1 - w) * ‖x k - z‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1w.ne', one_mul]
      _ ≤ (1 - w)⁻¹ * (K * τ ^ k * ‖residual W b (x 0)‖) := by gcongr
      _ = _ := by ring

end AndersonCeiling
