import AndersonCeiling.Run

/-!
# The two theorems
-/

set_option autoImplicit false

namespace AndersonCeiling

open Finset Filter
open scoped Topology InnerProductSpace ENNReal NNReal

variable {n : ℕ}

/-! ### Orbits and the spectral radius -/

theorem realOp_pow_orbit {W : Matrix (Fin n) (Fin n) ℝ} {w : ℝ} (hw : w ≠ 0) {x : ℕ → E n}
    (hx : ∀ t, x (t + 1) = (w⁻¹ • realOp W) (x t)) (t : ℕ) :
    (realOp W ^ t) (x 0) = w ^ t • x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx t, smul_apply, smul_smul, pow_succ,
      mul_assoc, mul_inv_cancel₀ hw, mul_one]

theorem norm_toComplex_left (u : E n) : ‖toComplex u 0‖ = ‖u‖ := by
  have h := norm_toComplex_sq u 0
  rw [norm_zero] at h
  have h1 : ‖toComplex u 0‖ ^ 2 = ‖u‖ ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem complexOp_pow_toComplex (W : Matrix (Fin n) (Fin n) ℝ) (u : E n) (t : ℕ) :
    (complexOp W ^ t) (toComplex u 0) = toComplex ((realOp W ^ t) u) 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, complexOp_toComplex, map_zero, pow_succ',
      mul_apply_eq_comp]

theorem spectrum_complexOp (W : Matrix (Fin n) (Fin n) ℝ) :
    spectrum ℂ (complexOp W) = spectrum ℂ (W.map (algebraMap ℝ ℂ)) := by
  rw [complexOp]
  exact AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) _

theorem bddAbove_spectralRadius (W : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {t : ℝ | ∃ μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)), t = ‖μ‖} := by
  refine ⟨‖complexOp W‖ * ‖(1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))‖, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  rw [← spectrum_complexOp] at hμ
  exact spectrum.norm_le_norm_mul_of_mem hμ

/-- A vector whose images have norm `w ^ t` forces `w ≤ ρ(W)`. -/
theorem le_spectralRadius_of_orbit (W : Matrix (Fin n) (Fin n) ℝ) {w : ℝ} (hw : 0 < w) (v : E n)
    (hv : ‖v‖ = 1) (h : ∀ t, ‖(realOp W ^ t) v‖ = w ^ t) : w ≤ spectralRadius W := by
  set T := complexOp W with hT
  have hnorm : ∀ t, w ^ t ≤ ‖T ^ t‖ := by
    intro t
    have h1 := (T ^ t).le_opNorm (toComplex v 0)
    rw [hT, complexOp_pow_toComplex, norm_toComplex_left, norm_toComplex_left, h t, hv,
      mul_one] at h1
    exact h1
  have hlim := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius T
  have hge : (w.toNNReal : ℝ≥0∞) ≤ _root_.spectralRadius ℂ T := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h1 : w.toNNReal ^ t ≤ ‖T ^ t‖₊ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_pow, Real.coe_toNNReal w hw.le, coe_nnnorm]
      exact hnorm t
    have h2 : ((w.toNNReal : ℝ≥0∞) ^ t) ≤ (‖T ^ t‖₊ : ℝ≥0∞) := by exact_mod_cast h1
    calc (w.toNNReal : ℝ≥0∞) = ((w.toNNReal : ℝ≥0∞) ^ (t : ℝ)) ^ ((1 : ℝ) / t) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (by positivity), ENNReal.rpow_one]
      _ = ((w.toNNReal : ℝ≥0∞) ^ t) ^ ((1 : ℝ) / t) := by rw [ENNReal.rpow_natCast]
      _ ≤ (‖T ^ t‖₊ : ℝ≥0∞) ^ ((1 : ℝ) / t) := ENNReal.rpow_le_rpow h2 (by positivity)
  have hne : (spectrum ℂ T).Nonempty := by
    have hv0 : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv; exact zero_ne_one hv
    have hc : toComplex v 0 ≠ 0 := fun h0 => by
      have := norm_toComplex_left v
      rw [h0, norm_zero, hv] at this
      exact zero_ne_one this
    have : Nontrivial (EuclideanSpace ℂ (Fin n)) := ⟨⟨_, _, hc⟩⟩
    exact spectrum.nonempty T
  obtain ⟨μ, hμ, hμr⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hne
  rw [← hμr] at hge
  have h3 : w ≤ ‖μ‖ := by
    have h4 : w.toNNReal ≤ ‖μ‖₊ := by exact_mod_cast hge
    have h5 : (w.toNNReal : ℝ) ≤ (‖μ‖₊ : ℝ) := by exact_mod_cast h4
    rwa [Real.coe_toNNReal w hw.le, coe_nnnorm] at h5
  rw [hT, spectrum_complexOp] at hμ
  exact h3.trans (le_csSup (bddAbove_spectralRadius W) ⟨μ, hμ, rfl⟩)

theorem spectralRadius_nonneg (W : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ spectralRadius W := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

theorem no_orbit_of_spectralRadius_lt (W : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (h : spectralRadius W < numericalRadius W) :
    ¬ ∃ x, IsCeilingOrbit ((numericalRadius W)⁻¹ • realOp W) (numericalRadius W) m x := by
  rintro ⟨x, hn, hstep, _, _⟩
  have hw : 0 < numericalRadius W := (spectralRadius_nonneg W).trans_lt h
  refine absurd (le_spectralRadius_of_orbit W hw (x 0) (hn 0) fun t => ?_) (not_le.2 h)
  rw [realOp_pow_orbit hw.ne' hstep, norm_smul, hn, mul_one,
    Real.norm_of_nonneg (pow_nonneg hw.le t)]

/-- **The question.** -/
theorem main : Statement := fun _ m W h h1 =>
  uniformlyBelow_of_no_orbit W m ((spectralRadius_nonneg W).trans_lt h) h1
    (no_orbit_of_spectralRadius_lt W m h)

/-! ### The characterisation -/

/-- A ceiling orbit spans an invariant subspace on which `W` is `w` times an isometry. -/
theorem exists_subspace_of_orbit (W : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (hw : 0 < numericalRadius W) {x : ℕ → E n}
    (hx : IsCeilingOrbit ((numericalRadius W)⁻¹ • realOp W) (numericalRadius W) m x) :
    ∃ V : Submodule ℝ (E n),
      (∀ v ∈ V, realOp W v ∈ V ∧ ‖realOp W v‖ = numericalRadius W * ‖v‖) ∧
      ∃ v ∈ V, v ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m →
        ⟪v, (realOp W ^ j) v⟫_ℝ = numericalRadius W ^ (2 * j) * ‖v‖ ^ 2 := by
  obtain ⟨hn, hstep, hadj, hmom⟩ := hx
  set w := numericalRadius W with hwdef
  set A := w⁻¹ • realOp W with hA
  have hWA : ∀ v, realOp W v = w • A v := fun v => by
    rw [hA, smul_apply, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  have hinv : ∀ v ∈ Submodule.span ℝ (Set.range x),
      (ContinuousLinearMap.adjoint A) (A v) = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨t, rfl⟩ := hv
      rw [← hstep, hadj]
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | smul c v _ hv =>
      have h1 : A (c • v) = c • A v := map_smul A c v
      have h2 : (ContinuousLinearMap.adjoint A) (c • A v) =
        c • (ContinuousLinearMap.adjoint A) (A v) := map_smul _ c _
      rw [h1, h2, hv]
  have hmem : ∀ v ∈ Submodule.span ℝ (Set.range x), A v ∈ Submodule.span ℝ (Set.range x) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨t, rfl⟩ := hv
      rw [← hstep]
      exact Submodule.subset_span ⟨t + 1, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv
  refine ⟨Submodule.span ℝ (Set.range x), fun v hv => ⟨?_, ?_⟩, x 0,
    Submodule.subset_span ⟨0, rfl⟩, ?_, fun j _ hj => ?_⟩
  · rw [hWA]; exact Submodule.smul_mem _ _ (hmem v hv)
  · have h1 : ‖A v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left, hinv v hv,
        real_inner_self_eq_norm_sq]
    have h2 : ‖A v‖ = ‖v‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
    rw [hWA, norm_smul, h2, Real.norm_of_nonneg hw.le]
  · intro h0
    have := hn 0
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · rw [realOp_pow_orbit hw.ne' hstep, real_inner_smul_right, real_inner_comm, hmom j hj, hn]
    ring

/-- On an invariant subspace on which `W` is `w` times an isometry, `W` scales inner products by
`w ^ 2`. -/
theorem inner_realOp_eq {W : Matrix (Fin n) (Fin n) ℝ} {w : ℝ} {V : Submodule ℝ (E n)}
    (hV : ∀ v ∈ V, realOp W v ∈ V ∧ ‖realOp W v‖ = w * ‖v‖) {u v : E n} (hu : u ∈ V) (hv : v ∈ V) :
    ⟪realOp W u, realOp W v⟫_ℝ = w ^ 2 * ⟪u, v⟫_ℝ := by
  have h1 := (hV (u + v) (V.add_mem hu hv)).2
  rw [map_add] at h1
  have h2 : ‖realOp W u + realOp W v‖ ^ 2 = w ^ 2 * ‖u + v‖ ^ 2 := by rw [h1]; ring
  rw [norm_add_sq_real, norm_add_sq_real, (hV u hu).2, (hV v hv).2] at h2
  linarith

theorem pow_mem {W : Matrix (Fin n) (Fin n) ℝ} {w : ℝ} {V : Submodule ℝ (E n)}
    (hV : ∀ v ∈ V, realOp W v ∈ V ∧ ‖realOp W v‖ = w * ‖v‖) {v : E n} (hv : v ∈ V) (k : ℕ) :
    (realOp W ^ k) v ∈ V := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (hV _ ih).1

theorem inner_pow_eq {W : Matrix (Fin n) (Fin n) ℝ} {w : ℝ} {V : Submodule ℝ (E n)}
    (hV : ∀ v ∈ V, realOp W v ∈ V ∧ ‖realOp W v‖ = w * ‖v‖) {v : E n} (hv : v ∈ V) (j i : ℕ) :
    ⟪(realOp W ^ (j + i)) v, (realOp W ^ j) v⟫_ℝ = w ^ (2 * j) * ⟪(realOp W ^ i) v, v⟫_ℝ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : j + 1 + i = (j + i) + 1 := by omega
    rw [e, pow_succ' _ (j + i), pow_succ' _ j, mul_apply_eq_comp,
      mul_apply_eq_comp, inner_realOp_eq hV (pow_mem hV hv _) (pow_mem hV hv _), ih]
    ring

/-- The run that follows the fixed-point iteration at the ceiling. -/
theorem exists_run_of_subspace {W : Matrix (Fin n) (Fin n) ℝ} {w : ℝ} (m : ℕ)
    {V : Submodule ℝ (E n)} (hV : ∀ v ∈ V, realOp W v ∈ V ∧ ‖realOp W v‖ = w * ‖v‖) {v : E n}
    (hv : v ∈ V)
    (hmom : ∀ j : ℕ, 1 ≤ j → j ≤ m → ⟪v, (realOp W ^ j) v⟫_ℝ = w ^ (2 * j) * ‖v‖ ^ 2) :
    ∃ x : ℕ → E n, IsRun W v m x ∧ ∀ k, residual W v (x k) = (realOp W ^ k) v := by
  set x : ℕ → E n := fun k => Nat.rec 0 (fun _ y => realOp W y + v) k with hx
  have hx0 : x 0 = 0 := rfl
  have hxs : ∀ k, x (k + 1) = realOp W (x k) + v := fun _ => rfl
  have hres : ∀ k, residual W v (x k) = (realOp W ^ k) v := by
    intro k
    induction k with
    | zero => simp [residual, hx0]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ← ih, residual, residual, hxs, map_add, map_sub,
        map_add]
      abel
  have hnorm : ∀ k, ‖(realOp W ^ k) v‖ ^ 2 = w ^ (2 * k) * ‖v‖ ^ 2 := by
    intro k
    have h := inner_pow_eq hV hv k 0
    rw [add_zero, real_inner_self_eq_norm_sq, pow_zero, one_apply_eq_self,
      real_inner_self_eq_norm_sq] at h
    exact h
  refine ⟨x, fun k => ⟨fun j => if j = k then 1 else 0, ?_, fun β hβ => ?_, ?_⟩, hres⟩
  · rw [sum_ite_eq' (Icc (k - m) k) k, if_pos (mem_Icc.2 ⟨by omega, le_rfl⟩)]
  · simp only [ite_smul, one_smul, zero_smul]
    rw [sum_ite_eq' (Icc (k - m) k) k, if_pos (mem_Icc.2 ⟨by omega, le_rfl⟩)]
    set r := residual W v (x k) with hr
    have h1 : ⟪r, ∑ j ∈ Icc (k - m) k, β j • residual W v (x j)⟫_ℝ = ‖r‖ ^ 2 := by
      rw [inner_sum]
      have h2 : ∀ j ∈ Icc (k - m) k, ⟪r, β j • residual W v (x j)⟫_ℝ = β j * ‖r‖ ^ 2 := by
        intro j hj
        have hj' := mem_Icc.1 hj
        obtain ⟨i, hi⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
        rw [real_inner_smul_right, hr, hres, hres, hnorm k, hi, inner_pow_eq hV hv j i]
        congr 1
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [pow_zero, one_apply_eq_self, real_inner_self_eq_norm_sq, add_zero]
        · rw [real_inner_comm, hmom i hpos (by omega)]
          ring
      rw [sum_congr rfl h2, ← sum_mul, hβ, one_mul]
    rcases eq_or_ne r 0 with h0 | h0
    · rw [h0, norm_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖r‖ := norm_pos_iff.2 h0
      have h3 := real_inner_le_norm r (∑ j ∈ Icc (k - m) k, β j • residual W v (x j))
      rw [h1, sq] at h3
      exact le_of_mul_le_mul_left h3 hpos
  · simp only [ite_smul, one_smul, zero_smul]
    rw [sum_ite_eq' (Icc (k - m) k) k, if_pos (mem_Icc.2 ⟨by omega, le_rfl⟩), hxs]

/-- **The characterisation.** -/
theorem main_ceiling : StatementCeiling := by
  intro n m W hw0 hw1
  set w := numericalRadius W with hw
  tfae_have 1 → 2 := by
    rintro ⟨K, τ, hτ0, hτw, h⟩ b x hx
    have hK := (h b x hx).1
    have hq : Tendsto (fun k : ℕ => K * ‖residual W b (x 0)‖ * (τ / w) ^ k) atTop (𝓝 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hτ0.le hw0.le)
        ((div_lt_one hw0).2 hτw)
      simpa using h1.const_mul (K * ‖residual W b (x 0)‖)
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) hq
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc ‖residual W b (x k)‖ ≤ K * τ ^ k * ‖residual W b (x 0)‖ := hK k
      _ = _ := by field_simp
  tfae_have 2 → 3 := by
    rintro h ⟨V, hV, v, hv, hv0, hmom⟩
    obtain ⟨x, hx, hres⟩ := exists_run_of_subspace m hV hv hmom
    have h1 := h v x hx
    have h2 : ∀ k, ‖residual W v (x k)‖ / w ^ k = ‖v‖ := by
      intro k
      have h3 := inner_pow_eq hV hv k 0
      rw [add_zero, real_inner_self_eq_norm_sq, pow_zero, one_apply_eq_self,
        real_inner_self_eq_norm_sq] at h3
      have h4 : ‖(realOp W ^ k) v‖ ^ 2 = (w ^ k * ‖v‖) ^ 2 := by rw [h3]; ring
      have h5 := (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4
      rw [hres, h5]
      field_simp
    simp only [h2] at h1
    exact hv0 (norm_eq_zero.1 (tendsto_nhds_unique h1 tendsto_const_nhds).symm)
  tfae_have 3 → 1 := fun h =>
    uniformlyBelow_of_no_orbit W m hw0 hw1 fun ⟨_, hx⟩ => h (exists_subspace_of_orbit W m hw0 hx)
  tfae_finish

end AndersonCeiling
