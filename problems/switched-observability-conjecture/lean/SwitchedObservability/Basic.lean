import SwitchedObservability.Statement

set_option autoImplicit false

/-!
# Exponentials, flows, test inputs
-/

namespace SwitchedObservability

open Filter Topology MeasureTheory

section Exp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exp_smul_add (a : E →L[ℝ] E) (r s : ℝ) (x : E) :
    NormedSpace.exp (r • a) (NormedSpace.exp (s • a) x) = NormedSpace.exp ((r + s) • a) x := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h := NormedSpace.exp_add_of_commute ((Commute.refl a).smul_left r |>.smul_right s)
  rw [add_smul, h]
  rfl

omit [CompleteSpace E] in
theorem exp_of_sq_eq_zero {a : E →L[ℝ] E} (h : a * a = 0) : NormedSpace.exp a = 1 + a := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) a]
  have hz : ∀ n ∉ Finset.range 2, ((n.factorial : ℝ)⁻¹) • a ^ n = 0 := by
    intro n hn
    have hn2 : 2 ≤ n := by simpa [Nat.lt_iff_add_one_le] using hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn2
    rw [pow_add, sq, h, zero_mul, smul_zero]
  rw [tsum_eq_sum hz]
  simp [Finset.sum_range_succ]

omit [CompleteSpace E] in
theorem exp_smul_one (c : ℝ) (x : E) :
    NormedSpace.exp (c • (1 : E →L[ℝ] E)) x = Real.exp c • x := by
  have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := E →L[ℝ] E) c
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  rw [← h, ← Real.exp_eq_exp_ℝ]
  rfl

theorem continuous_exp_smul (a : E →L[ℝ] E) (x : E) :
    Continuous fun s : ℝ => NormedSpace.exp (s • a) x := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have : Continuous fun s : ℝ => NormedSpace.exp (s • a) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact this.clm_apply continuous_const

end Exp

/-- On a space of dimension at most one every linear map is a multiple of the identity. -/
theorem scalar_of_lt_two {n : ℕ} (hn : n < 2) (a : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    ∃ c : ℝ, a = c • 1 := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact ⟨0, by ext x i; exact i.elim0⟩
  · refine ⟨a (fun _ => 1) 0, ?_⟩
    ext x i
    have hx : x = x 0 • fun _ => (1 : ℝ) := by
      funext j
      rw [Subsingleton.elim j 0]
      simp
    rw [Subsingleton.elim i 0]
    conv_lhs => rw [hx, map_smul]
    simp [mul_comm]

/-- The input that is `v` on `[a, b)` and zero elsewhere. -/
noncomputable def step (a b : ℝ) : ℝ → Fin 1 → ℝ := Set.indicator (Set.Ico a b) fun _ _ => 1

theorem step_of_mem {a b r : ℝ} (h : r ∈ Set.Ico a b) : step a b r = fun _ => 1 :=
  Set.indicator_of_mem h _

theorem step_of_notMem {a b r : ℝ} (h : r ∉ Set.Ico a b) : step a b r = 0 :=
  Set.indicator_of_notMem h _

theorem piecewiseContinuous_zero : PiecewiseContinuous (0 : ℝ → Fin 1 → ℝ) := by
  refine ⟨fun r => continuous_const.continuousWithinAt, fun r => ⟨0, tendsto_const_nhds⟩,
    fun a b => ?_⟩
  have : {r ∈ Set.Icc a b | ¬ ContinuousAt (0 : ℝ → Fin 1 → ℝ) r} = ∅ := by
    ext r
    simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun _ => continuous_const.continuousAt
  rw [this]
  exact Set.finite_empty

theorem piecewiseContinuous_step {a b : ℝ} (hab : a < b) : PiecewiseContinuous (step a b) := by
  -- locally constant off `a` and `b`
  have hloc : ∀ r, r ≠ a → r ≠ b → step a b =ᶠ[𝓝 r] fun _ => step a b r := by
    intro r hra hrb
    rcases lt_or_gt_of_ne hra with h | h
    · filter_upwards [Iio_mem_nhds h] with s hs
      rw [step_of_notMem fun hh => absurd hh.1 (not_le.2 hs),
        step_of_notMem fun hh => absurd hh.1 (not_le.2 h)]
    · rcases lt_or_gt_of_ne hrb with h' | h'
      · filter_upwards [Ioo_mem_nhds h h'] with s hs
        rw [step_of_mem ⟨hs.1.le, hs.2⟩, step_of_mem ⟨h.le, h'⟩]
      · filter_upwards [Ioi_mem_nhds h'] with s hs
        rw [step_of_notMem fun hh => absurd hh.2 (not_lt.2 (le_of_lt hs)),
          step_of_notMem fun hh => absurd hh.2 (not_lt.2 h'.le)]
  have hcont : ∀ r, r ≠ a → r ≠ b → ContinuousAt (step a b) r := fun r h1 h2 =>
    (continuousAt_const).congr (hloc r h1 h2).symm
  refine ⟨fun r => ?_, fun r => ?_, fun c d => ?_⟩
  · by_cases h1 : r = a
    · subst h1
      refine (continuousWithinAt_const (b := fun _ => (1 : ℝ))).congr_of_eventuallyEq ?_
        (step_of_mem ⟨le_rfl, hab⟩)
      filter_upwards [Ico_mem_nhdsGE hab] with s hs
      exact step_of_mem hs
    · by_cases h2 : r = b
      · subst h2
        refine (continuousWithinAt_const (b := (0 : Fin 1 → ℝ))).congr_of_eventuallyEq ?_
          (step_of_notMem fun hh => absurd hh.2 (lt_irrefl _))
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact step_of_notMem fun hh => absurd hh.2 (not_lt.2 hs)
      · exact (hcont r h1 h2).continuousWithinAt
  · by_cases h1 : r = a
    · subst h1
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (step_of_notMem fun hh => absurd hh.1 (not_le.2 hs)).symm
    · by_cases h2 : r = b
      · subst h2
        refine ⟨fun _ => 1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ico_mem_nhdsLT hab] with s hs
        exact (step_of_mem hs).symm
      · exact ⟨_, (hcont r h1 h2).tendsto.mono_left nhdsWithin_le_nhds⟩
  · refine (Set.toFinite {a, b}).subset fun r hr => ?_
    by_contra hcon
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcon
    exact hr.2 (hcont r hcon.1 hcon.2)

/-- A continuous function whose integrals over all subintervals of `(0, 1)` vanish is zero there. -/
theorem eq_zero_of_integrals {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ a b, 0 < a → a < b → b < 1 → ∫ r in a..b, g r = 0) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    g s = 0 := by
  have hd : HasDerivAt (fun x => ∫ r in (s / 2)..x, g r) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hz : (fun x => ∫ r in (s / 2)..x, g r) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds (show s / 2 < s by linarith) h1] with x hx
    exact h _ _ (by linarith) hx.1 hx.2
  exact hd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hz)

namespace System

variable {p q : ℕ} (S : System p q)

theorem flow_zero (k : ℕ) (a b : ℝ) (x : Fin (S.n k) → ℝ) :
    S.flow k a b x 0 = NormedSpace.exp ((b - a) • S.A k) x := by
  simp [flow]

theorem flow_congr (k : ℕ) {a b : ℝ} (x : Fin (S.n k) → ℝ) {u v : ℝ → Fin p → ℝ}
    (h : ∀ r ∈ Set.uIcc a b, u r = v r) : S.flow k a b x u = S.flow k a b x v := by
  unfold flow
  congr 1
  exact intervalIntegral.integral_congr fun r hr => by simp only [h r hr]

end System

end SwitchedObservability
