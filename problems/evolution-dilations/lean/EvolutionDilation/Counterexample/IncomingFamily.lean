import Mathlib.Analysis.SpecialFunctions.Log.Basic
import EvolutionDilation.Evolution

/-! The counterexample built from a unitary group and an orthogonal projection. -/

open ContinuousLinearMap Filter Topology

namespace EvolutionDilation

universe u

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A strongly continuous unitary group `U` with an orthogonal projection `Q` whose range is
incoming: invariant under `U a` for `a ≤ 0` and emptied by `U a` as `a → +∞`. -/
structure IncomingData (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] where
  U : ℝ → H →L[𝕜] H
  Q : H →L[𝕜] H
  U_zero : ∀ x, U 0 x = x
  U_add : ∀ (a b : ℝ) (x : H), U (a + b) x = U a (U b x)
  U_norm : ∀ (a : ℝ) (x : H), ‖U a x‖ = ‖x‖
  U_cont : Continuous (fun p : ℝ × H => U p.1 p.2)
  Q_idem : ∀ x, Q (Q x) = Q x
  Q_orth : ∀ x y, inner 𝕜 (Q x) (y - Q y) = 0
  incoming : ∀ a : ℝ, a ≤ 0 → ∀ x, Q (U a (Q x)) = U a (Q x)
  outgoing : ∀ a : ℝ, 0 ≤ a → ∀ x, Q (U a (Q x)) = Q (U a x)
  vanish : ∀ x, Tendsto (fun a : ℝ => Q (U a x)) atTop (𝓝 0)

namespace IncomingData

variable (D : IncomingData 𝕜 H)

/-- `E s = Q U(-log s)` for `s > 0` and `0` otherwise. -/
noncomputable def E (s : ℝ) : H →L[𝕜] H :=
  if 0 < s then D.Q ∘L D.U (-Real.log s) else 0

/-- The family: `T (t, s) = U(log t) ((1 - Q) U(-log t) + E s)` for `t > 0`, and `1` otherwise. -/
noncomputable def T (t s : ℝ) : H →L[𝕜] H :=
  if 0 < t then D.U (Real.log t) ∘L ((1 - D.Q) ∘L D.U (-Real.log t) + D.E s) else 1

theorem E_pos {s : ℝ} (hs : 0 < s) (x : H) : D.E s x = D.Q (D.U (-Real.log s) x) := by
  simp [E, hs]

theorem E_nonpos {s : ℝ} (hs : ¬ 0 < s) (x : H) : D.E s x = 0 := by
  simp [E, hs]

theorem Q_E (s : ℝ) (x : H) : D.Q (D.E s x) = D.E s x := by
  by_cases hs : 0 < s
  · rw [D.E_pos hs, D.Q_idem]
  · rw [D.E_nonpos hs, map_zero]

theorem T_pos {t : ℝ} (ht : 0 < t) (s : ℝ) (x : H) :
    D.T t s x = D.U (Real.log t)
      (D.U (-Real.log t) x - D.Q (D.U (-Real.log t) x) + D.E s x) := by
  simp [T, ht]

theorem T_nonpos {t : ℝ} (ht : ¬ 0 < t) (s : ℝ) : D.T t s = 1 := by
  simp [T, ht]

theorem U_cancel (a : ℝ) (x : H) : D.U a (D.U (-a) x) = x := by
  rw [← D.U_add, add_neg_cancel, D.U_zero]

theorem U_cancel' (a : ℝ) (x : H) : D.U (-a) (D.U a x) = x := by
  rw [← D.U_add, neg_add_cancel, D.U_zero]

theorem U_inner (a : ℝ) (x y : H) : inner 𝕜 (D.U a x) (D.U a y) = inner 𝕜 x y :=
  (LinearMap.norm_map_iff_inner_map_map (D.U a)).mp (D.U_norm a) x y

theorem norm_sq_split (y : H) : ‖y‖ * ‖y‖ = ‖D.Q y‖ * ‖D.Q y‖ + ‖y - D.Q y‖ * ‖y - D.Q y‖ := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (D.Q y) (y - D.Q y) (D.Q_orth y y)
  rwa [add_sub_cancel] at h

theorem norm_Q_le (y : H) : ‖D.Q y‖ ≤ ‖y‖ := by
  rw [mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _), D.norm_sq_split y]
  nlinarith [mul_self_nonneg ‖y - D.Q y‖]

/-- Law (i). -/
theorem T_diag (t : ℝ) : D.T t t = 1 := by
  by_cases ht : 0 < t
  · ext x
    rw [D.T_pos ht, D.E_pos ht, sub_add_cancel, D.U_cancel]
    rfl
  · exact D.T_nonpos ht t

/-- Law (ii). -/
theorem T_comp (t s r : ℝ) (hrs : r ≤ s) (hst : s ≤ t) (hr : 0 ≤ r) :
    D.T t s ∘L D.T s r = D.T t r := by
  by_cases hs : 0 < s
  · have ht : 0 < t := lt_of_lt_of_le hs hst
    ext x
    rw [ContinuousLinearMap.comp_apply, D.T_pos ht, D.T_pos ht, D.T_pos hs, D.E_pos hs]
    set y := D.U (-Real.log s) x with hy
    set e := D.E r x with he
    have ha : -Real.log t + Real.log s ≤ 0 := by
      have := Real.log_le_log hs hst
      linarith
    have hQe : D.Q e = e := D.Q_E r x
    have h1 : D.U (-Real.log s) (D.U (Real.log s) (y - D.Q y + e)) = y - D.Q y + e :=
      D.U_cancel' _ _
    have h2 : D.U (-Real.log t) (D.U (Real.log s) (y - D.Q y + e))
        = D.U (-Real.log t + Real.log s) (y - D.Q y + e) := (D.U_add _ _ _).symm
    have h3 : D.U (-Real.log t + Real.log s) y = D.U (-Real.log t) x := by
      rw [hy, ← D.U_add]
      congr 2
      ring
    have h4 : D.Q (D.U (-Real.log t + Real.log s) (D.Q y)) =
        D.U (-Real.log t + Real.log s) (D.Q y) :=
      D.incoming _ ha y
    have h5 : D.Q (D.U (-Real.log t + Real.log s) e) = D.U (-Real.log t + Real.log s) e := by
      have := D.incoming _ ha e
      rwa [hQe] at this
    rw [h1, h2]
    congr 1
    simp only [map_add, map_sub, D.Q_idem, hQe, h3, h4, h5]
    abel
  · have hs0 : s = 0 := le_antisymm (not_lt.mp hs) (le_trans hr hrs)
    have hr0 : r = 0 := le_antisymm (hs0 ▸ hrs) hr
    subst hs0 hr0
    rw [D.T_nonpos (lt_irrefl 0) 0]
    rfl

/-- Contractivity, on `s ≤ t`. -/
theorem T_norm_le (t s : ℝ) (hst : s ≤ t) : ‖D.T t s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  by_cases ht : 0 < t
  · rw [D.T_pos ht, D.U_norm]
    set y := D.U (-Real.log t) x with hy
    have hxy : ‖x‖ = ‖y‖ := (D.U_norm _ x).symm
    have horth : inner 𝕜 (y - D.Q y) (D.E s x) = 0 := by
      rw [inner_eq_zero_symm, ← D.Q_E s x]
      exact D.Q_orth _ y
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hsplit := D.norm_sq_split y
    have hE : ‖D.E s x‖ ≤ ‖D.Q y‖ := by
      by_cases hs : 0 < s
      · have ha : 0 ≤ -Real.log s + Real.log t := by
          have := Real.log_le_log hs hst
          linarith
        have h1 : D.U (-Real.log s) x = D.U (-Real.log s + Real.log t) y := by
          rw [hy, ← D.U_add]
          congr 2
          ring
        rw [D.E_pos hs, h1, ← D.outgoing _ ha y]
        exact (D.norm_Q_le _).trans (le_of_eq (D.U_norm _ _))
      · rw [D.E_nonpos hs, norm_zero]
        exact norm_nonneg _
    rw [hxy, mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _), hpyth, hsplit]
    nlinarith [mul_self_le_mul_self (norm_nonneg (D.E s x)) hE]
  · rw [D.T_nonpos ht]
    rfl

theorem E_continuous (x : H) : Continuous (fun s => D.E s x) := by
  rw [continuous_iff_continuousAt]
  intro s0
  rcases lt_trichotomy s0 0 with h | h | h
  · have hev : (fun s => D.E s x) =ᶠ[𝓝 s0] fun _ => (0 : H) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact D.E_nonpos (not_lt.mpr (le_of_lt hs)) x
    exact continuousAt_const.congr hev.symm
  · subst h
    rw [ContinuousAt, D.E_nonpos (lt_irrefl 0), Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨A, hA⟩ := (Metric.tendsto_atTop.mp (D.vanish x)) ε hε
    filter_upwards [Iio_mem_nhds (Real.exp_pos (-A))] with s hs
    by_cases hs0 : 0 < s
    · rw [D.E_pos hs0]
      apply hA
      have := (Real.log_lt_iff_lt_exp hs0).mpr hs
      linarith
    · rw [D.E_nonpos hs0, dist_self]
      exact hε
  · have hev : (fun s => D.E s x) =ᶠ[𝓝 s0] fun s => D.Q (D.U (-Real.log s) x) := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact D.E_pos hs x
    have hlog : ContinuousAt (fun s : ℝ => -Real.log s) s0 :=
      (Real.continuousAt_log (ne_of_gt h)).neg
    have hU : ContinuousAt (fun s : ℝ => D.U (-Real.log s) x) s0 :=
      (D.U_cont.tendsto (-Real.log s0, x)).comp (hlog.prodMk_nhds continuousAt_const)
    exact (D.Q.continuous.continuousAt.comp hU).congr hev.symm

/-- Law (iii): sot-continuity on `Δ`. -/
theorem T_sot (b : ℝ) (x : H) : ContinuousOn (fun p : ℝ × ℝ => D.T p.1 p.2 x) (Delta b) := by
  intro p hp
  by_cases ht : 0 < p.1
  · apply ContinuousAt.continuousWithinAt
    have hev : (fun q : ℝ × ℝ => D.T q.1 q.2 x) =ᶠ[𝓝 p] fun q =>
        D.U (Real.log q.1) (D.U (-Real.log q.1) x - D.Q (D.U (-Real.log q.1) x) + D.E q.2 x) := by
      filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds ht)] with q hq
      exact D.T_pos hq q.2 x
    have hlog : ContinuousAt (fun q : ℝ × ℝ => Real.log q.1) p :=
      (Real.continuousAt_log (ne_of_gt ht)).comp continuous_fst.continuousAt
    have hUx : ContinuousAt (fun q : ℝ × ℝ => D.U (-Real.log q.1) x) p :=
      (D.U_cont.tendsto (-Real.log p.1, x)).comp (hlog.neg.prodMk_nhds continuousAt_const)
    have hE : ContinuousAt (fun q : ℝ × ℝ => D.E q.2 x) p :=
      (D.E_continuous x).continuousAt.comp continuous_snd.continuousAt
    have hin : ContinuousAt (fun q : ℝ × ℝ =>
        D.U (-Real.log q.1) x - D.Q (D.U (-Real.log q.1) x) + D.E q.2 x) p :=
      (hUx.sub (D.Q.continuous.continuousAt.comp hUx)).add hE
    have hall : ContinuousAt (fun q : ℝ × ℝ => D.U (Real.log q.1)
        (D.U (-Real.log q.1) x - D.Q (D.U (-Real.log q.1) x) + D.E q.2 x)) p :=
      (D.U_cont.tendsto (Real.log p.1, _)).comp (hlog.prodMk_nhds hin)
    exact hall.congr hev.symm
  · obtain ⟨h2, h21, _⟩ := hp
    have hp1 : p.1 = 0 := le_antisymm (not_lt.mp ht) (le_trans h2 h21)
    have hp2 : p.2 = 0 := le_antisymm (hp1 ▸ h21) h2
    have hp0 : p = (0, 0) := Prod.ext hp1 hp2
    subst hp0
    have hval : D.T (0 : ℝ) 0 x = x := by rw [D.T_nonpos (lt_irrefl 0)]; rfl
    have hkey : ∀ q ∈ Delta b, ‖D.T q.1 q.2 x - x‖ = ‖D.E q.2 x - D.E q.1 x‖ := by
      intro q hq
      by_cases hq1 : 0 < q.1
      · have hx : D.U (Real.log q.1) (D.U (-Real.log q.1) x) = x := D.U_cancel _ x
        rw [D.T_pos hq1, D.E_pos hq1,
          ← D.U_norm (Real.log q.1) (D.E q.2 x - D.Q (D.U (-Real.log q.1) x))]
        congr 1
        simp only [map_sub, map_add, hx]
        abel
      · obtain ⟨g2, g21, _⟩ := hq
        have hq1' : q.1 = 0 := le_antisymm (not_lt.mp hq1) (le_trans g2 g21)
        have hq2' : q.2 = 0 := le_antisymm (hq1' ▸ g21) g2
        rw [hq1', hq2', hval, sub_self, sub_self]
    have hcont : Continuous (fun q : ℝ × ℝ => D.E q.2 x - D.E q.1 x) :=
      ((D.E_continuous x).comp continuous_snd).sub ((D.E_continuous x).comp continuous_fst)
    have h0 : Tendsto (fun q : ℝ × ℝ => ‖D.E q.2 x - D.E q.1 x‖) (𝓝[Delta b] (0, 0)) (𝓝 0) := by
      have h := (hcont.norm.tendsto (0, 0)).mono_left (nhdsWithin_le_nhds (s := Delta b))
      simpa using h
    rw [ContinuousWithinAt, hval, tendsto_iff_norm_sub_tendsto_zero]
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hkey q hq).symm

/-- The family is an evolution family on `Δ`. -/
theorem isEvolutionFamily (b : ℝ) : IsEvolutionFamily b D.T where
  diag := fun t _ => D.T_diag t
  comp := fun t s r hr hrs hst _ => D.T_comp t s r hrs hst hr
  sot := D.T_sot b

/-- The family is contractive on `Δ`. -/
theorem isContractiveOn (b : ℝ) : IsContractiveOn b D.T :=
  fun p hp => D.T_norm_le p.1 p.2 hp.2.1

end IncomingData

end EvolutionDilation
