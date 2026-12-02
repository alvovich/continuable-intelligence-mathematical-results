import ProjectedShapley.BoundedCompactGame

/-! # Finite nets approximate the compact-action log-rate on the same data -/

open Set Filter Function Metric
open scoped Topology

namespace ProjectedShapley

variable {A B X : Type*}

theorem nonempty_finite_net_of_compact [PseudoMetricSpace A] {s : Set A}
    (hs : IsCompact s) (hne : s.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Finset A, q.Nonempty ∧ (q : Set A) ⊆ s ∧
      ∀ a ∈ s, ∃ b ∈ q, dist a b ≤ δ := by
  classical
  obtain ⟨q, hq, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hs.totallyBounded δ hδ
  have near (a : A) (ha : a ∈ s) : ∃ b ∈ hfin.toFinset, dist a b ≤ δ := by
    obtain ⟨b, hb, hd⟩ := Set.mem_iUnion₂.mp (hcover ha)
    exact ⟨b, hfin.mem_toFinset.mpr hb, (Metric.mem_ball.mp hd).le⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb, _⟩ := near a ha
  exact ⟨hfin.toFinset, ⟨b, hb⟩, fun x hx => hq (hfin.mem_toFinset.mp hx), near⟩

private theorem rate_eventually_between {s : Set A} {t : Set B}
    (hs : s.Nonempty) (ht : t.Nonempty) {r : X → A → B → ℝ} {M : ℝ}
    (hr : ∀ x a, a ∈ s → ∀ b, b ∈ t → |r x a b| ≤ M)
    (next : X → A → B → X) (v : X → ℝ) (ρ δ : ℝ)
    (hv : boundedPayoff v) (w : X → ℝ) (hw : boundedPayoff w)
    (h : ∀ x, |setShapley s t r next v x - (v x + ρ)| ≤ δ) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |(((setShapley s t r next)^[n]) w x) / (n : ℝ) - ρ| ≤ δ + ε := by
  obtain ⟨Nv, hNv⟩ := hv
  obtain ⟨Nw, hNw⟩ := hw
  let c := Nv + Nw
  have hL (z : X) : v z + -c ≤ w z := by
    linarith [(abs_le.mp (hNv z)).2, (abs_le.mp (hNw z)).1]
  have hU (z : X) : w z ≤ v z + c := by
    linarith [(abs_le.mp (hNv z)).1, (abs_le.mp (hNw z)).2]
  have hterm (a : ℝ) : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := a)).mul tendsto_inv_atTop_nhds_zero_nat
  have hterm₁ : ∀ᶠ n : ℕ in atTop, -ε < (v x + -c) / (n : ℝ) :=
    (hterm (v x + -c)).eventually_const_lt (neg_lt_zero.mpr hε)
  have hterm₂ : ∀ᶠ n : ℕ in atTop, (v x + c) / (n : ℝ) < ε :=
    (hterm (v x + c)).eventually_lt_const hε
  filter_upwards [hterm₁, hterm₂, eventually_gt_atTop (0 : ℕ)] with n h₁ h₂ hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have ⟨hlo, hhi⟩ := setShapley_iterate_bracket hs ht (next := next) hr v ⟨Nv, hNv⟩
    (ρ - δ) (ρ + δ)
    (fun z => by linarith [(abs_le.mp (h z)).1])
    (fun z => by linarith [(abs_le.mp (h z)).2])
    w ⟨Nw, hNw⟩ (-c) c hL hU n x
  have hl := (div_le_div_iff_of_pos_right hp).mpr hlo
  have hu := (div_le_div_iff_of_pos_right hp).mpr hhi
  rw [← add_assoc, add_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hp.ne'] at hl hu
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Arbitrarily fine stage brackets yield one compact-action log-rate for every bounded tail. -/
theorem compact_game_rate_of_finite_brackets {s : Set A} {t : Set B}
    (hs : s.Nonempty) (ht : t.Nonempty) {r : X → A → B → ℝ} {M : ℝ}
    (hr : ∀ x a, a ∈ s → ∀ b, b ∈ t → |r x a b| ≤ M)
    (next : X → A → B → X)
    (hbr : ∀ δ > 0, ∃ (v : X → ℝ) (ρ : ℝ), boundedPayoff v ∧
      ∀ x, |setShapley s t r next v x - (v x + ρ)| ≤ δ)
    (x₀ : X) :
    ∃ ρ : ℝ,
      (∀ (w : X → ℝ) (x : X), boundedPayoff w →
        Tendsto (fun n : ℕ => (((setShapley s t r next)^[n]) w x) / (n : ℝ)) atTop (𝓝 ρ)) ∧
      ∀ (v : X → ℝ) (a δ : ℝ), boundedPayoff v →
        (∀ x, |setShapley s t r next v x - (v x + a)| ≤ δ) → |ρ - a| ≤ δ := by
  let F := setShapley s t r next
  let W (w : X → ℝ) (x : X) (n : ℕ) := (F^[n]) w x / (n : ℝ)
  have zeroB : boundedPayoff (0 : X → ℝ) := ⟨0, by simp⟩
  have hc : CauchySeq (W 0 x₀) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    have hpos : 0 < ε / 8 := by positivity
    obtain ⟨v, a, hv, ha⟩ := hbr (ε / 8) hpos
    obtain ⟨N, hh⟩ := eventually_atTop.mp
      (rate_eventually_between hs ht hr next v a _ hv 0 zeroB ha x₀ hpos)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have htriangle := abs_sub_le (W 0 x₀ m) a (W 0 x₀ n)
    have h₁ := hh m hm
    have h₂ := hh n hn
    change |W 0 x₀ m - a| ≤ _ at h₁
    change |W 0 x₀ n - a| ≤ _ at h₂
    rw [abs_sub_comm a] at htriangle
    linarith
  obtain ⟨ρ, hρ⟩ := cauchySeq_tendsto_of_complete hc
  have within (v : X → ℝ) (a δ : ℝ) (hv : boundedPayoff v)
      (ha : ∀ x, |F v x - (v x + a)| ≤ δ) : |ρ - a| ≤ δ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have h := (hρ.sub (tendsto_const_nhds (x := a))).abs
    exact le_of_tendsto h (rate_eventually_between hs ht hr next v a δ hv 0 zeroB ha x₀ hε)
  refine ⟨ρ, ?_, within⟩
  intro w x hw
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hε : 0 < ε / 8 := by positivity
  obtain ⟨v, a, hv, ha⟩ := hbr (ε / 8) hε
  have hwρ := within v a (ε / 8) hv ha
  filter_upwards [rate_eventually_between hs ht hr next v a _ hv w hw ha x hε] with n hn
  rw [Real.dist_eq]
  have h := abs_sub_le (W w x n) a ρ
  rw [abs_sub_comm a ρ] at h
  change |W w x n - ρ| < ε
  change |W w x n - a| ≤ _ at hn
  linarith

end ProjectedShapley
