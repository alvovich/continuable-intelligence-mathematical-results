import SubsampledGaussian.ImpliedVolatility
import SubsampledGaussian.Tail
import SubsampledGaussian.TotalVariation

/-!
# Both conjectures from Ehrhard concavity

`LemmaE` is the only input; it is proved in `Ehrhard.LemmaE`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set

namespace SubsampledGaussian

open EhrhardInterface (LemmaE)

/-! ### Dictionary -/

theorem put_prodLik_eq (γ b : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x, max (1 - s * prodLik γ b k x) 0 ∂stdPow k
      = s * (call (stdPow k) (prodLik γ b k) (1 / s) + 1 / s - 1) :=
  integral_put_eq (integrable_prodLik γ b k) (integral_prodLik γ b k) hs

theorem put_lik_eq (a : ℝ) {s : ℝ} (hs : 0 < s) :
    put s a = s * (call (gaussianReal 0 1) (lik a) (1 / s) + 1 / s - 1) :=
  integral_put_eq (integrable_lik a) (integral_lik a) hs

theorem put_eq_call (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    put s a = call (gaussianReal 0 1) (lik a) s := (lik_symm hs a).symm

/-- `δ^R - δ_D = Δ(e^ε)`. -/
theorem deltaRemove_sub {σ γ : ℝ} (hσ : 0 < σ) (hγ : γ ∈ Icc (0 : ℝ) 1) (k : ℕ) (ε : ℝ) :
    deltaRemove σ γ k ε - deltaD σ ε = gap γ (1 / σ) k (1 / σ) (Real.exp ε) := by
  rw [deltaRemove_eq hσ hγ, deltaD_eq_integral hσ]
  rfl

/-- `δ^A - δ_D = e^ε Δ(e^{-ε})`. -/
theorem deltaAdd_sub {σ γ : ℝ} (hσ : 0 < σ) (hγ : γ ∈ Icc (0 : ℝ) 1) (k : ℕ) (ε : ℝ) :
    deltaAdd σ γ k ε - deltaD σ ε
      = Real.exp ε * gap γ (1 / σ) k (1 / σ) (1 / Real.exp ε) := by
  have h : deltaD σ ε = put (Real.exp ε) (1 / σ) := by
    rw [deltaD_eq_integral hσ, put_eq_call _ (Real.exp_pos ε).le]
    rfl
  rw [deltaAdd_eq hσ hγ, h, put_prodLik_eq γ _ k (Real.exp_pos ε), put_lik_eq _ (Real.exp_pos ε),
    gap]
  ring

/-! ### Conjecture 12 -/

theorem deltaAdd_lt_one {σ γ : ℝ} (hσ : 0 < σ) (h0 : 0 < γ) (h1 : γ ≤ 1) (k : ℕ) (ε : ℝ) :
    deltaAdd σ γ k ε < 1 := by
  rw [deltaAdd_eq hσ ⟨h0.le, h1⟩]
  have hp : ∀ x : Fin k → ℝ, 0 < Real.exp ε * prodLik γ (1 / σ) k x := fun x =>
    mul_pos (Real.exp_pos ε) (prodLik_pos h0 h1 _ k x)
  have hlt : ∀ x : Fin k → ℝ, max (1 - Real.exp ε * prodLik γ (1 / σ) k x) 0 < 1 := fun x =>
    max_lt (by linarith [hp x]) zero_lt_one
  have hi : Integrable (fun x => max (1 - Real.exp ε * prodLik γ (1 / σ) k x) 0) (stdPow k) :=
    ((integrable_const 1).sub ((integrable_prodLik γ _ k).const_mul _)).pos_part
  have h := integral_lt_of_le hi (integrable_const 1) (fun x => (hlt x).le) (by
    simp only [hlt, ofPred_true, measure_univ]
    exact one_ne_zero)
  simpa using h

/-- The remove curve dominates the add curve. -/
theorem deltaAdd_le_deltaRemove (hE : LemmaE) {σ γ : ℝ} (hσ : 0 < σ) (h0 : 0 < γ) (h1 : γ < 1)
    (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : deltaAdd σ γ k ε ≤ deltaRemove σ γ k ε := by
  have hγ : γ ∈ Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hs : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hs0 := Real.exp_pos ε
  have := isProbabilityMeasure_subsampled hγ σ
  have := isProbabilityMeasure_power k (subsampled γ σ)
  have := isProbabilityMeasure_power k (gaussian 0 σ)
  rcases (hockeyStick_nonneg hs0.le (power k (gaussian 0 σ)) (power k (subsampled γ σ))).eq_or_lt
    with hc | hc
  · exact hc.symm.le.trans (hockeyStick_nonneg hs0.le _ _)
  · obtain ⟨a, ha, hput⟩ := exists_put_eq hs hc (deltaAdd_lt_one hσ h0 h1.le k ε)
    have hput' : put (Real.exp ε) a = deltaAdd σ γ k ε := hput
    have hzero : gap γ (1 / σ) k a (1 / Real.exp ε) = 0 := by
      have h := hput'
      rw [deltaAdd_eq hσ hγ, put_prodLik_eq γ _ k hs0, put_lik_eq _ hs0] at h
      have h2 := mul_left_cancel₀ hs0.ne' h
      rw [gap]
      linarith
    have hD := crossingData hE h0 h1 (one_div_pos.mpr hσ) k ha
    have hu : 1 / Real.exp ε ≤ Real.exp ε := (div_le_iff₀ hs0).mpr (by nlinarith)
    have h := hD.nonneg_after (one_div_pos.mpr hs0) hzero.ge hu
    rw [gap, ← put_eq_call a hs0.le, hput'] at h
    rw [deltaRemove_eq hσ hγ]
    exact sub_nonneg.mp h

theorem statementAddRemove_of_lemmaE (hE : LemmaE) : StatementAddRemove := by
  intro σ hσ k _ γ hγ ε hε
  have h : deltaAdd σ γ k ε ≤ deltaRemove σ γ k ε := by
    rcases hγ.1.eq_or_lt with h0 | h0
    · rw [← h0, deltaAdd_gamma_zero]
    · rcases hγ.2.eq_or_lt with h1 | h1
      · rw [h1, deltaAdd_gamma_one]
      · exact deltaAdd_le_deltaRemove hE hσ h0 h1 k hε
  exact ⟨max_eq_right h, h⟩

/-! ### Conjecture 4.3 -/

theorem rate_pos {T : ℕ} (hT : 1 < T) : 0 < 1 / (T : ℝ) ∧ 1 / (T : ℝ) < 1 := by
  have h : (1 : ℝ) < T := by exact_mod_cast hT
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr h⟩

theorem deltaP_eq (σ : ℝ) (T : ℕ) (ε : ℝ) :
    deltaP σ T ε = max (deltaRemove σ (1 / T) T ε) (deltaAdd σ (1 / T) T ε) := rfl

/-- The total variation gap is negative. -/
theorem gap_one_neg {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 1 < T) :
    gap (1 / T) (1 / σ) T (1 / σ) 1 < 0 := by
  have h := call_prodLik_lt (rate_pos hT).1 (rate_pos hT).2.le (1 / σ) (one_div_pos.mpr hσ) hT
  have hT0 : (T : ℝ) ≠ 0 := by
    have : 0 < T := zero_lt_one.trans hT
    exact_mod_cast this.ne'
  rw [mul_one_div_cancel hT0, one_mul] at h
  exact sub_neg.mpr h

theorem continuous_gap (γ b : ℝ) (k : ℕ) (a : ℝ) : Continuous (gap γ b k a) :=
  (continuous_call (integrable_prodLik γ b k)).sub (continuous_call (integrable_lik a))

/-- Total variation: the Poisson pair is strictly below the deterministic pair at `ε = 0`. -/
theorem deltaP_zero_lt {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 1 < T) : deltaP σ T 0 < deltaD σ 0 := by
  have hR := deltaRemove_sub hσ (rate_mem hT) T 0
  have hA := deltaAdd_sub hσ (rate_mem hT) T 0
  have hn := gap_one_neg hσ hT
  rw [Real.exp_zero] at hR hA
  rw [div_one, one_mul] at hA
  rw [deltaP_eq]
  exact max_lt (by linarith) (by linarith)

/-- The single crossing point of the two curves. -/
theorem exists_crossing_of_lemmaE (hE : LemmaE) {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 1 < T) :
    ∃ e, 0 < e ∧ deltaD σ e = deltaP σ T e ∧ Separates σ T e e := by
  have hγ := rate_mem hT
  have hb : 0 < 1 / σ := one_div_pos.mpr hσ
  have hD := crossingData hE (rate_pos hT).1 (rate_pos hT).2 hb T hb
  obtain ⟨t₁, ht₁⟩ := tailGap_pos_of_large (rate_pos hT).1 (rate_pos hT).2.le hb hT
  obtain ⟨c, hneg, hpos⟩ := hD.exists_crossing ht₁
  have hcont := continuous_gap (1 / (T : ℝ)) (1 / σ) T (1 / σ)
  have h1 := gap_one_neg hσ hT
  have hc1 : 1 < c := by
    by_contra hcon
    push Not at hcon
    have hev := (hcont.tendsto 1).eventually (gt_mem_nhds h1)
    have hev2 : ∀ᶠ s in nhdsWithin 1 (Ioi 1), gap (1 / T) (1 / σ) T (1 / σ) s < 0 :=
      hev.filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs1, hs2⟩ := (hev2.and self_mem_nhdsWithin).exists
    have hs2' : 1 < s := hs2
    have := hpos s (by linarith) (by linarith)
    linarith
  have hc0 : 0 < c := by linarith
  have hexp : Real.exp (Real.log c) = c := Real.exp_log hc0
  have hadd : ∀ ε, 0 ≤ ε → deltaAdd σ (1 / T) T ε < deltaD σ ε ∨ c ≤ 1 / Real.exp ε := by
    intro ε _
    by_cases h : c ≤ 1 / Real.exp ε
    · exact Or.inr h
    · left
      have hA := deltaAdd_sub hσ hγ T ε
      have hg := hneg _ (one_div_pos.mpr (Real.exp_pos ε)) (not_le.mp h)
      have := mul_neg_of_pos_of_neg (Real.exp_pos ε) hg
      linarith
  have hadd' : ∀ ε, 0 ≤ ε → deltaAdd σ (1 / T) T ε < deltaD σ ε := by
    intro ε hε
    refine (hadd ε hε).resolve_right fun h => ?_
    have h2 : 1 / Real.exp ε ≤ 1 := (div_le_one (Real.exp_pos ε)).mpr (Real.one_le_exp hε)
    linarith
  have hmem : gap (1 / T) (1 / σ) T (1 / σ) c = 0 := by
    refine le_antisymm ?_ ?_
    · have hcl : c ∈ closure (Ioo 0 c) := by
        rw [closure_Ioo hc0.ne]
        exact right_mem_Icc.mpr hc0.le
      exact closure_minimal (fun s hs => (hneg s hs.1 hs.2).le)
        (isClosed_le hcont continuous_const) hcl
    · have hcl : c ∈ closure (Ioi c) := by
        rw [closure_Ioi]
        exact self_mem_Ici
      exact closure_minimal (fun s hs => (hpos s (hc0.trans hs).le hs).le)
        (isClosed_le continuous_const hcont) hcl
  refine ⟨Real.log c, Real.log_pos hc1, ?_, ?_, ?_⟩
  · have hR := deltaRemove_sub hσ hγ T (Real.log c)
    rw [hexp, hmem] at hR
    have hA := hadd' _ (Real.log_pos hc1).le
    rw [deltaP_eq, max_eq_left (by linarith)]
    linarith
  · intro ε hε hlt
    have hs : Real.exp ε < c := (Real.lt_log_iff_exp_lt hc0).mp hlt
    have hR := deltaRemove_sub hσ hγ T ε
    have := hneg _ (Real.exp_pos ε) hs
    rw [deltaP_eq]
    exact max_lt (by linarith) (hadd' ε hε)
  · intro ε hlt
    have hs : c < Real.exp ε := (Real.log_lt_iff_lt_exp hc0).mp hlt
    have hR := deltaRemove_sub hσ hγ T ε
    have := hpos _ (Real.exp_pos ε).le hs
    rw [deltaP_eq]
    exact lt_max_of_lt_left (by linarith)

theorem statementCrossing_of_lemmaE (hE : LemmaE) : StatementCrossing := by
  intro σ hσ T hT
  obtain ⟨e, he, _, hsep⟩ := exists_crossing_of_lemmaE hE hσ hT
  exact ⟨e, e, he.le, he.le, rfl, hsep⟩

/-- Exactly one `ε ≥ 0` has `δ_D(ε) = δ_P(ε)`. -/
theorem existsUnique_crossing_of_lemmaE (hE : LemmaE) {σ : ℝ} (hσ : 0 < σ) {T : ℕ} (hT : 1 < T) :
    ∃! ε, 0 ≤ ε ∧ deltaD σ ε = deltaP σ T ε := by
  obtain ⟨e, he, heq, hsep⟩ := exists_crossing_of_lemmaE hE hσ hT
  refine ⟨e, ⟨he.le, heq⟩, fun ε hε => ?_⟩
  rcases lt_trichotomy ε e with h | h | h
  · exact absurd hε.2 (hsep.1 ε hε.1 h).ne'
  · exact h
  · exact absurd hε.2 (hsep.2 ε h).ne

end SubsampledGaussian
