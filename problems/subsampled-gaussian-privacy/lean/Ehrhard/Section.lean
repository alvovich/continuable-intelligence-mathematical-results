import Ehrhard.Interval

/-!
# One-dimensional sections

The Ehrhard inequality and the isoperimetric inequality for order-connected sets of the line, and
the symmetrization of one coordinate of a convex set.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Ehrhard

lemma Φ_le_of_forall_lt {a c : ℝ} (h : ∀ b < a, Φ b ≤ c) : Φ a ≤ c := by
  have ht : Tendsto Φ (𝓝[<] a) (𝓝 (Φ a)) := (continuous_Φ.tendsto a).mono_left inf_le_left
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall h)

/-- An order-connected set contains compact intervals of almost the same measure. -/
lemma compact_core {A : Set ℝ} (hA : A.OrdConnected) {a b : ℝ} (hb : b < a)
    (h : Φ a ≤ γ.real A) : ∃ l r : ℝ, l ≤ r ∧ Icc l r ⊆ A ∧ Φ b ≤ Φ r - Φ l := by
  have h1 : Φ b < γ.real A := (strictMono_Φ hb).trans_le h
  have h2 : ENNReal.ofReal (Φ b) < γ A := by
    rw [← ofReal_measureReal (measure_ne_top γ A)]
    exact (ENNReal.ofReal_lt_ofReal_iff ((Φ_pos b).trans h1)).2 h1
  obtain ⟨K, hKA, hK, hKm⟩ := hA.measurableSet.exists_lt_isCompact h2
  have hne : K.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    simp [hn] at hKm
  have hl := hK.sInf_mem hne
  have hr := hK.sSup_mem hne
  have hKI : K ⊆ Icc (sInf K) (sSup K) := fun x hx =>
    ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩
  have hlr : sInf K ≤ sSup K := (hKI hl).2
  refine ⟨sInf K, sSup K, hlr, hA.out (hKA hl) (hKA hr), ?_⟩
  rw [← γ_Icc hlr]
  have h3 : ENNReal.ofReal (Φ b) ≤ γ (Icc (sInf K) (sSup K)) := hKm.le.trans (measure_mono hKI)
  rw [← ofReal_measureReal (measure_ne_top γ _)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).1 h3

/-- The Ehrhard inequality for order-connected sets of the line. -/
theorem line_ehrhard {A₀ A₁ B : Set ℝ} (h₀ : A₀.OrdConnected) (h₁ : A₁.OrdConnected)
    (hB : B.OrdConnected) {t a₀ a₁ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hsub : ∀ x ∈ A₀, ∀ y ∈ A₁, (1 - t) * x + t * y ∈ B)
    (ha₀ : Φ a₀ ≤ γ.real A₀) (ha₁ : Φ a₁ ≤ γ.real A₁) :
    Φ ((1 - t) * a₀ + t * a₁) ≤ γ.real B := by
  refine Φ_le_of_forall_lt fun b hb => ?_
  set d := (1 - t) * a₀ + t * a₁ - b with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  obtain ⟨l₀, r₀, hlr₀, hs₀, hm₀⟩ := compact_core h₀ (show a₀ - d < a₀ by linarith) ha₀
  obtain ⟨l₁, r₁, hlr₁, hs₁, hm₁⟩ := compact_core h₁ (show a₁ - d < a₁ by linarith) ha₁
  have key := interval_ehrhard ht0 ht1 hm₀ hm₁
  have e : (1 - t) * (a₀ - d) + t * (a₁ - d) = b := by rw [hd]; ring
  rw [e] at key
  refine key.trans ?_
  have hlr : (1 - t) * l₀ + t * l₁ ≤ (1 - t) * r₀ + t * r₁ :=
    add_le_add (mul_le_mul_of_nonneg_left hlr₀ (by linarith)) (mul_le_mul_of_nonneg_left hlr₁ ht0)
  rw [← γ_Icc hlr]
  refine measureReal_mono (hB.out ?_ ?_)
  · exact hsub _ (hs₀ (left_mem_Icc.2 hlr₀)) _ (hs₁ (left_mem_Icc.2 hlr₁))
  · exact hsub _ (hs₀ (right_mem_Icc.2 hlr₀)) _ (hs₁ (right_mem_Icc.2 hlr₁))

/-- Gaussian isoperimetry for order-connected sets of the line. -/
theorem line_isoperimetry {A B : Set ℝ} (hA : A.OrdConnected) (hB : B.OrdConnected)
    {x τ : ℝ} (hτ : 0 ≤ τ) (hsub : ∀ y ∈ A, ∀ u, |u| ≤ τ → y + u ∈ B)
    (hx : Φ x ≤ γ.real A) : Φ (x + τ) ≤ γ.real B := by
  refine Φ_le_of_forall_lt fun b hb => ?_
  obtain ⟨l, r, hlr, hs, hm⟩ := compact_core hA (show b - τ < x by linarith) hx
  have key := interval_isoperimetry hτ hm
  rw [sub_add_cancel] at key
  refine key.trans ?_
  rw [← γ_Icc (by linarith : l - τ ≤ r + τ)]
  refine measureReal_mono (hB.out ?_ ?_)
  · have := hsub _ (hs (left_mem_Icc.2 hlr)) (-τ) (by rw [abs_neg, abs_of_nonneg hτ])
    rwa [← sub_eq_add_neg] at this
  · exact hsub _ (hs (right_mem_Icc.2 hlr)) τ (by rw [abs_of_nonneg hτ])

/-- The half-line `{x | Φ x ≤ c}` has measure `c`. -/
lemma γ_level {A : Set ℝ} : γ {x | Φ x ≤ γ.real A} = γ A := by
  rw [← ofReal_measureReal (measure_ne_top γ A)]
  have h0 : 0 ≤ γ.real A := measureReal_nonneg
  have h1 : γ.real A ≤ 1 := measureReal_le_one
  generalize γ.real A = c at h0 h1
  rcases eq_or_lt_of_le h0 with rfl | h0
  · have : {x | Φ x ≤ 0} = ∅ := by
      ext x; simpa using Φ_pos x
    simp [this]
  rcases eq_or_lt_of_le h1 with rfl | h1
  · have : {x | Φ x ≤ 1} = univ := by
      ext x; simpa using (Φ_lt_one x).le
    simp [this]
  · have : {x | Φ x ≤ c} = Iic (Q c) := by
      ext x
      rw [mem_Iic, ← strictMono_Φ.le_iff_le (a := x), Φ_Q h0 h1]; rfl
    rw [this, ← ofReal_measureReal (measure_ne_top γ _), γ_Iic, Φ_Q h0 h1]

lemma γ_level' {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : γ.real {x | Φ x ≤ c} = c := by
  rcases eq_or_lt_of_le h0 with rfl | h0
  · have : {x | Φ x ≤ 0} = ∅ := by
      ext x; simpa using Φ_pos x
    simp [this]
  rcases eq_or_lt_of_le h1 with rfl | h1
  · have : {x | Φ x ≤ 1} = univ := by
      ext x; simpa using (Φ_lt_one x).le
    simp [this]
  · have : {x | Φ x ≤ c} = Iic (Q c) := by
      ext x
      rw [mem_Iic, ← strictMono_Φ.le_iff_le (a := x), Φ_Q h0 h1]; rfl
    rw [this, γ_Iic, Φ_Q h0 h1]

end Ehrhard
