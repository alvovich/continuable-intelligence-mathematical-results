import APQuadratic.Convex
import APQuadratic.Poly

/-!
# Error bounds and Hölder regularity

In dimension at most `p`, on bounded sets, a point at which all functions are at most `ε` lies
within `c ε ^ (d ^ (-p))` of the solution set (`errorBound`). For several sets the first passage to
a subspace costs only a multiple of the distance to the sets (`holder`).
-/

set_option autoImplicit false

namespace APQuadratic

open Finset
open scoped InnerProductSpace

/-- The exponent `d ^ (-p)`. -/
noncomputable def ex (d p : ℕ) : ℝ := ((1 : ℝ) / d) ^ p

theorem ex_pos {d : ℕ} (hd : 1 ≤ d) (p : ℕ) : 0 < ex d p := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  rw [ex]; positivity

theorem ex_succ (d p : ℕ) : ex d (p + 1) = ex d p * (1 / d) := by
  rw [ex, ex, pow_succ]

theorem one_div_natCast_le_one {d : ℕ} (hd : 1 ≤ d) : (1 : ℝ) / d ≤ 1 := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_one (by linarith)]
  exact h1

theorem ex_le_one {d : ℕ} (hd : 1 ≤ d) (p : ℕ) : ex d p ≤ 1 := by
  rw [ex]
  exact pow_le_one₀ (by positivity) (one_div_natCast_le_one hd)

theorem rpow_le_of_le {ε ρ a b : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) (hb : 0 < b) (hab : b ≤ a) :
    ε ^ a ≤ ρ ^ (a - b) * ε ^ b := by
  rcases hε.lt_or_eq with h | h
  · have e : a = (a - b) + b := by ring
    conv_lhs => rw [e, Real.rpow_add h]
    gcongr
  · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow hb.ne', mul_zero]

/-- The statement of the error bound in dimension at most `p`. -/
def ErrorBound (d p : ℕ) : Prop :=
  ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U],
    Module.finrank ℝ U ≤ p → ∀ (ι : Type) (J : Finset ι) (f : ι → U → ℝ),
      (∀ j ∈ J, IsCP d (f j)) → ∀ s : U, (∀ j ∈ J, f j s ≤ 0) → ∀ R ρ : ℝ, 0 ≤ R → 0 ≤ ρ →
        ∃ c : ℝ, 0 ≤ c ∧ ∀ u : U, ‖u‖ ≤ R → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ρ → (∀ j ∈ J, f j u ≤ ε) →
          ∃ v, (∀ j ∈ J, f j v ≤ 0) ∧ ‖u - v‖ ≤ c * ε ^ ex d p

/-- Passage to a subspace of smaller dimension. -/
theorem ErrorBound.drop {d p : ℕ} (hp : ErrorBound d p) {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (K : Submodule ℝ U)
    (hK : Module.finrank ℝ K ≤ p) {ι : Type} (J : Finset ι) (f : ι → U → ℝ)
    (hf : ∀ j ∈ J, IsCP d (f j)) (s : U) (hs : ∀ j ∈ J, f j s ≤ 0) (R ρ : ℝ) (hR : 0 ≤ R)
    (hρ : 0 ≤ ρ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : U, ‖u‖ ≤ R → ∀ ε ω : ℝ, 0 ≤ ε → 0 ≤ ω → ε ≤ ρ → ω ≤ ρ →
      (∀ j ∈ J, f j u ≤ ε) → (∃ k ∈ K, ‖u - s - k‖ ≤ ω) →
        ∃ v, (∀ j ∈ J, f j v ≤ 0) ∧ ‖u - v‖ ≤ ω + c * (ε + ω) ^ ex d p := by
  set R' := R + ‖s‖ + ρ with hR'
  have hR'0 : 0 ≤ R' := by positivity
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz J f hf (R' + ‖s‖)
  obtain ⟨c, hc, h⟩ := hp K hK ι J (fun j k => f j (s + k)) (fun j hj => (hf j hj).restrict s K) 0
    (fun j hj => by simpa using hs j hj) R' ((1 + L) * (2 * ρ)) hR'0 (by positivity)
  refine ⟨c * (1 + L) ^ ex d p, by positivity, fun u hu ε ω hε hω hερ hωρ hfu hk => ?_⟩
  obtain ⟨k, hkK, hkω⟩ := hk
  have hknorm : ‖k‖ ≤ R' := by
    have e : k = u - s - (u - s - k) := by abel
    calc ‖k‖ = ‖u - s - (u - s - k)‖ := by rw [← e]
      _ ≤ ‖u - s‖ + ‖u - s - k‖ := norm_sub_le _ _
      _ ≤ (‖u‖ + ‖s‖) + ω := by gcongr; exact norm_sub_le _ _
      _ ≤ R' := by rw [hR']; linarith
  have hres : ∀ j ∈ J, f j (s + k) ≤ (1 + L) * (ε + ω) := by
    intro j hj
    have h1 := hlip j hj (s + k) u
      ((norm_add_le s k).trans (by linarith)) (by have := norm_nonneg s; linarith)
    have h2 : ‖s + k - u‖ ≤ ω := by
      have e : s + k - u = -(u - s - k) := by abel
      rw [e, norm_neg]; exact hkω
    have h3 := hfu j hj
    have h4 : L * ‖s + k - u‖ ≤ L * ω := by gcongr
    nlinarith
  have hε' : (1 + L) * (ε + ω) ≤ (1 + L) * (2 * ρ) := by gcongr; linarith
  obtain ⟨v, hv, hdist⟩ := h ⟨k, hkK⟩ hknorm _ (by positivity) hε' hres
  refine ⟨s + v, hv, ?_⟩
  have hdist' : ‖k - (v : U)‖ ≤ c * ((1 + L) * (ε + ω)) ^ ex d p := hdist
  have e : u - (s + v) = (u - s - k) + (k - v) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)] at hdist'
  linarith

section Multipliers

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {ι : Type} {d : ℕ}

/-- Multipliers of a system without a point at which all functions are negative, at a solution. -/
theorem exists_multipliers (J : Finset ι) (f : ι → U → ℝ) (hf : ∀ j ∈ J, IsCP d (f j)) (s : U)
    (hs : ∀ j ∈ J, f j s ≤ 0) (hno : ¬ ∃ u, ∀ j ∈ J, f j u < 0) :
    ∃ (c : ι → ℝ) (l : ι → U →L[ℝ] ℝ), (∀ j, 0 ≤ c j) ∧ (∃ j ∈ J, 0 < c j) ∧
      (∀ j ∈ J, ∀ h, f j s + l j h ≤ f j (s + h)) ∧ (∀ j ∈ J, c j * f j s = 0) ∧
      ∑ j ∈ J, c j • l j = 0 ∧ ∀ u, 0 ≤ ∑ j ∈ J, c j * f j u := by
  classical
  obtain ⟨c, hc, hpos, hsum⟩ := alternative J f (fun j hj => (hf j hj).1) hno
  have h1 : ∀ j ∈ J, c j * f j s ≤ 0 := fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos (hc j) (hs j hj)
  have h2 : ∑ j ∈ J, c j * f j s = 0 := le_antisymm (sum_nonpos h1) (hsum s)
  have hzero : ∀ j ∈ J, c j * f j s = 0 := (sum_eq_zero_iff_of_nonpos h1).1 h2
  refine ⟨c, fun j => fderiv ℝ (f j) s, hc, hpos, fun j hj h => (hf j hj).add_le s h, hzero, ?_,
    hsum⟩
  have hder : HasFDerivAt (fun u => ∑ j ∈ J, c j * f j u) (∑ j ∈ J, c j • fderiv ℝ (f j) s) s :=
    HasFDerivAt.fun_sum fun j hj => ((hf j hj).hasFDerivAt s).const_mul (c j)
  have hmin : IsLocalMin (fun u => ∑ j ∈ J, c j * f j u) s :=
    Filter.Eventually.of_forall fun u => by
      change ∑ j ∈ J, c j * f j s ≤ ∑ j ∈ J, c j * f j u
      rw [h2]
      exact hsum u
  exact hmin.hasFDerivAt_eq_zero hder

theorem sum_apply_zero {J : Finset ι} {c : ι → ℝ} {l : ι → U →L[ℝ] ℝ}
    (hl : ∑ j ∈ J, c j • l j = 0) (h : U) : ∑ j ∈ J, c j * l j h = 0 := by
  have := congrArg (fun L : U →L[ℝ] ℝ => L h) hl
  simpa only [_root_.sum_apply, smul_apply, smul_eq_mul, zero_apply] using this

/-- If the weighted sum vanishes, a function with a positive multiplier is affine and small. -/
theorem affine_bound (J : Finset ι) (f : ι → U → ℝ) (s : U) (c : ι → ℝ) (l : ι → U →L[ℝ] ℝ)
    (hc : ∀ j, 0 ≤ c j) (hB : ∀ j ∈ J, ∀ h, f j s + l j h ≤ f j (s + h))
    (hzero : ∀ j ∈ J, c j * f j s = 0) (hl : ∑ j ∈ J, c j • l j = 0)
    (hF : ∀ u, ∑ j ∈ J, c j * f j u = 0) (j₀ : ι) (hj₀ : j₀ ∈ J) (hc₀ : 0 < c j₀) :
    (∀ h, f j₀ (s + h) = l j₀ h) ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ h, (∀ j ∈ J, f j (s + h) ≤ ε) →
      |l j₀ h| ≤ (1 + (∑ j ∈ J, c j) / c j₀) * ε := by
  classical
  have hle : ∀ h, ∀ j ∈ J, c j * l j h ≤ c j * f j (s + h) := by
    intro h j hj
    have h1 := mul_le_mul_of_nonneg_left (hB j hj h) (hc j)
    have h2 := hzero j hj
    linarith
  have hfirst : ∀ h, f j₀ (s + h) = l j₀ h := by
    intro h
    have h1 : ∑ j ∈ J, c j * l j h = ∑ j ∈ J, c j * f j (s + h) := by
      rw [sum_apply_zero hl, hF]
    have h2 := (sum_eq_sum_iff_of_le (hle h)).1 h1 j₀ hj₀
    exact (mul_left_cancel₀ hc₀.ne' h2).symm
  refine ⟨hfirst, fun ε hε h hfu => ?_⟩
  have hΛ : 0 ≤ ∑ j ∈ J, c j := sum_nonneg fun j _ => hc j
  have hquot : 0 ≤ (∑ j ∈ J, c j) / c j₀ := by positivity
  have hupper : l j₀ h ≤ ε := by rw [← hfirst]; exact hfu j₀ hj₀
  have hterm : ∀ j ∈ J, c j * l j h ≤ c j * ε := fun j hj =>
    (hle h j hj).trans (mul_le_mul_of_nonneg_left (hfu j hj) (hc j))
  have hsum0 : ∑ j ∈ J, c j * l j h = 0 := sum_apply_zero hl h
  have hlower : -(c j₀ * l j₀ h) ≤ (∑ j ∈ J, c j) * ε := by
    have h1 : c j₀ * l j₀ h + ∑ j ∈ J.erase j₀, c j * l j h = 0 := by
      rw [add_sum_erase J (fun j => c j * l j h) hj₀]; exact hsum0
    have h2 : ∑ j ∈ J.erase j₀, c j * l j h ≤ ∑ j ∈ J.erase j₀, c j * ε :=
      sum_le_sum fun j hj => hterm j (mem_of_mem_erase hj)
    have h3 : ∑ j ∈ J.erase j₀, c j * ε ≤ (∑ j ∈ J, c j) * ε := by
      rw [sum_mul]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => mul_nonneg (hc j) hε
    linarith
  have hlower' : -(l j₀ h) ≤ (∑ j ∈ J, c j) / c j₀ * ε := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
    linarith
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith [mul_nonneg hquot hε]

end Multipliers

/-- **The error bound.** -/
theorem errorBound {d : ℕ} (hd : 1 ≤ d) (p : ℕ) : ErrorBound d p := by
  classical
  have hδ0 : (0 : ℝ) < 1 / d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hδ1 : (1 : ℝ) / d ≤ 1 := one_div_natCast_le_one hd
  induction p with
  | zero =>
    intro U _ _ _ hU ι J f hf s hs R ρ hR hρ
    have h0 : Module.finrank ℝ U = 0 := Nat.le_zero.1 hU
    have hsub : Subsingleton U := Module.finrank_zero_iff.1 h0
    refine ⟨0, le_rfl, fun u _ ε _ _ _ => ⟨s, hs, ?_⟩⟩
    rw [Subsingleton.elim u s, sub_self, norm_zero, zero_mul]
  | succ p ih =>
    intro U _ _ _ hU ι J f hf s hs R ρ hR hρ
    set a := ex d p with ha
    have ha0 : 0 < a := ex_pos hd p
    have ha1 : a ≤ 1 := ex_le_one hd p
    have hsucc : ex d (p + 1) = a * (1 / d) := ex_succ d p
    set b : ℝ := a * (1 / d) with hb
    have hb0 : 0 < b := by positivity
    have hba : b ≤ a := by rw [hb]; exact mul_le_of_le_one_right ha0.le hδ1
    have hbδ : b ≤ 1 / d := by rw [hb]; exact mul_le_of_le_one_left hδ0.le ha1
    induction J using Finset.strongInduction with
    | H J ihJ =>
      by_cases hslater : ∃ u, ∀ j ∈ J, f j u < 0
      · obtain ⟨u₀, h₀⟩ := hslater
        obtain ⟨c, hc, h⟩ := slater_bound J f (fun j hj => (hf j hj).1) u₀ h₀ R hR
        refine ⟨c * ρ ^ (1 - b), by positivity, fun u hu ε hε hερ hfu => ?_⟩
        obtain ⟨v, hv, hdist⟩ := h u hu ε hε hfu
        refine ⟨v, hv, hdist.trans ?_⟩
        rw [hsucc, mul_assoc]
        gcongr
        have := rpow_le_of_le hε hερ hb0 (hba.trans ha1)
        rwa [Real.rpow_one] at this
      · obtain ⟨c, l, hc, ⟨j₀, hj₀, hc₀⟩, hB, hzero, hl, hpos⟩ :=
          exists_multipliers J f hf s hs hslater
        set Λ := ∑ j ∈ J, c j with hΛ
        have hΛ0 : 0 ≤ Λ := sum_nonneg fun j _ => hc j
        by_cases hT0 : ∀ u, ∑ j ∈ J, c j * f j u = 0
        · -- the weighted sum vanishes
          obtain ⟨hfirst, hbound⟩ := affine_bound J f s c l hc hB hzero hl hT0 j₀ hj₀ hc₀
          by_cases hl0 : l j₀ = 0
          · -- the function `f j₀` is zero
            have hss : J.erase j₀ ⊂ J := erase_ssubset hj₀
            obtain ⟨C, hC, h⟩ := ihJ (J.erase j₀) hss (fun j hj => hf j (mem_of_mem_erase hj))
              (fun j hj => hs j (mem_of_mem_erase hj))
            refine ⟨C, hC, fun u hu ε hε hερ hfu => ?_⟩
            obtain ⟨v, hv, hdist⟩ := h u hu ε hε hερ fun j hj => hfu j (mem_of_mem_erase hj)
            refine ⟨v, fun j hj => ?_, hdist⟩
            rcases eq_or_ne j j₀ with rfl | hne
            · have e : v = s + (v - s) := by abel
              rw [e, hfirst, hl0, zero_apply]
            · exact hv j (mem_erase.2 ⟨hne, hj⟩)
          · obtain ⟨C, hC, hker⟩ := exists_ker_functional (l j₀) hl0
            set K : Submodule ℝ U := LinearMap.ker (l j₀ : U →ₗ[ℝ] ℝ) with hK
            have hKfin : Module.finrank ℝ K ≤ p := finrank_ker_le hU _ fun h => hl0 (by
              ext x
              exact congrArg (fun L : U →ₗ[ℝ] ℝ => L x) h)
            set D := C * (1 + Λ / c j₀) with hD
            have hD0 : 0 ≤ D := by positivity
            obtain ⟨c', hc', hdrop⟩ := ih.drop K hKfin J f hf s hs R (ρ + D * ρ) hR (by positivity)
            refine ⟨D * ρ ^ (1 - b) + c' * ((1 + D) ^ a * ρ ^ (a - b)), by positivity,
              fun u hu ε hε hερ hfu => ?_⟩
            have hωρ : D * ε ≤ ρ + D * ρ := by
              have := mul_le_mul_of_nonneg_left hερ hD0
              linarith
            have hDρ : 0 ≤ D * ρ := mul_nonneg hD0 hρ
            obtain ⟨v, hv, hdist⟩ := hdrop u hu ε (D * ε) hε (by positivity) (by linarith) hωρ hfu
              (by
                obtain ⟨k, hk, hkd⟩ := hker (u - s)
                refine ⟨k, ?_, hkd.trans ?_⟩
                · rw [hK, LinearMap.mem_ker]; exact hk
                · have e : s + (u - s) = u := by abel
                  have := hbound ε hε (u - s) (by rw [e]; exact hfu)
                  rw [hD, mul_assoc]
                  gcongr)
            refine ⟨v, hv, hdist.trans ?_⟩
            rw [hsucc]
            have e1 : ε + D * ε = (1 + D) * ε := by ring
            rw [e1, Real.mul_rpow (by positivity) hε]
            have h1 := rpow_le_of_le hε hερ hb0 (hba.trans ha1)
            rw [Real.rpow_one] at h1
            have h2 := rpow_le_of_le hε hερ hb0 hba
            calc D * ε + c' * ((1 + D) ^ a * ε ^ a)
                ≤ D * (ρ ^ (1 - b) * ε ^ b) +
                  c' * ((1 + D) ^ a * (ρ ^ (a - b) * ε ^ b)) := by gcongr
              _ = _ := by ring
        · -- the weighted sum is not zero
          push Not at hT0
          have hFs : ∑ j ∈ J, c j * f j s = 0 := sum_eq_zero hzero
          obtain ⟨K, hKtop, -, C, hC, hker⟩ := exists_zero_subspace hd (IsCP.sum J f c hc hf) hpos
            hFs hT0 (R + ‖s‖) (by positivity)
          have hKfin : Module.finrank ℝ K ≤ p := by
            have := Submodule.finrank_lt hKtop
            omega
          set D := C * Λ ^ ((1 : ℝ) / d) with hD
          have hD0 : 0 ≤ D := by positivity
          obtain ⟨c', hc', hdrop⟩ := ih.drop K hKfin J f hf s hs R (ρ + D * ρ ^ ((1 : ℝ) / d)) hR
            (by positivity)
          refine ⟨D * ρ ^ ((1 : ℝ) / d - b) + c' * (ρ ^ (1 - (1 : ℝ) / d) + D) ^ a, by positivity,
            fun u hu ε hε hερ hfu => ?_⟩
          have hsq : ε ^ ((1 : ℝ) / d) ≤ ρ ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hε hερ hδ0.le
          have hDρ : 0 ≤ D * ρ ^ ((1 : ℝ) / d) := by positivity
          have hωρ : D * ε ^ ((1 : ℝ) / d) ≤ ρ + D * ρ ^ ((1 : ℝ) / d) := by
            have := mul_le_mul_of_nonneg_left hsq hD0
            linarith
          obtain ⟨v, hv, hdist⟩ := hdrop u hu ε (D * ε ^ ((1 : ℝ) / d)) hε (by positivity)
            (by linarith) hωρ hfu (by
              obtain ⟨k, hk, hkd⟩ := hker (u - s) ((norm_sub_le u s).trans (by linarith))
              refine ⟨k, hk, hkd.trans ?_⟩
              have e : s + (u - s) = u := by abel
              have h1 : ∑ j ∈ J, c j * f j (s + (u - s)) ≤ Λ * ε := by
                rw [e, hΛ, sum_mul]
                exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hfu j hj) (hc j)
              rw [hD, mul_assoc, ← Real.mul_rpow hΛ0 hε]
              have h2 := Real.rpow_le_rpow (hpos _) h1 hδ0.le
              gcongr)
          refine ⟨v, hv, hdist.trans ?_⟩
          rw [hsucc]
          have h1 := rpow_le_of_le hε hερ hb0 hbδ
          have h2 : (ε + D * ε ^ ((1 : ℝ) / d)) ^ a ≤
              (ρ ^ (1 - (1 : ℝ) / d) + D) ^ a * ε ^ b := by
            have h3 := rpow_le_of_le hε hερ hδ0 hδ1
            rw [Real.rpow_one] at h3
            have h4 : ε + D * ε ^ ((1 : ℝ) / d) ≤
                (ρ ^ (1 - (1 : ℝ) / d) + D) * ε ^ ((1 : ℝ) / d) := by
              rw [add_mul]
              linarith
            have h5 : (ε ^ ((1 : ℝ) / d)) ^ a = ε ^ b := by
              rw [← Real.rpow_mul hε, hb, mul_comm]
            rw [← h5, ← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow (by positivity) h4 ha0.le
          calc D * ε ^ ((1 : ℝ) / d) + c' * (ε + D * ε ^ ((1 : ℝ) / d)) ^ a
              ≤ D * (ρ ^ ((1 : ℝ) / d - b) * ε ^ b) +
                c' * ((ρ ^ (1 - (1 : ℝ) / d) + D) ^ a * ε ^ b) := by gcongr
            _ = _ := by ring

/-- **Hölder regularity.** For a family of sets given by their own constraints, a bounded point
within `δ` of every set is within `c δ ^ (d ^ (-p))` of the intersection, in dimension at most
`p + 1`. -/
theorem holder {d : ℕ} (hd : 1 ≤ d) (p : ℕ) {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (hU : Module.finrank ℝ U ≤ p + 1)
    {ι κ : Type} (J : Finset ι) (f : ι → U → ℝ) (o : ι → κ) (hf : ∀ j ∈ J, IsCP d (f j)) (s : U)
    (hs : ∀ j ∈ J, f j s ≤ 0) (R ρ : ℝ) (hR : 0 ≤ R) (hρ : 0 ≤ ρ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : U, ‖u‖ ≤ R → ∀ δ : ℝ, 0 ≤ δ → δ ≤ ρ → ∀ y : κ → U,
      (∀ i, ‖u - y i‖ ≤ δ) → (∀ j ∈ J, f j (y (o j)) ≤ 0) →
        ∃ v, (∀ j ∈ J, f j v ≤ 0) ∧ ‖u - v‖ ≤ c * δ ^ ex d p := by
  classical
  set a := ex d p with ha
  have ha0 : 0 < a := ex_pos hd p
  have ha1 : a ≤ 1 := ex_le_one hd p
  -- a linear passage is enough
  have hlinear : ∀ (J : Finset ι), (∀ j ∈ J, IsCP d (f j)) → (∀ j ∈ J, f j s ≤ 0) →
      ∀ (K : Submodule ℝ U), Module.finrank ℝ K ≤ p → ∀ D L : ℝ, 0 ≤ D → 0 ≤ L →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ u : U, ‖u‖ ≤ R → ∀ δ : ℝ, 0 ≤ δ → δ ≤ ρ → (∀ j ∈ J, f j u ≤ L * δ) →
        (∃ k ∈ K, ‖u - s - k‖ ≤ D * δ) → ∃ v, (∀ j ∈ J, f j v ≤ 0) ∧ ‖u - v‖ ≤ c * δ ^ a := by
    intro J hf hs K hK D L hD hL
    obtain ⟨c', hc', hdrop⟩ := (errorBound hd p).drop K hK J f hf s hs R (L * ρ + D * ρ) hR
      (by positivity)
    refine ⟨D * ρ ^ (1 - a) + c' * (L + D) ^ a, by positivity, fun u hu δ hδ hδρ hfu hk => ?_⟩
    have hLρ : L * δ ≤ L * ρ := by gcongr
    have hDρ : D * δ ≤ D * ρ := by gcongr
    have hL0 : 0 ≤ L * ρ := by positivity
    have hD0 : 0 ≤ D * ρ := by positivity
    obtain ⟨v, hv, hdist⟩ := hdrop u hu (L * δ) (D * δ) (by positivity) (by positivity)
      (by linarith) (by linarith) hfu hk
    refine ⟨v, hv, hdist.trans ?_⟩
    have e : L * δ + D * δ = (L + D) * δ := by ring
    rw [e, Real.mul_rpow (by positivity) hδ]
    have h1 := rpow_le_of_le hδ hδρ ha0 ha1
    rw [Real.rpow_one] at h1
    calc D * δ + c' * ((L + D) ^ a * δ ^ a)
        ≤ D * (ρ ^ (1 - a) * δ ^ a) + c' * ((L + D) ^ a * δ ^ a) := by gcongr
      _ = _ := by ring
  induction J using Finset.strongInduction with
  | H J ihJ =>
    obtain ⟨L, hL, hlip⟩ := exists_lipschitz J f hf (R + ρ)
    -- the residual
    have hres : ∀ u : U, ‖u‖ ≤ R → ∀ δ : ℝ, 0 ≤ δ → δ ≤ ρ → ∀ y : κ → U, (∀ i, ‖u - y i‖ ≤ δ) →
        (∀ j ∈ J, f j (y (o j)) ≤ 0) → ∀ j ∈ J, f j u ≤ L * δ := by
      intro u hu δ hδ hδρ y hy hfy j hj
      have hyn : ‖y (o j)‖ ≤ R + ρ := by
        have e : y (o j) = u - (u - y (o j)) := by abel
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have := hy (o j)
        linarith
      have h1 := hlip j hj u (y (o j)) (by linarith) hyn
      have h2 := hfy j hj
      have h3 : L * ‖u - y (o j)‖ ≤ L * δ := by gcongr; exact hy _
      linarith
    by_cases hslater : ∃ u, ∀ j ∈ J, f j u < 0
    · obtain ⟨u₀, h₀⟩ := hslater
      obtain ⟨c, hc, h⟩ := slater_bound J f (fun j hj => (hf j hj).1) u₀ h₀ R hR
      refine ⟨c * (L * ρ ^ (1 - a)), by positivity, fun u hu δ hδ hδρ y hy hfy => ?_⟩
      obtain ⟨v, hv, hdist⟩ := h u hu (L * δ) (by positivity) (hres u hu δ hδ hδρ y hy hfy)
      refine ⟨v, hv, hdist.trans ?_⟩
      have h1 := rpow_le_of_le hδ hδρ ha0 ha1
      rw [Real.rpow_one] at h1
      calc c * (L * δ) ≤ c * (L * (ρ ^ (1 - a) * δ ^ a)) := by gcongr
        _ = _ := by ring
    · obtain ⟨c, l, hc, ⟨j₀, hj₀, hc₀⟩, hB, hzero, hl, hpos⟩ :=
        exists_multipliers J f hf s hs hslater
      set Λ := ∑ j ∈ J, c j with hΛ
      have hΛ0 : 0 ≤ Λ := sum_nonneg fun j _ => hc j
      have hle : ∀ h, ∀ j ∈ J, c j * l j h ≤ c j * f j (s + h) := by
        intro h j hj
        have h1 := mul_le_mul_of_nonneg_left (hB j hj h) (hc j)
        have h2 := hzero j hj
        linarith
      have hpart : ∀ (J' : Finset ι), J' ⊆ J → ∀ h ε, 0 ≤ ε → (∀ j ∈ J, f j (s + h) ≤ ε) →
          ∑ j ∈ J', c j * l j h ≤ Λ * ε := by
        intro J' hJ' h ε hε hfu
        calc ∑ j ∈ J', c j * l j h ≤ ∑ j ∈ J', c j * ε :=
              sum_le_sum fun j hj => (hle h j (hJ' hj)).trans
                (mul_le_mul_of_nonneg_left (hfu j (hJ' hj)) (hc j))
          _ ≤ ∑ j ∈ J, c j * ε :=
              sum_le_sum_of_subset_of_nonneg hJ' fun j _ _ => mul_nonneg (hc j) hε
          _ = Λ * ε := by rw [hΛ, sum_mul]
      by_cases hi : ∃ i, ∑ j ∈ J.filter (fun j => o j = i), c j • l j ≠ 0
      · -- a nonzero linear part of one of the sets
        obtain ⟨i, hi⟩ := hi
        set q : U →L[ℝ] ℝ := ∑ j ∈ J.filter (fun j => o j = i), c j • l j with hq
        have hqapp : ∀ h, q h = ∑ j ∈ J.filter (fun j => o j = i), c j * l j h := fun h => by
          simp only [hq, _root_.sum_apply, smul_apply, smul_eq_mul]
        obtain ⟨C, hC, hker⟩ := exists_ker_functional q hi
        set K : Submodule ℝ U := LinearMap.ker (q : U →ₗ[ℝ] ℝ) with hK
        have hKfin : Module.finrank ℝ K ≤ p := finrank_ker_le hU _ fun h => hi (by
          ext x
          exact congrArg (fun L : U →ₗ[ℝ] ℝ => L x) h)
        obtain ⟨c', hc', h⟩ := hlinear J hf hs K hKfin (C * (Λ * L)) L (by positivity) hL
        refine ⟨c', hc', fun u hu δ hδ hδρ y hy hfy => ?_⟩
        have hru := hres u hu δ hδ hδρ y hy hfy
        have e : s + (u - s) = u := by abel
        have hru' : ∀ j ∈ J, f j (s + (u - s)) ≤ L * δ := by rw [e]; exact hru
        refine h u hu δ hδ hδρ hru ?_
        obtain ⟨k, hk, hkd⟩ := hker (u - s)
        refine ⟨k, by rw [hK, LinearMap.mem_ker]; exact hk, hkd.trans ?_⟩
        have h1 := hpart _ (filter_subset (fun j => o j = i) J) (u - s) (L * δ) (by positivity) hru'
        have h2 := hpart _ (filter_subset (fun j => ¬ o j = i) J) (u - s) (L * δ) (by positivity)
          hru'
        have h3 := sum_filter_add_sum_filter_not J (fun j => o j = i) fun j => c j * l j (u - s)
        rw [sum_apply_zero hl] at h3
        have h4 : |q (u - s)| ≤ Λ * (L * δ) := by
          rw [hqapp, abs_le]
          constructor <;> linarith
        calc C * |q (u - s)| ≤ C * (Λ * (L * δ)) := by gcongr
          _ = C * (Λ * L) * δ := by ring
      · push Not at hi
        -- the weighted sum of one set is nonnegative
        have hposi : ∀ i u, 0 ≤ ∑ j ∈ J.filter (fun j => o j = i), c j * f j u := by
          intro i u
          rw [← sum_apply_zero (hi i) (u - s)]
          refine sum_le_sum fun j hj => ?_
          have h1 := hle (u - s) j (mem_filter.1 hj).1
          have e : s + (u - s) = u := by abel
          rwa [e] at h1
        by_cases hi2 : ∃ i u, ∑ j ∈ J.filter (fun j => o j = i), c j * f j u ≠ 0
        · -- a nonzero weighted sum of one of the sets: exact membership
          obtain ⟨i, hi2⟩ := hi2
          have hsub : ∀ j ∈ J.filter (fun j => o j = i), j ∈ J := fun j hj => (mem_filter.1 hj).1
          have hFs : ∑ j ∈ J.filter (fun j => o j = i), c j * f j s = 0 :=
            sum_eq_zero fun j hj => hzero j (hsub j hj)
          obtain ⟨K, hKtop, hKmem, -⟩ := exists_zero_subspace hd
            (IsCP.sum _ f c hc fun j hj => hf j (hsub j hj)) (hposi i) hFs hi2 0 le_rfl
          have hKfin : Module.finrank ℝ K ≤ p := by
            have := Submodule.finrank_lt hKtop
            omega
          obtain ⟨c', hc', h⟩ := hlinear J hf hs K hKfin 1 L zero_le_one hL
          refine ⟨c', hc', fun u hu δ hδ hδρ y hy hfy => ?_⟩
          refine h u hu δ hδ hδρ (hres u hu δ hδ hδρ y hy hfy) ⟨y i - s, hKmem _ ?_, ?_⟩
          · refine le_antisymm (sum_nonpos fun j hj => ?_) (hposi i _)
            have hj' := mem_filter.1 hj
            have e : s + (y i - s) = y (o j) := by rw [hj'.2]; abel
            rw [e]
            exact mul_nonpos_of_nonneg_of_nonpos (hc j) (hfy j hj'.1)
          · have e : u - s - (y i - s) = u - y i := by abel
            rw [e, one_mul]
            exact hy i
        · -- all weighted sums vanish
          push Not at hi2
          set J' := J.filter (fun j => o j = o j₀) with hJ'
          have hsub : ∀ j ∈ J', j ∈ J := fun j hj => (mem_filter.1 hj).1
          obtain ⟨hfirst, hbound⟩ := affine_bound J' f s c l hc (fun j hj => hB j (hsub j hj))
            (fun j hj => hzero j (hsub j hj)) (hi (o j₀)) (hi2 (o j₀)) j₀
            (mem_filter.2 ⟨hj₀, rfl⟩) hc₀
          by_cases hl0 : l j₀ = 0
          · have hss : J.erase j₀ ⊂ J := erase_ssubset hj₀
            obtain ⟨C, hC, h⟩ := ihJ (J.erase j₀) hss (fun j hj => hf j (mem_of_mem_erase hj))
              (fun j hj => hs j (mem_of_mem_erase hj))
            refine ⟨C, hC, fun u hu δ hδ hδρ y hy hfy => ?_⟩
            obtain ⟨v, hv, hdist⟩ := h u hu δ hδ hδρ y hy fun j hj => hfy j (mem_of_mem_erase hj)
            refine ⟨v, fun j hj => ?_, hdist⟩
            rcases eq_or_ne j j₀ with rfl | hne
            · have e : v = s + (v - s) := by abel
              rw [e, hfirst, hl0, zero_apply]
            · exact hv j (mem_erase.2 ⟨hne, hj⟩)
          · obtain ⟨C, hC, hker⟩ := exists_ker_functional (l j₀) hl0
            set K : Submodule ℝ U := LinearMap.ker (l j₀ : U →ₗ[ℝ] ℝ) with hK
            have hKfin : Module.finrank ℝ K ≤ p := finrank_ker_le hU _ fun h => hl0 (by
              ext x
              exact congrArg (fun L : U →ₗ[ℝ] ℝ => L x) h)
            set Λ' := ∑ j ∈ J', c j with hΛ'
            have hΛ'0 : 0 ≤ Λ' := sum_nonneg fun j _ => hc j
            obtain ⟨c', hc', h⟩ := hlinear J hf hs K hKfin (C * ((1 + Λ' / c j₀) * L)) L
              (by positivity) hL
            refine ⟨c', hc', fun u hu δ hδ hδρ y hy hfy => ?_⟩
            have hru := hres u hu δ hδ hδρ y hy hfy
            refine h u hu δ hδ hδρ hru ?_
            obtain ⟨k, hk, hkd⟩ := hker (u - s)
            refine ⟨k, by rw [hK, LinearMap.mem_ker]; exact hk, hkd.trans ?_⟩
            have e : s + (u - s) = u := by abel
            have h1 := hbound (L * δ) (by positivity) (u - s)
              (by rw [e]; exact fun j hj => hru j (hsub j hj))
            calc C * |l j₀ (u - s)| ≤ C * ((1 + Λ' / c j₀) * (L * δ)) := by gcongr
              _ = C * ((1 + Λ' / c j₀) * L) * δ := by ring

end APQuadratic
