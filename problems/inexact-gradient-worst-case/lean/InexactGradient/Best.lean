import InexactGradient.Middle

set_option autoImplicit false

/-!
# The data of every stepsize
-/

namespace InexactGradient

open scoped RealInnerProductSpace Gradient

variable {δ y : ℝ}

/-- `F + 1 - u` is positive in the middle regime. -/
theorem F_add_pos {u : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hy : y ^ 2 + δ * y = 1 - δ ^ 2) (h1 : 1 < y + δ) (hu : 0 < u) (huR : u * (y + δ) ≤ 1) :
    0 < F (1 - δ ^ 2) u + (1 - u) := by
  have hyδ : 0 < y + δ := by linarith
  have hw0 : 0 < 1 / (y + δ) := by positivity
  have hwe : 1 / (y + δ) * (y + δ) = 1 := by field_simp
  obtain ⟨hu1, -, hcu, hcu2⟩ := range_bounds hy0 hy1 hy h1 hu huR
  obtain ⟨hw1, -, hcw, hcw2⟩ := range_bounds hy0 hy1 hy h1 hw0 hwe.le
  have hc0 : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have huw : u ≤ 1 / (y + δ) := by rw [le_div_iff₀ hyδ]; exact huR
  have hF : F (1 - δ ^ 2) (1 / (y + δ)) ≤ F (1 - δ ^ 2) u := by
    rcases huw.eq_or_lt with h | h
    · rw [← h]
    · exact ((F_lt_iff hc0 hu hw0 hcu hcw).2 h).le
  rw [F_right hy hyδ] at hF
  nlinarith

/-- The certificate of the middle regime in final form. -/
theorem middle_shape {n : ℕ} {u Δ : ℝ} {g₀ g₁ d : Space n} (hδ : 0 < δ) (hδ1 : δ < 1) (hy0 : 0 < y)
    (hy1 : y < 1) (hy : y ^ 2 + δ * y = 1 - δ ^ 2) (h1 : 1 < y + δ) (hu : 0 < u)
    (huR : u * (y + δ) ≤ 1) (H : Step δ (hOf (1 - δ ^ 2) u) g₀ g₁ d Δ) :
    rho (1 - δ ^ 2) u * ‖g₁‖ ^ 2 ≤ Δ ∧ (Δ = rho (1 - δ ^ 2) u * ‖g₁‖ ^ 2 →
      Shape δ ((1 - u) / (1 - (1 - δ ^ 2) * u ^ 2)) (-(u / (1 - (1 - δ ^ 2) * u ^ 2)))
        (-((1 - δ ^ 2) * F (1 - δ ^ 2) u / (F (1 - δ ^ 2) u + (1 - u))) - δ ^ 2) g₀ g₁ d) := by
  obtain ⟨hu1, -, hcu, hcu2⟩ := range_bounds hy0 hy1 hy h1 hu huR
  have hs : 1 - (1 - δ ^ 2) * u ^ 2 ≠ 0 := by linarith
  have hFp := F_add_pos hδ hδ1 hy0 hy1 hy h1 hu huR
  obtain ⟨hb, he⟩ := middle_bound rfl hu hu1 hcu (by rw [hOf, div_mul_cancel₀ _ hs]) H
  refine ⟨hb, fun heq => ?_⟩
  obtain ⟨hg, hE, hin⟩ := he heq
  refine ⟨?_, hE, ?_⟩
  · have : g₁ = (1 - (1 - δ ^ 2) * u ^ 2)⁻¹ • ((1 - u) • g₀ - u • (d - g₀)) := by
      rw [← hg, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [this, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2 <;> ring
  · change (_ : ℝ) * (F (1 - δ ^ 2) u + (1 - u)) = -((1 - δ ^ 2) * F (1 - δ ^ 2) u * _) at hin
    field_simp
    linear_combination hin

/-- The data of one stepsize `h`: the inverse constant `ρ`, attained by the extremal function, and
the geometry of the equality case, compared with the best values `hs` and `ρs`. -/
def RegimeAt (δ hs ρs h : ℝ) : Prop :=
  ∃ ρ α β ξ : ℝ, 0 < ρ ∧ (h ≠ hs → ρ < ρs) ∧ (h = hs → ρ = ρs) ∧ Attains δ h ρ ∧
    (∀ (n : ℕ) (g₀ g₁ d : Space n) (Δ : ℝ), Step δ h g₀ g₁ d Δ → ρ * ‖g₁‖ ^ 2 ≤ Δ ∧
      (Δ = ρ * ‖g₁‖ ^ 2 → Shape δ α β ξ g₀ g₁ d)) ∧
    ((ξ + δ ^ 2 < 0 ∧ h < hs) ∨ (ξ + δ ^ 2 = 0 ∧ h = hs) ∨ (0 < ξ + δ ^ 2 ∧ hs < h))

/-- The right end and the best parameter. -/
structure Param (δ y v : ℝ) : Prop where
  hδ : 0 < δ
  hδ1 : δ < 1
  hy0 : 0 < y
  hy1 : y < 1
  hy : y ^ 2 + δ * y = 1 - δ ^ 2
  h1 : 1 < y + δ
  h2 : (2 - δ) * y < 2 - 2 * δ
  hvL : 1 / (1 + δ) < v
  hvR : v < 1 / (y + δ)
  hFv : F (1 - δ ^ 2) v = 0

theorem exists_param (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ y v, Param δ y v := by
  obtain ⟨y, hy0, hy1, hy, h1, h2⟩ := exists_y hδ hδ1
  have hyδ : 0 < y + δ := by linarith
  have hR0 : 0 < 1 / (y + δ) := by positivity
  have hRe : 1 / (y + δ) * (y + δ) = 1 := by field_simp
  have hLR : 1 / (1 + δ) < 1 / (y + δ) := one_div_lt_one_div_of_lt hyδ (by linarith)
  have bR := range_bounds hy0 hy1 hy h1 hR0 hRe.le
  have hFR : F (1 - δ ^ 2) (1 / (y + δ)) < 0 := by
    rw [F_right hy hyδ]
    nlinarith [bR.1]
  have hFL : 0 < F (1 - δ ^ 2) (1 / (1 + δ)) := by rw [F_left hδ]; positivity
  obtain ⟨v, ⟨hvL, hvR⟩, hFv⟩ : ∃ v ∈ Set.Icc (1 / (1 + δ)) (1 / (y + δ)),
      F (1 - δ ^ 2) v = 0 := by
    have hcont : ContinuousOn (F (1 - δ ^ 2)) (Set.Icc (1 / (1 + δ)) (1 / (y + δ))) := by
      unfold F; fun_prop
    exact intermediate_value_Icc' hLR.le hcont ⟨hFR.le, hFL.le⟩
  refine ⟨y, v, hδ, hδ1, hy0, hy1, hy, h1, h2, lt_of_le_of_ne hvL fun h => ?_,
    lt_of_le_of_ne hvR fun h => ?_, hFv⟩
  · rw [h, hFv] at hFL; exact hFL.false
  · rw [← h, hFv] at hFR; exact hFR.false

namespace Param

variable {v : ℝ}

theorem pos (P : Param δ y v) : 0 < y + δ := by linarith [P.h1]

theorem posδ (P : Param δ y v) : 0 < 1 + δ := by linarith [P.hδ]

theorem posc (P : Param δ y v) : 0 < 1 - δ ^ 2 := by nlinarith [P.hδ, P.hδ1]

theorem left_pos (P : Param δ y v) : 0 < 1 / (1 + δ) := one_div_pos.2 P.posδ

theorem right_pos (P : Param δ y v) : 0 < 1 / (y + δ) := one_div_pos.2 P.pos

theorem v_pos (P : Param δ y v) : 0 < v := P.left_pos.trans P.hvL

theorem mul_le (P : Param δ y v) {u : ℝ} (hu : u ≤ 1 / (y + δ)) : u * (y + δ) ≤ 1 := by
  rwa [le_div_iff₀ P.pos] at hu

theorem bounds (P : Param δ y v) {u : ℝ} (hu : 0 < u) (huR : u ≤ 1 / (y + δ)) :
    u < 1 ∧ (1 - δ ^ 2) * u ≤ y ∧ (1 - δ ^ 2) * u < 1 ∧ (1 - δ ^ 2) * u ^ 2 < 1 :=
  range_bounds P.hy0 P.hy1 P.hy P.h1 hu (P.mul_le huR)

theorem mono (P : Param δ y v) {a b : ℝ} (ha : 0 < a) (haR : a ≤ 1 / (y + δ)) (hb : 0 < b)
    (hbR : b ≤ 1 / (y + δ)) : hOf (1 - δ ^ 2) a < hOf (1 - δ ^ 2) b ↔ a < b :=
  hOf_lt_iff P.hδ P.hy0 P.hy1 P.hy P.h1 P.h2 ha (P.mul_le haR) hb (P.mul_le hbR)

theorem rho_lt (P : Param δ y v) {u : ℝ} (hu : 0 < u) (huR : u ≤ 1 / (y + δ)) (huv : u ≠ v) :
    rho (1 - δ ^ 2) u < rho (1 - δ ^ 2) v := by
  obtain ⟨-, -, hcu, -⟩ := P.bounds hu huR
  obtain ⟨-, -, hcv, -⟩ := P.bounds P.v_pos P.hvR.le
  have hv0 := P.v_pos
  have hc0 := P.posc
  rw [← sub_pos, rho_sub hcu hcv P.hFv]
  have : 0 < (v - u) ^ 2 := by
    have : v - u ≠ 0 := sub_ne_zero.2 huv.symm
    positivity
  have hd : 0 < 1 - (1 - δ ^ 2) * u := by linarith
  positivity

theorem rho_pos (P : Param δ y v) {u : ℝ} (hu : 0 < u) (huR : u ≤ 1 / (y + δ)) :
    0 < rho (1 - δ ^ 2) u := by
  obtain ⟨hu1, -, hcu, hcu2⟩ := P.bounds hu huR
  have hc0 := P.posc
  have hd : 0 < 1 - (1 - δ ^ 2) * u := by linarith
  have hm : 0 < 2 - u - (1 - δ ^ 2) * u ^ 2 := by linarith
  unfold rho
  positivity

theorem left_lt (P : Param δ y v) : 1 / (1 + δ) < 1 / (y + δ) := P.hvL.trans P.hvR

theorem best_gt (P : Param δ y v) : 3 / (2 * (1 + δ)) < hOf (1 - δ ^ 2) v := by
  rw [← hOf_left P.hδ]
  exact (P.mono P.left_pos P.left_lt.le P.v_pos P.hvR.le).2 P.hvL

theorem best_lt (P : Param δ y v) : hOf (1 - δ ^ 2) v < hOf (1 - δ ^ 2) (1 / (y + δ)) :=
  (P.mono P.v_pos P.hvR.le P.right_pos le_rfl).2 P.hvR

theorem right_lt (P : Param δ y v) : hOf (1 - δ ^ 2) (1 / (y + δ)) < 2 / (1 + δ) := by
  rw [lt_div_iff₀ P.posδ, hOf_right P.hδ P.hy P.pos]
  have : (1 - y) / δ < 1 := by rw [div_lt_one P.hδ]; linarith [P.h1]
  linarith

theorem best_pos (P : Param δ y v) : 0 < hOf (1 - δ ^ 2) v :=
  (div_pos three_pos (mul_pos two_pos P.posδ)).trans P.best_gt

theorem cubic (P : Param δ y v) : IsCubicStep δ (hOf (1 - δ ^ 2) v) := by
  obtain ⟨hv1, -, hcv, -⟩ := P.bounds P.v_pos P.hvR.le
  have hFv := P.hFv
  have hc0 := P.posc
  refine ⟨v, ⟨P.v_pos, hv1, ?_⟩, fun w hw0 hw1 hw => ?_, rfl⟩
  · simp only [F] at hFv; linarith
  · have hcw : (1 - δ ^ 2) * w < 1 := by nlinarith [P.hδ]
    have hFw : F (1 - δ ^ 2) w = 0 := by simp only [F]; linarith
    have hp := F_factor_pos hc0.le hw0 P.v_pos hcw hcv
    have hd := F_sub (1 - δ ^ 2) w v
    rw [hFw, hFv, sub_zero] at hd
    have := (mul_eq_zero.1 hd.symm).resolve_right hp.ne'
    linarith

/-- Left regime. -/
theorem regime_left (P : Param δ y v) {h : ℝ} (hh0 : 0 < h) (hl : h < 3 / (2 * (1 + δ))) :
    RegimeAt δ (hOf (1 - δ ^ 2) v) (rho (1 - δ ^ 2) v) h := by
  have hδ := P.hδ
  have hδ1 := P.hδ1
  have hl' : h * (1 + δ) < 3 / 2 := by
    rw [lt_div_iff₀ (mul_pos two_pos P.posδ)] at hl; linarith
  have hne : h < hOf (1 - δ ^ 2) v := hl.trans P.best_gt
  refine ⟨h * (1 - δ), 1, 0, -δ, mul_pos hh0 (by linarith), fun _ => ?_, fun hh => by linarith,
    attains_left hδ1 hh0, fun n g₀ g₁ d Δ H => ?_, Or.inl ⟨by nlinarith, hne⟩⟩
  · have := P.rho_lt P.left_pos P.left_lt.le P.hvL.ne
    rw [rho_left hδ] at this
    exact (mul_lt_mul_of_pos_right hl (by linarith)).trans this
  · obtain ⟨hb, he⟩ := left_bound hδ hh0 hl'.le H
    exact ⟨hb, he hl'⟩

/-- Middle regime. -/
theorem regime_middle (P : Param δ y v) {h : ℝ} (hl : 3 / (2 * (1 + δ)) ≤ h)
    (hr : h ≤ hOf (1 - δ ^ 2) (1 / (y + δ))) :
    RegimeAt δ (hOf (1 - δ ^ 2) v) (rho (1 - δ ^ 2) v) h := by
  have hc0 := P.posc
  have hv0 := P.v_pos
  have hvR := P.hvR.le
  obtain ⟨hv1, -, hcv, hcv2⟩ := P.bounds hv0 hvR
  have hcont : ContinuousOn (hOf (1 - δ ^ 2)) (Set.Icc (1 / (1 + δ)) (1 / (y + δ))) := by
    unfold hOf
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
    obtain ⟨-, -, -, hcu2⟩ := P.bounds (P.left_pos.trans_le hu.1) hu.2
    linarith
  obtain ⟨u, ⟨huL, huR⟩, rfl⟩ : ∃ u ∈ Set.Icc (1 / (1 + δ)) (1 / (y + δ)),
      hOf (1 - δ ^ 2) u = h :=
    intermediate_value_Icc P.left_lt.le hcont ⟨by rw [hOf_left P.hδ]; exact hl, hr⟩
  have hu0 : 0 < u := P.left_pos.trans_le huL
  obtain ⟨hu1, -, hcu, hcu2⟩ := P.bounds hu0 huR
  have hFp := F_add_pos P.hδ P.hδ1 P.hy0 P.hy1 P.hy P.h1 hu0 (P.mul_le huR)
  have hlt : u < v ↔ hOf (1 - δ ^ 2) u < hOf (1 - δ ^ 2) v := (P.mono hu0 huR hv0 hvR).symm
  have hgt : v < u ↔ hOf (1 - δ ^ 2) v < hOf (1 - δ ^ 2) u := (P.mono hv0 hvR hu0 huR).symm
  refine ⟨rho (1 - δ ^ 2) u, (1 - u) / (1 - (1 - δ ^ 2) * u ^ 2),
    -(u / (1 - (1 - δ ^ 2) * u ^ 2)),
    -((1 - δ ^ 2) * F (1 - δ ^ 2) u / (F (1 - δ ^ 2) u + (1 - u))) - δ ^ 2,
    P.rho_pos hu0 huR, fun hne => P.rho_lt hu0 huR fun he => hne (by rw [he]), fun he => ?_, ?_,
    fun n g₀ g₁ d Δ H => middle_shape P.hδ P.hδ1 P.hy0 P.hy1 P.hy P.h1 hu0 (P.mul_le huR) H, ?_⟩
  · have : u = v := by
      rcases lt_trichotomy u v with h' | h' | h'
      · exact absurd (hlt.1 h') (by rw [he]; exact lt_irrefl _)
      · exact h'
      · exact absurd (hgt.1 h') (by rw [he]; exact lt_irrefl _)
    rw [this]
  · rcases huR.eq_or_lt with he | hlt'
    · rw [he, rho_right P.hδ P.hy1 P.hy P.pos]
      refine attains_right (δ := δ) (P.best_pos.trans P.best_lt)
        (div_pos (by linarith [P.hy1]) P.hδ) ?_
      rw [hOf_right P.hδ P.hy P.pos]; ring
    · refine attains_middle P.hδ P.hδ1 P.hy0 P.hy1 P.hy P.h1 hu0 ?_ ?_
      · rwa [div_le_iff₀ P.posδ] at huL
      · rwa [lt_div_iff₀ P.pos] at hlt'
  · rw [sub_add_cancel]
    rcases lt_trichotomy u v with h' | h' | h'
    · refine Or.inl ⟨?_, hlt.1 h'⟩
      have hF := (F_lt_iff hc0.le hu0 hv0 hcu hcv).2 h'
      rw [P.hFv] at hF
      exact neg_lt_zero.2 (div_pos (mul_pos hc0 hF) hFp)
    · refine Or.inr (Or.inl ⟨?_, by rw [h']⟩)
      rw [h', P.hFv, mul_zero, zero_div, neg_zero]
    · refine Or.inr (Or.inr ⟨?_, hgt.1 h'⟩)
      have hF := (F_lt_iff hc0.le hv0 hu0 hcv hcu).2 h'
      rw [P.hFv] at hF
      rw [← neg_div]
      exact div_pos (neg_pos.2 (mul_neg_of_pos_of_neg hc0 hF)) hFp

/-- Right regime. -/
theorem regime_right (P : Param δ y v) {h : ℝ} (hr : hOf (1 - δ ^ 2) (1 / (y + δ)) < h)
    (hh2 : h < 2 / (1 + δ)) : RegimeAt δ (hOf (1 - δ ^ 2) v) (rho (1 - δ ^ 2) v) h := by
  have hδ := P.hδ
  have hδ' := P.posδ
  have hy := P.hy
  have hy1 := P.hy1
  have hh0 : 0 < h := (P.best_pos.trans P.best_lt).trans hr
  have hRval := hOf_right P.hδ P.hy P.pos
  have hτ1 : (1 - y) / δ < 1 := by rw [div_lt_one hδ]; linarith [P.h1]
  have hτ0 : 0 < (1 - y) / δ := div_pos (by linarith) hδ
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = h * (1 + δ) - 1 := ⟨_, rfl⟩
  have hτ2 : τ < 1 := by
    rw [lt_div_iff₀ hδ'] at hh2; linarith
  have hττ : (1 - y) / δ < τ := by
    have := mul_lt_mul_of_pos_right hr hδ'
    rw [hRval] at this
    linarith
  have hτp : 0 < τ := hτ0.trans hττ
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (1 - y) / δ := ⟨_, rfl⟩
  have e0 : δ * σ = 1 - y := by rw [hσ]; field_simp
  have hq : 1 + h * δ * τ < 2 * τ := by
    rw [← hσ] at hτ1 hττ hτ0
    have e1 : δ * (-(δ * σ ^ 2) + (2 + δ) * σ - (1 + δ)) = 0 := by
      have : δ * (-(δ * σ ^ 2) + (2 + δ) * σ - (1 + δ)) =
        -(δ * σ) ^ 2 + (2 + δ) * (δ * σ) - δ * (1 + δ) := by ring
      rw [this, e0]
      linear_combination -hy
    have e2 := (mul_eq_zero.1 e1).resolve_left hδ.ne'
    have e3 : (1 + δ) * (2 * τ - 1 - h * δ * τ) = (τ - σ) * (2 + δ - δ * (τ + σ)) := by
      have : h * (1 + δ) = 1 + τ := by rw [hτ]; ring
      linear_combination (-(δ * τ)) * this + e2
    have e4 : 0 < (τ - σ) * (2 + δ - δ * (τ + σ)) := mul_pos (by linarith) (by nlinarith)
    rw [← e3] at e4
    have := (mul_pos_iff_of_pos_left hδ').1 e4
    linarith
  have hsh : hOf (1 - δ ^ 2) v < h := P.best_lt.trans hr
  refine ⟨(1 - τ ^ 2) / (2 * τ ^ 2), -τ, 0, δ, div_pos (by nlinarith) (by positivity),
    fun _ => ?_, fun hh => absurd hh hsh.ne', attains_right hh0 hτp hτ, fun n g₀ g₁ d Δ H => ?_,
    Or.inr (Or.inr ⟨by positivity, hsh⟩)⟩
  · have hlt := P.rho_lt P.right_pos le_rfl P.hvR.ne'
    rw [rho_right hδ hy1 hy P.pos] at hlt
    refine lt_trans ?_ hlt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : ((1 - y) / δ) ^ 2 < τ ^ 2 := pow_lt_pow_left₀ hττ hτ0.le two_ne_zero
    nlinarith
  · obtain ⟨hb, he⟩ := right_bound hδ hh0 hτp hτ2 hτ hq.le H
    exact ⟨hb, he hq⟩

end Param

/-- The three regimes together. -/
theorem regime (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ hs ρs : ℝ, 0 < hs ∧ hs < 2 / (1 + δ) ∧ IsCubicStep δ hs ∧ 0 < ρs ∧
      ∀ h, 0 < h → h < 2 / (1 + δ) → RegimeAt δ hs ρs h := by
  obtain ⟨y, v, P⟩ := exists_param hδ hδ1
  refine ⟨_, _, P.best_pos, P.best_lt.trans P.right_lt, P.cubic, P.rho_pos P.v_pos P.hvR.le,
    fun h hh0 hh2 => ?_⟩
  rcases lt_or_ge h (3 / (2 * (1 + δ))) with hl | hl
  · exact P.regime_left hh0 hl
  rcases le_or_gt h (hOf (1 - δ ^ 2) (1 / (y + δ))) with hr | hr
  · exact P.regime_middle hl hr
  · exact P.regime_right hr hh2

end InexactGradient
