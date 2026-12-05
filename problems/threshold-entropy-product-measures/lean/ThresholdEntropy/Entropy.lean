import ThresholdEntropy.Reference

/-!
# The entropy bound

For functions whose derivatives have constant signs the entropy of the coefficients is bounded by
the weights `J_i` on the sets of size at least two that contain `i`, if logarithmic rank sums are.
-/

set_option autoImplicit false

namespace ThresholdEntropy

open Finset

variable {n : ℕ} {q : Fin n → ℝ}

/-- The weight on the sets of size at least two that contain `i`. -/
noncomputable def defect (q : Fin n → ℝ) (f : Cube n → ℝ) (i : Fin n) : ℝ :=
  sigma q i ^ 2 * ((expect q fun y => deriv f i y ^ 2) - expect q (deriv f i) ^ 2)

/-- The derivative in direction `c` takes the values `0` and `s`. -/
def Pivotal (f : Cube n → ℝ) (c : Fin n) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y, deriv f c y = 0 ∨ deriv f c y = s

/-- The less probable one of the events `deriv ≠ 0`, `deriv = 0`, as an indicator. -/
noncomputable def minor (q : Fin n → ℝ) (f : Cube n → ℝ) (c : Fin n) (y : Cube n) : ℝ :=
  if (expect q fun y => deriv f c y ^ 2) ≤ 1 / 2 then deriv f c y ^ 2 else 1 - deriv f c y ^ 2

theorem Pivotal.sq {f : Cube n → ℝ} {c : Fin n} (h : Pivotal f c) (y : Cube n) :
    deriv f c y ^ 2 = 0 ∨ deriv f c y ^ 2 = 1 := by
  obtain ⟨s, hs, hd⟩ := h
  rcases hd y with h | h
  · left; rw [h]; ring
  · right
    rw [h]
    rcases hs with rfl | rfl <;> norm_num

theorem Pivotal.abs_le {f : Cube n → ℝ} {c : Fin n} (h : Pivotal f c) (y : Cube n) :
    |deriv f c y| ≤ 1 := by
  rcases h.sq y with h1 | h1
  · rw [pow_eq_zero_iff two_ne_zero |>.1 h1, abs_zero]; exact zero_le_one
  · rw [← sq_abs] at h1
    have h2 := abs_nonneg (deriv f c y)
    nlinarith

theorem minor_nonneg {f : Cube n → ℝ} {c : Fin n} (h : Pivotal f c) (y : Cube n) :
    0 ≤ minor q f c y := by
  rw [minor]
  rcases h.sq y with h1 | h1
  · rw [h1]
    split_ifs <;> norm_num
  · rw [h1]
    split_ifs <;> norm_num

/-- The square of the mean of the derivative. -/
theorem Pivotal.expect_sq {f : Cube n → ℝ} {c : Fin n} (h : Pivotal f c) :
    expect q (deriv f c) ^ 2 = (expect q fun y => deriv f c y ^ 2) ^ 2 := by
  obtain ⟨s, hs, hd⟩ := h
  have h1 : (fun y => deriv f c y ^ 2) = fun y => s * deriv f c y := by
    funext y
    rcases hd y with h | h
    · rw [h]; ring
    · rw [h]; ring
  rw [h1, expect_smul, mul_pow]
  rcases hs with rfl | rfl <;> norm_num

theorem expect_minor_le (hq : ∀ i, 0 < q i ∧ q i < 1) {f : Cube n → ℝ} {c : Fin n}
    (h : Pivotal f c) : sigma q c ^ 2 * expect q (minor q f c) ≤ 2 * defect q f c := by
  rw [defect, h.expect_sq]
  set ρ := expect q fun y => deriv f c y ^ 2 with hρ
  have h0 : 0 ≤ ρ := expect_nonneg hq fun y => sq_nonneg _
  have h1 : ρ ≤ 1 := by
    have h2 := expect_mono hq (f := fun y => deriv f c y ^ 2) (g := fun _ => 1) fun y => by
      rcases h.sq y with h1 | h1
      · rw [h1]; exact zero_le_one
      · rw [h1]
    rwa [expect_const] at h2
  have hmin : expect q (minor q f c) ≤ 2 * (ρ - ρ ^ 2) := by
    by_cases hc : ρ ≤ 1 / 2
    · have e : minor q f c = fun y => deriv f c y ^ 2 := by
        funext y
        rw [minor, if_pos hc]
      rw [e, ← hρ]
      nlinarith
    · have e : minor q f c = fun y => 1 - deriv f c y ^ 2 := by
        funext y
        rw [minor, if_neg hc]
      rw [e, expect_sub, expect_const, ← hρ]
      push Not at hc
      nlinarith
  have hσ := sq_nonneg (sigma q c)
  nlinarith

/-- From a point at which the derivative is not constant on the `B`-cube the less probable event is
reached by changing the coordinates in `B`. -/
theorem exists_minor {f : Cube n → ℝ} {c : Fin n} (h : Pivotal f c) (B : Finset (Fin n))
    (z : Cube n) : nonconst (deriv f c) B z = 0 ∨
      nonconst (deriv f c) B z = 1 ∧ ∃ x₀, minor q f c (B.piecewise x₀ z) = 1 := by
  by_cases hx : ∃ x, deriv f c (B.piecewise x z) ≠ deriv f c z
  · right
    refine ⟨by rw [nonconst, if_pos hx], ?_⟩
    obtain ⟨x, hx⟩ := hx
    have hne : deriv f c (B.piecewise x z) ^ 2 ≠ deriv f c z ^ 2 := by
      obtain ⟨s, hs, hd⟩ := h
      have hs0 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      rcases hd (B.piecewise x z) with h1 | h1 <;> rcases hd z with h2 | h2
      · exact absurd (h1.trans h2.symm) hx
      · rw [h1, h2, hs0]; norm_num
      · rw [h1, h2, hs0]; norm_num
      · exact absurd (h1.trans h2.symm) hx
    have hz : B.piecewise z z = z := Finset.piecewise_same _ _
    rcases h.sq (B.piecewise x z) with h1 | h1 <;> rcases h.sq z with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · by_cases hc : (expect q fun y => deriv f c y ^ 2) ≤ 1 / 2
      · exact ⟨z, by rw [hz, minor, if_pos hc, h2]⟩
      · exact ⟨x, by rw [minor, if_neg hc, h1, sub_zero]⟩
    · by_cases hc : (expect q fun y => deriv f c y ^ 2) ≤ 1 / 2
      · exact ⟨x, by rw [minor, if_pos hc, h1]⟩
      · exact ⟨z, by rw [hz, minor, if_neg hc, h2, sub_zero]⟩
    · exact absurd (h1.trans h2.symm) hne
  · left
    rw [nonconst, if_neg hx]

/-- The bound for one set. -/
theorem set_bound (hq : ∀ i, 0 < q i ∧ q i < 1) {f : Cube n → ℝ} {c : Fin n} (h : Pivotal f c)
    {θ : Fin n → ℝ} (hθ0 : ∀ i, 0 < θ i) (hθ1 : ∀ i, θ i ≤ 1) {S : Finset (Fin n)} (hc : c ∈ S)
    (hS : 2 ≤ #S) (hsum : ∑ i, sigma q i ^ 2 * θ i ≤ #(S.erase c)) :
    fourier q f S ^ 2 * Real.log ((∏ i ∈ S, sigma q i ^ 2) / fourier q f S ^ 2) ≤
      4 * (fourier q f S ^ 2 * (3 / 2 * Real.log 2 +
        #(S.erase c) * (c₀ / 2 + 2 + 2 * Real.log 2) + ∑ i ∈ S.erase c, -Real.log (θ i))) +
      4 * (sigma q c ^ 2 * ((1 / 2) ^ #(S.erase c) *
        expect q fun y => minor q f c y * rawWeight q θ (S.erase c) y)) := by
  set B := S.erase c with hB
  set m : ℝ := ((#B : ℕ) : ℝ) with hm
  have hBne : B.Nonempty := by
    rw [← card_pos, hB, card_erase_of_mem hc]
    omega
  have hQ0 : 0 ≤ sigma q c ^ 2 * ((1 / 2) ^ #B *
      expect q fun y => minor q f c y * rawWeight q θ B y) := by
    refine mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (expect_nonneg hq fun y => ?_))
    exact mul_nonneg (minor_nonneg h y) (rawWeight_nonneg hq (fun i => (hθ0 i).le) B y)
  by_cases hP : fourier q f S = 0
  · rw [hP]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
      zero_add]
    linarith
  set P := fourier q f S ^ 2 with hPdef
  have hP0 : 0 < P := by positivity
  set σS := ∏ i ∈ S, sigma q i ^ 2 with hσS
  have hσS0 : 0 < σS := prod_pos fun i _ => by have := sigma_pos hq i; positivity
  have hσB : σS = sigma q c ^ 2 * ∏ i ∈ B, sigma q i ^ 2 := by
    rw [hσS, hB, mul_prod_erase S (fun i => sigma q i ^ 2) hc]
  set L := Real.log (σS / P) with hL
  have hPL : P = σS * Real.exp (-L) := by
    rw [Real.exp_neg, hL, Real.exp_log (by positivity)]
    field_simp
  set N := nonconst (deriv f c) B with hN
  set ν := expect q N with hν
  have hν0 : 0 ≤ ν := expect_nonneg hq fun z => by
    rcases nonconst_eq (deriv f c) B z with h1 | h1 <;> rw [hN, h1]
    exact zero_le_one
  have hLν : Real.exp (-L / 2) ≤ ν := by
    have h1 := abs_fourier_le hq (deriv f c) h.abs_le hBne
    have h2 : P ≤ σS * ν ^ 2 := by
      rw [hPdef, fourier_eq hq f hc, mul_pow, hσB, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs (fourier q (deriv f c) (S.erase c)), prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : Real.exp (-L / 2) ^ 2 ≤ ν ^ 2 := by
      rw [← Real.exp_nat_mul]
      have e : ((2 : ℕ) : ℝ) * (-L / 2) = -L := by push_cast; ring
      rw [e]
      rw [hPL] at h2
      exact le_of_mul_le_mul_left h2 hσS0
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le hν0 two_ne_zero).1 h3
  -- Markov
  set r := Real.exp (-L / 4 - Real.log 2 / 2 - c₀ * m / 2) with hr
  have hM : expect q (fun z => Real.exp (total q θ z)) ≤ Real.exp (c₀ * m) :=
    (expect_exp_total_le hq (fun i => (hθ0 i).le) hθ1).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum c₀_nonneg))
  have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hrM : r ^ 2 * Real.exp (c₀ * m) ≤ ν / 2 := by
    have e : r ^ 2 * Real.exp (c₀ * m) = Real.exp (-L / 2) * Real.exp (-Real.log 2) := by
      rw [hr, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e, hhalf]
    linarith
  have hmarkov := expect_exp_ge hq N (total q θ) (nonconst_eq _ _) (Real.exp_pos _) hM hrM
  have hraw := expect_rawWeight_ge hq (fun i => (hθ0 i).le) hθ1 B (minor q f c) N
    (minor_nonneg h) (exists_minor h B)
  set Q := sigma q c ^ 2 * ((1 / 2) ^ #B *
    expect q fun y => minor q f c y * rawWeight q θ B y) with hQ
  set A := 3 / 2 * Real.log 2 + m * (c₀ / 2 + 2 + 2 * Real.log 2) + ∑ i ∈ B, -Real.log (θ i)
    with hA
  have hθprod : ∏ i ∈ B, sigma q i ^ 2 * θ i / 2 =
      (∏ i ∈ B, sigma q i ^ 2) * Real.exp (-(∑ i ∈ B, -Real.log (θ i)) - m * Real.log 2) := by
    have e1 : Real.exp (-(∑ i ∈ B, -Real.log (θ i)) - m * Real.log 2) = ∏ i ∈ B, θ i / 2 := by
      have e2 : -(∑ i ∈ B, -Real.log (θ i)) - m * Real.log 2 =
          ∑ i ∈ B, (Real.log (θ i) - Real.log 2) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_neg_distrib, neg_neg]
      rw [e2, Real.exp_sum]
      refine prod_congr rfl fun i _ => ?_
      rw [Real.exp_sub, Real.exp_log (hθ0 i), Real.exp_log two_pos]
    rw [e1, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  have hhalfm : (1 / 2 : ℝ) ^ #B = Real.exp (-(m * Real.log 2)) := by
    rw [← hhalf, ← Real.exp_nat_mul]
    congr 1
    rw [hm]
    ring
  have hQge : σS * Real.exp (-(3 / 4) * L - A) ≤ Q := by
    have h1 : r * (Real.exp (-L / 2) * Real.exp (-Real.log 2)) ≤
        expect q fun z => N z * Real.exp (-(total q θ z) / 2) := by
      refine le_trans ?_ hmarkov
      rw [hhalf]
      have : 0 < r := Real.exp_pos _
      gcongr
      linarith
    have hσBpos : 0 ≤ ∏ i ∈ B, sigma q i ^ 2 := prod_nonneg fun i _ => sq_nonneg _
    calc σS * Real.exp (-(3 / 4) * L - A)
        = sigma q c ^ 2 * (Real.exp (-(m * Real.log 2)) * ((∏ i ∈ B, sigma q i ^ 2) *
            Real.exp (-(∑ i ∈ B, -Real.log (θ i)) - m * Real.log 2) * Real.exp (-(2 * m)) *
            (r * (Real.exp (-L / 2) * Real.exp (-Real.log 2))))) := by
          have e : Real.exp (-(3 / 4) * L - A) = Real.exp (-(m * Real.log 2)) *
              Real.exp (-(∑ i ∈ B, -Real.log (θ i)) - m * Real.log 2) * Real.exp (-(2 * m)) *
              (r * (Real.exp (-L / 2) * Real.exp (-Real.log 2))) := by
            rw [hr, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            rw [hA]
            ring
          rw [e, hσB]
          ring
      _ ≤ sigma q c ^ 2 * (Real.exp (-(m * Real.log 2)) * ((∏ i ∈ B, sigma q i ^ 2) *
            Real.exp (-(∑ i ∈ B, -Real.log (θ i)) - m * Real.log 2) * Real.exp (-(2 * m)) *
            expect q fun z => N z * Real.exp (-(total q θ z) / 2))) := by gcongr
      _ ≤ Q := by
          rw [hQ, hhalfm, ← hθprod]
          gcongr
  have hfinal : P * (L / 4 - A + 1) ≤ Q := by
    calc P * (L / 4 - A + 1) ≤ P * Real.exp (L / 4 - A) := by
          gcongr
          exact Real.add_one_le_exp _
      _ = σS * Real.exp (-(3 / 4) * L - A) := by
          rw [hPL, mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ Q := hQge
  nlinarith

/-- Sums over sets of size at least two. -/
theorem sum_erase_le (c : Fin n) (G : Finset (Fin n) → ℝ) (hG : ∀ B, 0 ≤ G B) :
    ∑ S : Finset (Fin n) with c ∈ S ∧ 2 ≤ #S, G (S.erase c) ≤
      ∑ B : Finset (Fin n) with B.Nonempty, G B := by
  have hinj : Set.InjOn (fun S : Finset (Fin n) => S.erase c)
      (univ.filter fun S : Finset (Fin n) => c ∈ S ∧ 2 ≤ #S : Finset (Finset (Fin n))) := by
    intro S hS T hT hST
    have h1 := (mem_filter.1 (mem_coe.1 hS)).2.1
    have h2 := (mem_filter.1 (mem_coe.1 hT)).2.1
    have hST' : S.erase c = T.erase c := hST
    rw [← insert_erase h1, ← insert_erase h2, hST']
  rw [← sum_image (f := G) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun B _ _ => hG B
  intro B hB
  obtain ⟨S, hS, rfl⟩ := mem_image.1 hB
  obtain ⟨h1, h2⟩ := (mem_filter.1 hS).2
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [← card_pos, card_erase_of_mem h1]
  omega

/-- The double sum over sets and their elements. -/
theorem sum_sum_mem (G : Finset (Fin n) → Fin n → ℝ) :
    ∑ S : Finset (Fin n) with 2 ≤ #S, ∑ i ∈ S, G S i =
      ∑ i, ∑ S : Finset (Fin n) with i ∈ S ∧ 2 ≤ #S, G S i := by
  refine sum_comm' fun S i => ?_
  simp only [mem_filter, mem_univ, true_and]
  tauto

/-- The parameters of the reference weights. -/
noncomputable def rankParam (Λ : Fin n → ℝ) (m : ℕ) (i : Fin n) : ℝ := ((m : ℝ) / (m + Λ i)) ^ 2

/-- **The entropy bound.** -/
theorem entropy_le (hq : ∀ i, 0 < q i ∧ q i < 1) {f : Cube n → ℝ} (hf : ∀ c, Pivotal f c)
    {Λ : Fin n → ℝ} (hΛ : ∀ i, 0 ≤ Λ i)
    (hsum : ∀ m : ℕ, 1 ≤ m → ∑ i, sigma q i ^ 2 * rankParam Λ m i ≤ m) {R : ℝ}
    (hR : ∀ i, ∑ S : Finset (Fin n) with i ∈ S ∧ 2 ≤ #S,
      fourier q f S ^ 2 * Real.log (1 + 2 * Λ i / #S) ≤ R * defect q f i) :
    ∑ S : Finset (Fin n) with S.Nonempty,
      fourier q f S ^ 2 * Real.log ((∏ i ∈ S, sigma q i ^ 2) / fourier q f S ^ 2) ≤
      (4 * (c₀ / 2 + 2 + 4 * Real.log 2) + 8 * R + 10) * ∑ i, defect q f i := by
  set F : Finset (Fin n) → ℝ := fun S =>
    fourier q f S ^ 2 * Real.log ((∏ i ∈ S, sigma q i ^ 2) / fourier q f S ^ 2) with hF
  set K : ℝ := c₀ / 2 + 2 + 4 * Real.log 2 with hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdef : ∀ i, ∑ S : Finset (Fin n) with i ∈ S ∧ 2 ≤ #S, fourier q f S ^ 2 = defect q f i :=
    fun i => sum_mem_two hq f i
  have hdef0 : ∀ i, 0 ≤ defect q f i := fun i => by
    rw [← hdef]
    exact sum_nonneg fun S _ => sq_nonneg _
  -- singletons
  have hone : ∀ i, F {i} ≤ 2 * defect q f i := by
    intro i
    have h1 : fourier q f {i} ^ 2 = sigma q i ^ 2 * (expect q fun y => deriv f i y ^ 2) ^ 2 := by
      rw [fourier_eq hq f (mem_singleton_self i), erase_singleton, fourier_empty, mul_pow,
        (hf i).expect_sq]
    set ρ := expect q fun y => deriv f i y ^ 2 with hρ
    have hρ0 : 0 ≤ ρ := expect_nonneg hq fun y => sq_nonneg _
    have hσ : 0 < sigma q i ^ 2 := by have := sigma_pos hq i; positivity
    have hd : defect q f i = sigma q i ^ 2 * (ρ - ρ ^ 2) := by
      rw [defect, (hf i).expect_sq]
    simp only [hF]
    rw [h1, prod_singleton, hd]
    rcases hρ0.eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have hσne : sigma q i ≠ 0 := (sigma_pos hq i).ne'
      have e : sigma q i ^ 2 / (sigma q i ^ 2 * ρ ^ 2) = (1 / ρ) ^ 2 := by
        field_simp
      rw [e, Real.log_pow]
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ρ)
      have h3 : ρ ^ 2 * Real.log (1 / ρ) ≤ ρ ^ 2 * (1 / ρ - 1) := by gcongr
      have h4 : ρ ^ 2 * (1 / ρ - 1) = ρ - ρ ^ 2 := by field_simp
      push_cast
      nlinarith
  -- the sets of size at least two
  set W : Fin n → Finset (Fin n) → ℝ := fun c S => sigma q c ^ 2 *
    expect q fun y => minor q f c y * refWeight q (rankParam Λ) (S.erase c) y with hW
  have hθ : ∀ m i, 0 ≤ rankParam Λ m i := fun m i => sq_nonneg _
  have hW0 : ∀ c S, 0 ≤ W c S := fun c S => mul_nonneg (sq_nonneg _)
    (expect_nonneg hq fun y => mul_nonneg (minor_nonneg (hf c) y) (refWeight_nonneg hq hθ _ y))
  have htwo : ∀ S : Finset (Fin n), 2 ≤ #S → F S ≤
      4 * (fourier q f S ^ 2 * (#S * K + ∑ i ∈ S, 2 * Real.log (1 + 2 * Λ i / #S))) +
      4 * ∑ c ∈ S, W c S := by
    intro S hS
    obtain ⟨c, hc⟩ : S.Nonempty := by rw [← card_pos]; omega
    have hm : #(S.erase c) = #S - 1 := card_erase_of_mem hc
    have hm1 : 1 ≤ #(S.erase c) := by omega
    have hm0 : (0 : ℝ) < #(S.erase c) := by exact_mod_cast hm1
    have hmle : (#(S.erase c) : ℝ) ≤ #S := by exact_mod_cast card_le_card (erase_subset c S)
    have hmge : (#S : ℝ) ≤ 2 * #(S.erase c) := by
      have : #S ≤ 2 * #(S.erase c) := by omega
      exact_mod_cast this
    have hS0 : (0 : ℝ) < #S := by
      have : 0 < #S := by omega
      exact_mod_cast this
    have hθ0 : ∀ i, 0 < rankParam Λ #(S.erase c) i := fun i => by
      have := hΛ i
      rw [rankParam]
      positivity
    have hθ1 : ∀ i, rankParam Λ #(S.erase c) i ≤ 1 := fun i => by
      have := hΛ i
      rw [rankParam]
      refine pow_le_one₀ (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    have h1 := set_bound hq (hf c) hθ0 hθ1 hc hS (hsum _ hm1)
    have h2 : sigma q c ^ 2 * ((1 / 2) ^ #(S.erase c) * expect q fun y =>
        minor q f c y * rawWeight q (rankParam Λ #(S.erase c)) (S.erase c) y) = W c S := by
      simp only [hW, refWeight]
      rw [← expect_smul]
      congr 2
      funext y
      ring
    rw [h2] at h1
    have h3 : W c S ≤ ∑ c ∈ S, W c S := single_le_sum (f := fun c => W c S) (fun c _ => hW0 c S) hc
    have h4 : ∑ i ∈ S.erase c, -Real.log (rankParam Λ #(S.erase c) i) ≤
        ∑ i ∈ S, 2 * Real.log (1 + 2 * Λ i / #S) := by
      have h5 : ∀ i, 0 ≤ 2 * Real.log (1 + 2 * Λ i / #S) := fun i => by
        have := hΛ i
        have h6 : 0 ≤ 2 * Λ i / #S := by positivity
        have := Real.log_nonneg (by linarith : 1 ≤ 1 + 2 * Λ i / #S)
        linarith
      refine le_trans (sum_le_sum fun i _ => ?_)
        (sum_le_sum_of_subset_of_nonneg (erase_subset c S) fun i _ _ => h5 i)
      have hi := hΛ i
      have e : -Real.log (rankParam Λ #(S.erase c) i) =
          2 * Real.log (1 + Λ i / #(S.erase c)) := by
        have e2 : (#(S.erase c) : ℝ) / (#(S.erase c) + Λ i) = (1 + Λ i / #(S.erase c))⁻¹ := by
          field_simp
        rw [rankParam, Real.log_pow, e2, Real.log_inv]
        push_cast
        ring
      rw [e]
      have h6 : Λ i / #(S.erase c) ≤ 2 * Λ i / #S := by
        rw [div_le_div_iff₀ hm0 hS0]
        nlinarith
      have h7 : 0 ≤ Λ i / #(S.erase c) := by positivity
      have h8 := Real.log_le_log (by linarith : 0 < 1 + Λ i / #(S.erase c))
        (by linarith : 1 + Λ i / #(S.erase c) ≤ 1 + 2 * Λ i / #S)
      linarith
    have h5 : 3 / 2 * Real.log 2 + #(S.erase c) * (c₀ / 2 + 2 + 2 * Real.log 2) ≤ #S * K := by
      have h6 : (2 : ℝ) ≤ #S := by exact_mod_cast hS
      have h7 : (#(S.erase c) : ℝ) * (c₀ / 2 + 2 + 2 * Real.log 2) ≤
          #S * (c₀ / 2 + 2 + 2 * Real.log 2) := by
        have := c₀_nonneg
        gcongr
      rw [hK]
      nlinarith
    have hP : 0 ≤ fourier q f S ^ 2 := sq_nonneg _
    have h6 : fourier q f S ^ 2 * (3 / 2 * Real.log 2 +
        #(S.erase c) * (c₀ / 2 + 2 + 2 * Real.log 2) +
        ∑ i ∈ S.erase c, -Real.log (rankParam Λ #(S.erase c) i)) ≤
        fourier q f S ^ 2 * (#S * K + ∑ i ∈ S, 2 * Real.log (1 + 2 * Λ i / #S)) := by
      gcongr
    simp only [hF]
    linarith
  have hWsum : ∀ c, ∑ S : Finset (Fin n) with c ∈ S ∧ 2 ≤ #S, W c S ≤ 2 * defect q f c := by
    intro c
    refine le_trans ?_ (expect_minor_le hq (hf c))
    simp only [hW]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (sum_erase_le c (fun B => expect q fun y =>
      minor q f c y * refWeight q (rankParam Λ) B y) fun B => expect_nonneg hq fun y =>
        mul_nonneg (minor_nonneg (hf c) y) (refWeight_nonneg hq hθ _ y)).trans ?_
    rw [← expect_sum]
    refine expect_mono hq fun y => ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (minor_nonneg (hf c) y) (sum_refWeight_le hq hθ y)
  have hbig : ∑ S : Finset (Fin n) with 2 ≤ #S, F S ≤
      (4 * K + 8 * R + 8) * ∑ i, defect q f i := by
    have h1 := sum_le_sum fun S (hS : S ∈ univ.filter fun S : Finset (Fin n) => 2 ≤ #S) =>
      htwo S (mem_filter.1 hS).2
    refine h1.trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h2 : ∑ S : Finset (Fin n) with 2 ≤ #S, ∑ c ∈ S, W c S ≤ 2 * ∑ i, defect q f i := by
      rw [sum_sum_mem fun S c => W c S, mul_sum]
      exact sum_le_sum fun c _ => hWsum c
    have h3 : ∑ S : Finset (Fin n) with 2 ≤ #S,
        fourier q f S ^ 2 * (#S * K + ∑ i ∈ S, 2 * Real.log (1 + 2 * Λ i / #S)) ≤
        (K + 2 * R) * ∑ i, defect q f i := by
      have e : ∀ S : Finset (Fin n),
          fourier q f S ^ 2 * (#S * K + ∑ i ∈ S, 2 * Real.log (1 + 2 * Λ i / #S)) =
          ∑ i ∈ S, (K * fourier q f S ^ 2 +
            2 * (fourier q f S ^ 2 * Real.log (1 + 2 * Λ i / #S))) := by
        intro S
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_add, mul_sum]
        congr 1
        · ring
        · exact sum_congr rfl fun i _ => by ring
      simp only [e]
      rw [sum_sum_mem fun S i => K * fourier q f S ^ 2 +
        2 * (fourier q f S ^ 2 * Real.log (1 + 2 * Λ i / #S)), mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hdef]
      have := hR i
      linarith
    linarith
  have hsplit : ∑ S : Finset (Fin n) with S.Nonempty, F S =
      ∑ i, F {i} + ∑ S : Finset (Fin n) with 2 ≤ #S, F S := by
    have e : (univ.filter fun S : Finset (Fin n) => S.Nonempty) =
        (univ.image fun i : Fin n => ({i} : Finset (Fin n))) ∪
          univ.filter fun S : Finset (Fin n) => 2 ≤ #S := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
      constructor
      · intro h
        by_cases h2 : 2 ≤ #S
        · exact Or.inr h2
        · left
          have hpos := card_pos.2 h
          obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : #S = 1)
          exact ⟨a, ha.symm⟩
      · rintro (⟨a, rfl⟩ | h)
        · exact singleton_nonempty a
        · rw [← card_pos]; omega
    have hdisj : Disjoint (univ.image fun i : Fin n => ({i} : Finset (Fin n)))
        (univ.filter fun S : Finset (Fin n) => 2 ≤ #S) := by
      rw [disjoint_left]
      intro S hS hS2
      obtain ⟨a, -, rfl⟩ := mem_image.1 hS
      have := (mem_filter.1 hS2).2
      rw [card_singleton] at this
      omega
    rw [e, sum_union hdisj, sum_image fun i _ j _ h => singleton_injective h]
  have hsingle : ∑ i, F {i} ≤ 2 * ∑ i, defect q f i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => hone i
  change ∑ S : Finset (Fin n) with S.Nonempty, F S ≤ _
  rw [hsplit]
  linarith

end ThresholdEntropy
