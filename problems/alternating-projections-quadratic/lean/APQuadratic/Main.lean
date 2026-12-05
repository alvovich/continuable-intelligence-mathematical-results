import APQuadratic.Rate
import APQuadratic.Upper

/-!
# The theorems
-/

set_option autoImplicit false

namespace APQuadratic

open Finset Filter
open scoped Topology

theorem le_norm_base (c N : ℕ) (hN : 1 ≤ N) {s : ℝ} (hs : 0 ≤ s) : s ≤ ‖base c N s‖ := by
  have h1 : s ^ 2 ≤ ‖base c N s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h2 : ‖base c N s 0‖ ^ 2 ≤ ∑ i, ‖base c N s i‖ ^ 2 :=
      single_le_sum (f := fun i => ‖base c N s i‖ ^ 2) (fun _ _ => by positivity) (mem_univ 0)
    refine le_trans (le_of_eq ?_) h2
    rw [base_apply, Fin.val_zero, if_neg (by omega), pow_zero, pow_one, Real.norm_eq_abs, sq_abs]
  exact (pow_le_pow_iff_left₀ hs (norm_nonneg _) two_ne_zero).1 h1

theorem norm_base_le (c N : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖base c N s‖ ≤ √(N + 1) * s := by
  have h1 : ‖base c N s‖ ^ 2 ≤ (√(N + 1) * s) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : ∀ i ∈ (univ : Finset (Fin (N + 1))), ‖base c N s i‖ ^ 2 ≤ s ^ 2 := by
      intro i _
      rw [base_apply]
      split_ifs
      · rw [norm_zero]; nlinarith [sq_nonneg s]
      · rw [Real.norm_of_nonneg (pow_nonneg hs _)]
        have h3 : s ^ (c + 2) ^ (i : ℕ) ≤ s ^ 1 :=
          pow_le_pow_of_le_one hs hs1 (Nat.one_le_pow _ _ (by omega))
        rw [pow_one] at h3
        gcongr
    have h4 := sum_le_sum h2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    exact h4
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-- The exact rate in dimension `N + 1` for the degree `c + 2`. -/
theorem exact_rate (c N : ℕ) (hc : Even c) (hN : 1 ≤ N) : ∃ a b : ℕ → E (N + 1),
    IsAlternating (setA c N) (setB N) a b ∧ ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ k : ℕ, 1 ≤ k →
      m * (k : ℝ) ^ (-(1 / ((2 * (c + 2) ^ N - 2 : ℕ) : ℝ))) ≤ ‖b k‖ ∧
      ‖b k‖ ≤ M * (k : ℝ) ^ (-(1 / ((2 * (c + 2) ^ N - 2 : ℕ) : ℝ))) := by
  obtain ⟨s, x, hsx⟩ := exists_parameters c N
  set e : ℕ := 2 * (c + 2) ^ N - 2 with he
  have he2 : 2 ≤ e := by
    have : 2 ≤ (c + 2) ^ N := by
      calc 2 ≤ c + 2 := by omega
        _ = (c + 2) ^ 1 := (pow_one _).symm
        _ ≤ (c + 2) ^ N := Nat.pow_le_pow_right (by omega) hN
    omega
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hs0 : ∀ k, 0 < s k := fun k => (hsx k).1
  -- bounds of one step
  have hb : ∀ k, s (k + 1) ^ e ≤ x k ∧ x k ≤ ((c : ℝ) + 2) ^ (N - 1) * s (k + 1) ^ e ∧
      (c + 2) * x k ≤ 1 := fun k =>
    step_bounds c N hN (hs0 (k + 1)) (hsx k).2.2.2.1 (hsx k).2.2.2.2.1 (hsx k).2.2.2.2.2.1
      (hsx k).2.2.2.2.2.2 (hsx (k + 1)).2.1 (hsx (k + 1)).2.2.1
  set K : ℝ := ((c : ℝ) + 2) * ((c : ℝ) + 2) ^ (N - 1) / 2 with hK
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ ((c : ℝ) + 2) ^ (N - 1) := one_le_base_pow c (N - 1)
    rw [hK, le_div_iff₀ two_pos]
    nlinarith
  set y : ℕ → ℝ := fun k => (c + 2) * x k / 2 with hy
  have hσ : ∀ k, s k = s (k + 1) * (1 + 2 * y k) := by
    intro k
    have h1 := (hsx k).2.2.2.2.2.1
    have e1 : 2 * y k = (c + 2) * x k := by simp only [hy]; ring
    rw [e1]
    exact h1
  have hy1 : ∀ k, s (k + 1) ^ e ≤ y k := by
    intro k
    have h1 := (hb k).1
    have h2 := (hsx k).2.2.2.2.1
    simp only [hy]
    nlinarith [mul_nonneg hc0 h2]
  have hy2 : ∀ k, y k ≤ K * s (k + 1) ^ e := by
    intro k
    have h1 := mul_le_mul_of_nonneg_left (hb k).2.1 (by linarith : (0 : ℝ) ≤ c + 2)
    simp only [hy, hK]
    linarith
  have hy3 : ∀ k, 2 * y k ≤ 1 := by
    intro k
    have h1 := (hb k).2.2
    simp only [hy]
    linarith
  have hstep := fun k => rate_step (K := K) (c := 2 * e / 2 ^ e) (e := e) (by omega)
    (hs0 (k + 1)) (hsx k).2.2.2.1 (hσ k) (hy1 k) (hy2 k) (hy3 k) rfl
  have he0 : (0 : ℝ) < e := by
    have : 0 < e := by omega
    exact_mod_cast this
  have hcK : (2 : ℝ) * e / 2 ^ e ≤ e * 2 ^ e * (2 * K) := by
    have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ one_le_two
    rw [div_le_iff₀ (by positivity)]
    calc (2 : ℝ) * e = e * 1 * (2 * 1) * 1 := by ring
      _ ≤ e * 2 ^ e * (2 * K) * 2 ^ e := by gcongr
  obtain ⟨m, M, hm, hM, hmM⟩ := power_law (s := s) (e := e) (c := 2 * e / 2 ^ e)
    (K := e * 2 ^ e * (2 * K)) (by omega) hs0 (by positivity) hcK
    (fun k => (hstep k).1) (fun k => (hstep k).2)
  refine ⟨fun k => curve c N (s (k + 1)), fun k => base c N (s k), fun k => ⟨?_, ?_⟩,
    m, √(N + 1) * M, hm, by positivity, fun k hk => ⟨?_, ?_⟩⟩
  · exact isNearest_curve c N hc hN (hs0 (k + 1)) (hsx k).2.2.2.1 (hsx k).2.2.2.2.1
      (hsx k).2.2.2.2.2.1 (hsx k).2.2.2.2.2.2
  · exact isNearest_base c N (hs0 (k + 1)).le
  · exact (hmM k hk).1.trans (le_norm_base c N hN (hs0 k).le)
  · refine (norm_base_le c N (hs0 k).le (hsx k).2.1).trans ?_
    rw [mul_assoc]
    gcongr
    exact (hmM k hk).2

theorem cast_exponent (D N : ℕ) (hD : 1 ≤ D) :
    ((2 * D ^ N - 2 : ℕ) : ℝ) = 2 * (D : ℝ) ^ N - 2 := by
  have h : 2 ≤ 2 * D ^ N := by
    have := Nat.one_le_pow N D hD
    omega
  rw [Nat.cast_sub h]
  push_cast
  rfl

/-- **The exact rate in every dimension and for every even degree.** -/
theorem main_exact : StatementExact := by
  intro n m hn hm
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hN : 1 ≤ N := by omega
  have hc : Even (2 * m - 2) := ⟨m - 1, by omega⟩
  have hcm : 2 * m - 2 + 2 = 2 * m := by omega
  obtain ⟨a, b, hab, c, C, hc0, hC, h⟩ := exact_rate (2 * m - 2) N hc hN
  rw [cast_exponent _ _ (by omega), hcm] at h
  refine ⟨setA (2 * m - 2) N, setB N, ?_, isConvexPolynomialSet_setB (2 * m) N (by omega),
    fun hm1 => ?_, inter_eq _ N hc hN, a, b, hab, c, C, hc0, hC, ?_⟩
  · have h1 := isConvexPolynomialSet_setA (2 * m - 2) N hc
    rwa [hcm] at h1
  · subst hm1
    exact ⟨isConvexQuadraticSet_setA N, isConvexQuadraticSet_setB N⟩
  · rw [Nat.add_sub_cancel]
    exact h

/-- The sequence `b 0, a 0, b 1, a 1, …`. -/
def interleave {n : ℕ} (a b : ℕ → E n) (k : ℕ) : E n := if k % 2 = 0 then b (k / 2) else a (k / 2)

theorem isCyclic_interleave {n : ℕ} {A B : Set (E n)} {a b : ℕ → E n} (h : IsAlternating A B a b) :
    IsCyclic (![A, B] : Fin (1 + 1) → Set (E n)) (interleave a b) := by
  intro k
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · have e1 : Fin.ofNat (1 + 1) (2 * t) = 0 := by
      ext; simp
    have e2 : interleave a b (2 * t) = b t := by
      simp [interleave]
    have e3 : interleave a b (2 * t + 1) = a t := by
      have h1 : (2 * t + 1) % 2 = 1 := by omega
      have h2 : (2 * t + 1) / 2 = t := by omega
      simp [interleave, h1, h2]
    rw [e1, e2, e3]
    exact (h t).1
  · have e1 : Fin.ofNat (1 + 1) (2 * t + 1) = 1 := by
      ext; simp
    have e2 : interleave a b (2 * t + 1) = a t := by
      have h1 : (2 * t + 1) % 2 = 1 := by omega
      have h2 : (2 * t + 1) / 2 = t := by omega
      simp [interleave, h1, h2]
    have e3 : interleave a b (2 * t + 1 + 1) = b (t + 1) := by
      have h1 : (2 * t + 1 + 1) % 2 = 0 := by omega
      have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      simp [interleave, h1, h2]
    rw [e1, e2, e3]
    exact (h t).2

/-- A valid exponent is at most the exponent of a slow pair. -/
theorem le_of_pair {n : ℕ} {P : Set (E n) → Prop} {θ t : ℝ} (hθ : ValidExponent n P θ)
    {A B : Set (E n)} (hA : P A) (hB : P B) (hAB : A ∩ B = {0}) {a b : ℕ → E n}
    (hab : IsAlternating A B a b) {c : ℝ} (hc : 0 < c)
    (h : ∀ k : ℕ, 1 ≤ k → c * (k : ℝ) ^ (-t) ≤ ‖b k‖) : θ ≤ t := by
  have hinter : ⋂ i, (![A, B] : Fin (1 + 1) → Set (E n)) i = {0} := by
    rw [← hAB]
    ext x
    simp [Fin.forall_fin_two]
  obtain ⟨z, hz, M, hM⟩ := hθ 1 ![A, B] (by
      intro i
      fin_cases i
      · exact hA
      · exact hB) (by rw [hinter]; exact Set.singleton_nonempty 0) _ (isCyclic_interleave hab)
  rw [hinter, Set.mem_singleton_iff] at hz
  subst hz
  simp only [sub_zero] at hM
  by_contra hlt
  push Not at hlt
  have hbound : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ (θ - t) ≤ M * (2 : ℝ) ^ (-θ) / c := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h0 := hM (2 * k) (by omega)
    have e : interleave a b (2 * k) = b k := by simp [interleave]
    rw [e] at h0
    have h1 := (h k hk).trans h0
    push_cast at h1
    rw [Real.mul_rpow zero_le_two hk0.le] at h1
    rw [le_div_iff₀ hc, sub_eq_add_neg, Real.rpow_add hk0]
    have h2 : (k : ℝ) ^ θ * (k : ℝ) ^ (-θ) = 1 := by
      rw [← Real.rpow_add hk0, add_neg_cancel, Real.rpow_zero]
    calc (k : ℝ) ^ θ * (k : ℝ) ^ (-t) * c = (k : ℝ) ^ θ * (c * (k : ℝ) ^ (-t)) := by ring
      _ ≤ (k : ℝ) ^ θ * (M * ((2 : ℝ) ^ (-θ) * (k : ℝ) ^ (-θ))) := by gcongr
      _ = M * (2 : ℝ) ^ (-θ) * ((k : ℝ) ^ θ * (k : ℝ) ^ (-θ)) := by ring
      _ = M * (2 : ℝ) ^ (-θ) := by rw [h2, mul_one]
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ (θ - t)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk1, hk2⟩ := ((hlim.eventually (eventually_gt_atTop (M * (2 : ℝ) ^ (-θ) / c))).and
    (eventually_ge_atTop 1)).exists
  exact absurd (hbound k hk2) (not_le.2 hk1)

/-- A smaller exponent is valid as well. -/
theorem ValidExponent.mono {n : ℕ} {P : Set (E n) → Prop} {θ θ' : ℝ} (h : ValidExponent n P θ)
    (hθ : θ' ≤ θ) : ValidExponent n P θ' := by
  intro m C hC hne x hx
  obtain ⟨z, hz, M, hM⟩ := h m C hC hne x hx
  refine ⟨z, hz, M, fun k hk => (hM k hk).trans ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hM0 : 0 ≤ M := by
    have h1 := (norm_nonneg _).trans (hM k hk)
    exact nonneg_of_mul_nonneg_left h1 (Real.rpow_pos_of_pos hk0 _)
  gcongr

/-- **The right exponent for convex polynomials of degree at most `d`.** -/
theorem main_degree : StatementDegree := by
  intro n d θ hn hd
  have hm : 1 ≤ d / 2 := by omega
  constructor
  · intro hθ
    obtain ⟨A, B, hA, hB, -, hAB, a, b, hab, c, C, hc, -, h⟩ := main_exact n (d / 2) hn hm
    have hle : ∀ S : Set (E n), IsConvexPolynomialSet (2 * (d / 2)) S →
        IsConvexPolynomialSet d S := by
      rintro S ⟨m, p, hdeg, hconv, hS⟩
      exact ⟨m, p, fun j => (hdeg j).trans (by omega), hconv, hS⟩
    exact le_of_pair hθ (hle A hA) (hle B hB) hAB hab hc fun k hk => (h k hk).1
  · intro h
    have h1 := valid_exponent (n := n) (d := 2 * (d / 2)) hn (by omega)
      (P := IsConvexPolynomialSet d) fun S hS => hS.isCPSet.even hd
    exact h1.mono h

/-- **The right exponent for convex quadratic functions.** -/
theorem main : Statement := by
  intro n θ hn
  have e : 2 * (2 : ℝ) ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ']
    congr 1
    omega
  constructor
  · intro hθ
    obtain ⟨A, B, -, -, hq, hAB, a, b, hab, c, C, hc, -, h⟩ := main_exact n 1 hn le_rfl
    obtain ⟨hA, hB⟩ := hq rfl
    have h1 := le_of_pair hθ hA hB hAB hab hc fun k hk => (h k hk).1
    push_cast at h1
    rwa [e] at h1
  · intro h
    have h1 := valid_exponent (n := n) (d := 2) hn le_rfl (P := IsConvexQuadraticSet)
      fun S hS => hS.isCPSet
    push_cast at h1
    rw [e] at h1
    exact h1.mono h

end APQuadratic
