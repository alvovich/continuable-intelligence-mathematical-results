import APQuadratic.Geometry
import APQuadratic.Bound

/-!
# The best possible exponent of local error bounds
-/

set_option autoImplicit false

namespace APQuadratic

open Finset Filter
open scoped Topology

/-- The exponent `1 / D ^ n` and every smaller one are valid for local error bounds. -/
theorem validErrorExponent_of_le {n d : ℕ} (hd : 2 ≤ d) {τ : ℝ}
    (hτ : τ ≤ 1 / ((2 * (d / 2) : ℕ) : ℝ) ^ n) : ValidErrorExponent n d τ := by
  intro m p hdeg hconv y hy
  set D := 2 * (d / 2) with hD
  have hD1 : 1 ≤ D := by omega
  set f : Fin m → E n → ℝ := fun j x => MvPolynomial.eval (fun i => x i) (p j) with hf
  have hfD : ∀ j ∈ (univ : Finset (Fin m)), IsCP D (f j) := fun j _ =>
    (isCP_eval (p j) (hdeg j) (hconv j)).even hd
  set t := ex D n with ht
  have ht0 : 0 < t := ex_pos hD1 n
  have hτt : τ ≤ t := by
    have e : t = 1 / (D : ℝ) ^ n := by rw [ht, ex, one_div, inv_pow, one_div]
    rw [e]
    exact hτ
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz univ f hfD (‖y‖ + 1)
  have hfin : Module.finrank ℝ (E n) ≤ n := by rw [finrank_euclideanSpace_fin]
  obtain ⟨c, hc, h⟩ := errorBound hD1 n (E n) hfin (Fin m) univ f hfD y (fun j _ => hy j)
    (‖y‖ + 1) L (by positivity) hL
  refine ⟨c * L ^ (t - τ), 1, one_pos, fun x hx => ?_⟩
  set r := ⨆ j, max (f j x) 0 with hr
  have hxn : ‖x‖ ≤ ‖y‖ + 1 := by
    have e : x = y + (x - y) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  have hr0 : 0 ≤ r := Real.iSup_nonneg fun j => le_max_right _ _
  have hjr : ∀ j, f j x ≤ r := fun j =>
    (le_max_left _ _).trans (le_ciSup (f := fun j => max (f j x) 0) (Set.finite_range _).bddAbove j)
  have hrL : r ≤ L := by
    refine Real.iSup_le (fun j => max_le ?_ hL) hL
    have h1 := hlip j (mem_univ j) x y hxn (by linarith [norm_nonneg y])
    have h2 : f j y ≤ 0 := hy j
    have h3 : L * ‖x - y‖ ≤ L * 1 := by gcongr
    linarith
  obtain ⟨v, hv, hdist⟩ := h x hxn r hr0 hrL fun j _ => hjr j
  have h1 : Metric.infDist x {z : E n | ∀ j, MvPolynomial.eval (fun i => z i) (p j) ≤ 0} ≤
      ‖x - v‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem fun j => hv j (mem_univ j)
  have h2 : r ^ t ≤ L ^ (t - τ) * r ^ τ := by
    rcases hr0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow ht0.ne']
      exact mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg le_rfl _)
    · have e : t = (t - τ) + τ := by ring
      conv_lhs => rw [e, Real.rpow_add h0]
      have h3 : r ^ (t - τ) ≤ L ^ (t - τ) := Real.rpow_le_rpow hr0 hrL (by linarith)
      have h4 : 0 ≤ r ^ τ := Real.rpow_nonneg hr0 _
      gcongr
  calc Metric.infDist x {z : E n | ∀ j, MvPolynomial.eval (fun i => z i) (p j) ≤ 0}
      ≤ c * r ^ t := h1.trans hdist
    _ ≤ c * (L ^ (t - τ) * r ^ τ) := by gcongr
    _ = c * L ^ (t - τ) * r ^ τ := by ring

/-- The polynomials `x_i ^ D - x_{i+1}`, `i < N`, and `x_N ^ D`. -/
noncomputable def chain (c N : ℕ) (j : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) ℝ :=
  if h : (j : ℕ) < N then MvPolynomial.X j ^ (c + 2) - MvPolynomial.X ⟨(j : ℕ) + 1, by omega⟩
  else MvPolynomial.X j ^ (c + 2)

theorem eval_chain (c N : ℕ) (j : Fin (N + 1)) (x : E (N + 1)) :
    MvPolynomial.eval (fun i => x i) (chain c N j) =
      if h : (j : ℕ) < N then x j ^ (c + 2) - x ⟨(j : ℕ) + 1, by omega⟩ else x j ^ (c + 2) := by
  rw [chain]
  split_ifs with h
  · rw [map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_X]
  · rw [map_pow, MvPolynomial.eval_X]

theorem totalDegree_chain (c N : ℕ) (j : Fin (N + 1)) : (chain c N j).totalDegree ≤ c + 2 := by
  rw [chain]
  split_ifs with h
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X_pow]
    · rw [MvPolynomial.totalDegree_X]; omega
  · rw [MvPolynomial.totalDegree_X_pow]

theorem convexOn_chain (c N : ℕ) (hc : Even c) (j : Fin (N + 1)) :
    ConvexOn ℝ Set.univ fun x : E (N + 1) => MvPolynomial.eval (fun i => x i) (chain c N j) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := (Even.convexOn_pow (𝕜 := ℝ) (hc.add even_two)).2 (Set.mem_univ (x j))
    (Set.mem_univ (y j)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [eval_chain c N j (a • x + b • y), eval_chain c N j x, eval_chain c N j y]
  split_ifs
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact h

/-- The only solution of the chain is the origin. -/
theorem chain_solution (c N : ℕ) (hc : Even c) :
    {z : E (N + 1) | ∀ j, MvPolynomial.eval (fun i => z i) (chain c N j) ≤ 0} = {0} := by
  have heven : Even (c + 2) := hc.add even_two
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    have key : ∀ k (hk : k ≤ N), x ⟨N - k, by omega⟩ = 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        have h1 := hx ⟨N - 0, by omega⟩
        rw [eval_chain, dif_neg (by simp)] at h1
        exact pow_eq_zero_iff (by omega) |>.1 (le_antisymm h1 (heven.pow_nonneg _))
      | succ k ih =>
        intro hk
        have h1 := hx ⟨N - (k + 1), by omega⟩
        have hlt : N - (k + 1) < N := by omega
        rw [eval_chain, dif_pos hlt] at h1
        have e : (⟨N - (k + 1) + 1, by omega⟩ : Fin (N + 1)) = ⟨N - k, by omega⟩ := by
          ext; simp only; omega
        rw [e, ih (by omega), sub_zero] at h1
        exact pow_eq_zero_iff (by omega) |>.1 (le_antisymm h1 (heven.pow_nonneg _))
    ext i
    have h := key (N - i) (by omega)
    have e : (⟨N - (N - (i : ℕ)), by omega⟩ : Fin (N + 1)) = i := by
      ext; simp only; have := i.2; omega
    rw [e] at h
    simpa using h
  · rintro rfl j
    rw [eval_chain]
    split_ifs <;> simp

theorem le_norm_curve (c N : ℕ) {s : ℝ} (hs : 0 ≤ s) : s ≤ ‖curve c N s‖ := by
  have h := PiLp.norm_apply_le (curve c N s) 0
  rw [curve_apply, Fin.val_zero, pow_zero, pow_one, Real.norm_of_nonneg hs] at h
  exact h

theorem norm_curve_le (c N : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖curve c N s‖ ≤ √(N + 1) * s := by
  have h1 : ‖curve c N s‖ ^ 2 ≤ (√(N + 1) * s) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have h2 : ∀ i ∈ (univ : Finset (Fin (N + 1))), ‖curve c N s i‖ ^ 2 ≤ s ^ 2 := by
      intro i _
      rw [curve_apply, Real.norm_of_nonneg (pow_nonneg hs _)]
      have h3 : s ^ (c + 2) ^ (i : ℕ) ≤ s ^ 1 :=
        pow_le_pow_of_le_one hs hs1 (Nat.one_le_pow _ _ (by omega))
      rw [pow_one] at h3
      gcongr
    have h4 := sum_le_sum h2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    exact h4
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-- A valid exponent is at most `1 / D ^ n`. -/
theorem le_of_validErrorExponent {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) {τ : ℝ}
    (hτ : ValidErrorExponent n d τ) : τ ≤ 1 / ((2 * (d / 2) : ℕ) : ℝ) ^ n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  set c := 2 * (d / 2) - 2 with hc
  have hcD : 2 * (d / 2) = c + 2 := by omega
  have hceven : Even c := ⟨d / 2 - 1, by omega⟩
  rw [hcD]
  obtain ⟨C, ε, hε, h⟩ := hτ (N + 1) (chain c N)
    (fun j => (totalDegree_chain c N j).trans (by omega)) (convexOn_chain c N hceven) 0 (by
      have h0 : (0 : E (N + 1)) ∈
          {z : E (N + 1) | ∀ j, MvPolynomial.eval (fun i => z i) (chain c N j) ≤ 0} := by
        rw [chain_solution c N hceven]; exact Set.mem_singleton 0
      exact h0)
  rw [chain_solution c N hceven] at h
  by_contra hlt
  push Not at hlt
  set q : ℕ := (c + 2) ^ (N + 1) with hq
  have hq0 : (0 : ℝ) < q := by
    rw [hq]; positivity
  have hqcast : (((c + 2 : ℕ) : ℝ)) ^ (N + 1) = q := by rw [hq]; push_cast; rfl
  rw [hqcast] at hlt
  have hτ0 : 0 < τ := lt_trans (by positivity) hlt
  set e : ℝ := q * τ - 1 with he
  have he0 : 0 < e := by
    rw [div_lt_iff₀ hq0] at hlt
    rw [he]
    linarith
  -- the bound along the curve
  have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 → √(N + 1) * t ≤ ε → 1 ≤ |C| * t ^ e := by
    intro t ht ht1 htε
    have h1 := h (curve c N t) (by
      rw [sub_zero]
      exact (norm_curve_le c N ht.le ht1).trans htε)
    rw [Metric.infDist_singleton, dist_zero_right] at h1
    have hsup : (⨆ j, max (MvPolynomial.eval (fun i => curve c N t i) (chain c N j)) 0) ≤
        t ^ q := by
      refine Real.iSup_le (fun j => max_le ?_ (by positivity)) (by positivity)
      rw [eval_chain]
      split_ifs with hj
      · rw [curve_apply, curve_apply, ← pow_mul, ← pow_succ, sub_self]
        positivity
      · have hjN : (j : ℕ) = N := by have := j.2; omega
        rw [curve_apply, hjN, ← pow_mul, ← pow_succ]
    have hsup0 : 0 ≤ ⨆ j, max (MvPolynomial.eval (fun i => curve c N t i) (chain c N j)) 0 :=
      Real.iSup_nonneg fun j => le_max_right _ _
    have h2 := Real.rpow_le_rpow hsup0 hsup hτ0.le
    have h3 : t ≤ |C| * (t ^ q) ^ τ := by
      calc t ≤ ‖curve c N t‖ := le_norm_curve c N ht.le
        _ ≤ C * (⨆ j, max (MvPolynomial.eval (fun i => curve c N t i) (chain c N j)) 0) ^ τ := h1
        _ ≤ |C| * (⨆ j, max (MvPolynomial.eval (fun i => curve c N t i) (chain c N j)) 0) ^ τ := by
            gcongr
            exact le_abs_self C
        _ ≤ |C| * (t ^ q) ^ τ := by gcongr
    have h4 : (t ^ q) ^ τ = t ^ e * t := by
      have e1 : (q : ℝ) * τ = e + 1 := by rw [he]; ring
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, e1, Real.rpow_add ht, Real.rpow_one]
    rw [h4, ← mul_assoc] at h3
    have h5 : 1 * t ≤ |C| * t ^ e * t := by rw [one_mul]; exact h3
    exact le_of_mul_le_mul_right h5 ht
  have hlim : Tendsto (fun t : ℝ => |C| * t ^ e) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ e) (𝓝 0) (𝓝 ((0 : ℝ) ^ e)) :=
      (Real.continuousAt_rpow_const 0 e (Or.inr he0.le)).tendsto
    rw [Real.zero_rpow he0.ne'] at h1
    have h2 := (h1.const_mul |C|).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [mul_zero] at h2
  set t₀ := min 1 (ε / √(N + 1)) with ht₀
  have hsqrt : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have ht₀0 : 0 < t₀ := lt_min one_pos (by positivity)
  obtain ⟨t, ht1, ht2⟩ := ((hlim.eventually (eventually_lt_nhds one_pos)).and
    (Ioc_mem_nhdsGT ht₀0)).exists
  have ht3 : t ≤ ε / √(N + 1) := ht2.2.trans (min_le_right _ _)
  have h1 := hbound t ht2.1 (ht2.2.trans (min_le_left _ _)) (by
    rw [le_div_iff₀ hsqrt] at ht3
    linarith)
  linarith

/-- **The best possible exponent of local error bounds.** -/
theorem main_error : StatementErrorBound := fun _ _ _ hn hd =>
  ⟨le_of_validErrorExponent hn hd, validErrorExponent_of_le hd⟩

end APQuadratic
