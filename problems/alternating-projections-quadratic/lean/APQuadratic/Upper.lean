import APQuadratic.Basic
import APQuadratic.Bound

/-!
# The exponent `1 / (2 d ^ (n - 1) - 2)` is valid

The Hölder regularity gives a recursion for the distance to the common points at the end of each
cycle.
-/

set_option autoImplicit false

namespace APQuadratic

open Finset Filter
open scoped Topology

/-- Hölder regularity for finitely many sets of the class. -/
theorem exists_regularity {d n m : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (C : Fin (m + 1) → Set (E n))
    (hC : ∀ i, IsCPSet d (C i)) (hne : (⋂ i, C i).Nonempty) (R ρ : ℝ) (hR : 0 ≤ R)
    (hρ : 0 ≤ ρ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : E n, ‖u‖ ≤ R → ∀ δ : ℝ, 0 ≤ δ → δ ≤ ρ → ∀ y : Fin (m + 1) → E n,
      (∀ i, ‖u - y i‖ ≤ δ) → (∀ i, y i ∈ C i) →
        ∃ v ∈ ⋂ i, C i, ‖u - v‖ ≤ c * δ ^ ex d (n - 1) := by
  choose M g hg hCeq using hC
  set f : (Σ i : Fin (m + 1), Fin (M i)) → E n → ℝ := fun j => g j.1 j.2 with hf
  have hmem : ∀ i x, x ∈ C i ↔ ∀ k, f ⟨i, k⟩ x ≤ 0 := by
    intro i x
    rw [hCeq i, Set.mem_ofPred_eq]
  have hinter : ∀ x, x ∈ ⋂ i, C i ↔ ∀ j ∈ (univ : Finset (Σ i : Fin (m + 1), Fin (M i))),
      f j x ≤ 0 := by
    intro x
    rw [Set.mem_iInter]
    constructor
    · rintro h ⟨i, k⟩ _
      exact (hmem i x).1 (h i) k
    · intro h i
      exact (hmem i x).2 fun k => h ⟨i, k⟩ (mem_univ _)
  obtain ⟨s, hs⟩ := hne
  have hfin : Module.finrank ℝ (E n) ≤ (n - 1) + 1 := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨c', hc', h⟩ := holder hd (n - 1) hfin univ f Sigma.fst
    (fun j _ => hg j.1 j.2) s ((hinter s).1 hs) R ρ hR hρ
  refine ⟨c', hc', fun u hu δ hδ hδρ y hy hyC => ?_⟩
  obtain ⟨v, hv, hdist⟩ := h u hu δ hδ hδρ y hy fun j _ => (hmem j.1 _).1 (hyC j.1) j.2
  exact ⟨v, (hinter v).2 hv, hdist⟩

/-- A nonnegative sequence with `D_{t+1} ≤ D_t - κ D_t ^ (e + 1)`. -/
theorem recursion_bound {D : ℕ → ℝ} {κ : ℝ} {e : ℕ} (he : 1 ≤ e) (hκ : 0 < κ)
    (hD : ∀ t, 0 ≤ D t) (hstep : ∀ t, D (t + 1) ≤ D t - κ * D t ^ (e + 1)) (t : ℕ) :
    κ * e * t * D t ^ e ≤ 1 := by
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  induction t with
  | zero => simp
  | succ t ih =>
    rcases (hD t).lt_or_eq with hpos | hzero
    · set y := κ * D t ^ e with hy
      have hy0 : 0 ≤ y := by positivity
      have h1 : D (t + 1) ≤ D t * (1 - y) := by
        have := hstep t
        rw [pow_succ] at this
        rw [hy]; linarith
      have hy1 : 0 ≤ 1 - y := by
        have h2 : 0 ≤ D t * (1 - y) := (hD (t + 1)).trans h1
        exact nonneg_of_mul_nonneg_right h2 hpos
      have h2 : D (t + 1) ^ e ≤ D t ^ e * (1 - y) ^ e := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (hD _) h1 e
      have h3 : (1 + e * y) * (1 - y) ^ e ≤ 1 := by
        have h4 : 1 + e * y ≤ (1 + y) ^ e := one_add_mul_le_pow (by linarith) e
        calc (1 + e * y) * (1 - y) ^ e ≤ (1 + y) ^ e * (1 - y) ^ e := by gcongr
          _ = (1 - y ^ 2) ^ e := by rw [← mul_pow]; congr 1; ring
          _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
      have h5 : e * t * y ≤ 1 := by rw [hy]; linarith
      have h6 : 0 ≤ (1 - y) ^ e := by positivity
      push_cast
      calc κ * e * (t + 1) * D (t + 1) ^ e ≤ κ * e * (t + 1) * (D t ^ e * (1 - y) ^ e) := by gcongr
        _ = (e * t * y + e * y) * (1 - y) ^ e := by rw [hy]; ring
        _ ≤ (1 + e * y) * (1 - y) ^ e := by gcongr
        _ ≤ 1 := h3
    · have h1 := hstep t
      rw [← hzero, zero_pow (Nat.succ_ne_zero e), mul_zero, sub_zero] at h1
      have h2 : D (t + 1) = 0 := le_antisymm h1 (hD _)
      rw [h2, zero_pow (by omega), mul_zero]
      exact zero_le_one

theorem ex_mul {d : ℕ} (hd : 1 ≤ d) (p : ℕ) : ex d p * (d ^ p : ℕ) = 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [ex]
  push_cast
  rw [← mul_pow, one_div, inv_mul_cancel₀ hd0.ne', one_pow]

/-- **The exponent `1 / (2 d ^ (n - 1) - 2)` is valid.** -/
theorem valid_exponent {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) {P : Set (E n) → Prop}
    (hP : ∀ S, P S → IsCPSet d S) : ValidExponent n P (1 / (2 * (d : ℝ) ^ (n - 1) - 2)) := by
  intro m C hPC hne x hx
  have hC : ∀ i, IsCPSet d (C i) := fun i => hP _ (hPC i)
  set S := ⋂ i, C i with hS
  obtain ⟨N, hN⟩ : ∃ N, N = m + 1 := ⟨_, rfl⟩
  have hconv : ∀ i, Convex ℝ (C i) := fun i => (hC i).convex
  have hclosed : IsClosed S := isClosed_iInter fun i => (hC i).isClosed
  -- Fejér monotonicity
  have hfejer : ∀ w ∈ S, ∀ k, ‖x (k + 1) - w‖ ^ 2 + ‖x k - x (k + 1)‖ ^ 2 ≤ ‖x k - w‖ ^ 2 :=
    fun w hw k => (hx k).fejer (hconv _) (Set.mem_iInter.1 hw _)
  have hmono : ∀ w ∈ S, ∀ k, ‖x (k + 1) - w‖ ≤ ‖x k - w‖ := by
    intro w hw k
    have h := hfejer w hw k
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ‖x k - x (k + 1)‖]
  have hmono' : ∀ w ∈ S, ∀ k i, ‖x (k + i) - w‖ ≤ ‖x k - w‖ := by
    intro w hw k i
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (hmono w hw (k + i)).trans ih
  have hcycle : ∀ w ∈ S, ∀ k i, ‖x (k + i) - w‖ ^ 2 +
      ∑ j ∈ range i, ‖x (k + j) - x (k + j + 1)‖ ^ 2 ≤ ‖x k - w‖ ^ 2 := by
    intro w hw k i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ]
      have := hfejer w hw (k + i)
      have e : k + (i + 1) = k + i + 1 := by omega
      rw [e]
      linarith
  obtain ⟨z₀, hz₀⟩ := hne
  set R := ‖x 0 - z₀‖ + ‖z₀‖ with hR
  have hR0 : 0 ≤ R := by positivity
  have hbdd : ∀ k, ‖x k‖ ≤ R := by
    intro k
    have h := hmono' z₀ hz₀ 0 k
    rw [zero_add] at h
    have e : x k = (x k - z₀) + z₀ := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  -- the sum of the steps of a cycle
  set r : ℕ → ℝ := fun t => ∑ j ∈ range N, ‖x (t * N + j) - x (t * N + j + 1)‖ with hr
  have hr0 : ∀ t, 0 ≤ r t := fun t => sum_nonneg fun _ _ => norm_nonneg _
  have hrρ : ∀ t, r t ≤ N * (2 * R) := by
    intro t
    have : ∀ j ∈ range N, ‖x (t * N + j) - x (t * N + j + 1)‖ ≤ 2 * R := fun j _ =>
      (norm_sub_le _ _).trans (by linarith [hbdd (t * N + j), hbdd (t * N + j + 1)])
    have h := sum_le_sum this
    simpa using h
  have hrsq : ∀ t, r t ^ 2 ≤ N * ∑ j ∈ range N, ‖x (t * N + j) - x (t * N + j + 1)‖ ^ 2 := by
    intro t
    have := sq_sum_le_card_mul_sum_sq (s := range N)
      (f := fun j => ‖x (t * N + j) - x (t * N + j + 1)‖)
    rwa [card_range] at this
  have hdistsum : ∀ t i, i ≤ N → ‖x (t * N) - x (t * N + i)‖ ≤ r t := by
    intro t i hi
    have h1 : ∀ i, ‖x (t * N) - x (t * N + i)‖ ≤
        ∑ j ∈ range i, ‖x (t * N + j) - x (t * N + j + 1)‖ := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [sum_range_succ]
        have e : x (t * N) - x (t * N + (i + 1)) = (x (t * N) - x (t * N + i)) +
            (x (t * N + i) - x (t * N + i + 1)) := by rw [← add_assoc]; abel
        rw [e]
        exact (norm_add_le _ _).trans (by linarith)
    exact (h1 i).trans (sum_le_sum_of_subset_of_nonneg (range_mono hi) fun _ _ _ => norm_nonneg _)
  -- regularity
  obtain ⟨c, hc, hreg⟩ := exists_regularity (by omega) (by omega) C hC ⟨z₀, hz₀⟩ R
    (N * (2 * R)) hR0
    (by positivity)
  set δ : ℕ → ℝ := fun t => Metric.infDist (x (t * N)) S with hδ
  have hδ0 : ∀ t, 0 ≤ δ t := fun t => Metric.infDist_nonneg
  have hSne : S.Nonempty := ⟨z₀, hz₀⟩
  have hdr : ∀ t, δ t ≤ c * r t ^ ex d (n - 1) := by
    intro t
    obtain ⟨v, hv, hvd⟩ := hreg (x (t * N)) (hbdd _) (r t) (hr0 t) (hrρ t)
      (fun i => x (t * N + i + 1)) (fun i => by
        have := hdistsum t (i + 1) (by have := i.2; omega)
        simpa only [add_assoc] using this) (fun i => by
        have h := (hx (t * N + i)).1
        have e : Fin.ofNat (m + 1) (t * N + i) = i := by
          ext
          simp only [Fin.val_ofNat]
          rw [hN, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]
        rwa [e] at h)
    calc δ t ≤ dist (x (t * N)) v := Metric.infDist_le_dist_of_mem hv
      _ = ‖x (t * N) - v‖ := dist_eq_norm _ _
      _ ≤ _ := hvd
  have hdstep : ∀ t, δ (t + 1) ^ 2 ≤ δ t ^ 2 - r t ^ 2 / N := by
    intro t
    set sq := ∑ j ∈ range N, ‖x (t * N + j) - x (t * N + j + 1)‖ ^ 2 with hsq
    have hsq0 : 0 ≤ sq := sum_nonneg fun _ _ => by positivity
    have h1 : √(δ (t + 1) ^ 2 + sq) ≤ δ t := by
      rw [hδ, Metric.le_infDist hSne]
      intro w hw
      rw [dist_eq_norm]
      refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
      have h2 := hcycle w hw (t * N) N
      have e : t * N + N = (t + 1) * N := by ring
      rw [e] at h2
      have h3 : δ (t + 1) ≤ ‖x ((t + 1) * N) - w‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hw
      have h4 : δ (t + 1) ^ 2 ≤ ‖x ((t + 1) * N) - w‖ ^ 2 := by
        have := hδ0 (t + 1)
        gcongr
      linarith
    have h2 : δ (t + 1) ^ 2 + sq ≤ δ t ^ 2 := by
      rw [Real.sqrt_le_left (hδ0 t)] at h1
      exact h1
    have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
    have h3 : r t ^ 2 / N ≤ sq := by
      rw [div_le_iff₀ hNpos]
      have := hrsq t
      linarith
    linarith
  -- the recursion
  set q : ℕ := d ^ (n - 1) with hq
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc 2 ≤ d := hd
      _ = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  set c₁ := c + 1 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hdq : ∀ t, δ t ^ q ≤ c₁ ^ q * r t := by
    intro t
    have h1 : δ t ≤ c₁ * r t ^ ex d (n - 1) := (hdr t).trans (by
      have : 0 ≤ r t ^ ex d (n - 1) := Real.rpow_nonneg (hr0 t) _
      rw [hc₁]; nlinarith)
    calc δ t ^ q ≤ (c₁ * r t ^ ex d (n - 1)) ^ q := pow_le_pow_left₀ (hδ0 t) h1 q
      _ = c₁ ^ q * r t := by
        rw [mul_pow, ← Real.rpow_mul_natCast (hr0 t), hq, ex_mul (by omega), Real.rpow_one]
  set κ : ℝ := 1 / (N * (c₁ ^ q) ^ 2) with hκ
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hκ0 : 0 < κ := by positivity
  set D : ℕ → ℝ := fun t => δ t ^ 2 with hD
  have hDstep : ∀ t, D (t + 1) ≤ D t - κ * D t ^ (q - 1 + 1) := by
    intro t
    have h1 := hdstep t
    have h2 := hdq t
    have h3 : (δ t ^ q) ^ 2 ≤ (c₁ ^ q * r t) ^ 2 := by
      have := hδ0 t
      gcongr
    have e : q - 1 + 1 = q := by omega
    rw [e]
    have h4 : κ * D t ^ q ≤ r t ^ 2 / N := by
      have e2 : D t ^ q = (δ t ^ q) ^ 2 := by
        change (δ t ^ 2) ^ q = (δ t ^ q) ^ 2
        ring
      rw [e2, hκ, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hNpos]
      calc (δ t ^ q) ^ 2 * N ≤ (c₁ ^ q * r t) ^ 2 * N := by gcongr
        _ = r t ^ 2 * (N * (c₁ ^ q) ^ 2) := by ring
    simp only [hD] at h4 ⊢
    linarith
  have hbound := recursion_bound (e := q - 1) (by omega) hκ0 (fun t => by positivity) hDstep
  -- the rate of the distances
  set e : ℕ := 2 * (q - 1) with he
  have he1 : 1 ≤ e := by omega
  have he0 : (0 : ℝ) < e := by exact_mod_cast he1
  have hecast : (e : ℝ) = 2 * (d : ℝ) ^ (n - 1) - 2 := by
    rw [he]
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
    rw [hq]
    push_cast
    ring
  set G : ℝ := (κ * ((q - 1 : ℕ) : ℝ))⁻¹ with hG
  have hq10 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    have : 0 < q - 1 := by omega
    exact_mod_cast this
  have hG0 : 0 < G := by positivity
  have hrate : ∀ t : ℕ, 1 ≤ t → δ t ≤ G ^ (1 / (e : ℝ)) * (t : ℝ) ^ (-(1 / (e : ℝ))) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
    have h1 := hbound t
    have h2 : δ t ^ e ≤ G * (t : ℝ)⁻¹ := by
      have e1 : δ t ^ e = D t ^ (q - 1) := by
        change δ t ^ e = (δ t ^ 2) ^ (q - 1)
        rw [← pow_mul, he]
      rw [e1, hG, ← mul_inv, inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith
    have h3 : δ t = (δ t ^ e) ^ (1 / (e : ℝ)) := by
      rw [one_div, Real.pow_rpow_inv_natCast (hδ0 t) (by omega)]
    rw [h3, Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le, ← Real.mul_rpow hG0.le (by positivity)]
    exact Real.rpow_le_rpow (by have := hδ0 t; positivity) h2 (by positivity)
  set θ : ℝ := 1 / (e : ℝ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hdlim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ => G ^ θ * (t : ℝ) ^ (-θ)) atTop (𝓝 (G ^ θ * 0)) :=
      ((tendsto_rpow_neg_atTop hθ0).comp tendsto_natCast_atTop_atTop).const_mul _
    rw [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall hδ0) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact hrate t ht
  -- the sequence is Cauchy
  have hpair : ∀ k i j, k ≤ i → k ≤ j → dist (x i) (x j) ≤ 2 * δ (k / N) := by
    intro k i j hi hj
    set t := k / N with ht
    have htk : t * N ≤ k := Nat.div_mul_le_self k N
    obtain ⟨i', rfl⟩ : ∃ i', i = t * N + i' := ⟨i - t * N, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = t * N + j' := ⟨j - t * N, by omega⟩
    have h1 : dist (x (t * N + i')) (x (t * N + j')) / 2 ≤ δ t := by
      rw [hδ, Metric.le_infDist hSne]
      intro w hw
      have h2 := hmono' w hw (t * N) i'
      have h3 := hmono' w hw (t * N) j'
      have h4 : dist (x (t * N + i')) (x (t * N + j')) ≤
          dist (x (t * N + i')) w + dist (x (t * N + j')) w := dist_triangle_right _ _ _
      rw [dist_eq_norm (x (t * N + i')) w, dist_eq_norm (x (t * N + j')) w] at h4
      rw [dist_eq_norm (x (t * N)) w]
      linarith
    linarith
  have hdiv : Tendsto (fun k : ℕ => k / N) atTop atTop :=
    Nat.tendsto_div_const_atTop (by omega)
  have hblim : Tendsto (fun k => 2 * δ (k / N)) atTop (𝓝 0) := by
    have := (hdlim.comp hdiv).const_mul 2
    simpa using this
  have hcauchy : CauchySeq x := cauchySeq_of_le_tendsto_0 _ (fun i j k hi hj => hpair k i j hi hj)
    hblim
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdistz : ∀ k, ‖x k - z‖ ≤ 2 * δ (k / N) := by
    intro k
    rw [← dist_eq_norm]
    refine le_of_tendsto (tendsto_const_nhds.dist hz) ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    exact hpair k k j le_rfl hj
  have hzS : z ∈ S := by
    rw [hclosed.mem_iff_infDist_zero hSne]
    have hsub : Tendsto (fun t : ℕ => x (t * N)) atTop (𝓝 z) := by
      refine hz.comp (tendsto_atTop_mono (fun t => ?_) tendsto_id)
      exact Nat.le_mul_of_pos_right t (by omega)
    have h1 : Tendsto δ atTop (𝓝 (Metric.infDist z S)) :=
      ((Metric.continuous_infDist_pt S).tendsto z).comp hsub
    exact tendsto_nhds_unique h1 hdlim
  refine ⟨z, hzS, 2 * (G ^ θ * (2 * N) ^ θ) + 2 * δ 0 * (N : ℝ) ^ θ, fun k hk => ?_⟩
  rw [← hecast, ← hθ]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkθ : 0 ≤ (k : ℝ) ^ (-θ) := Real.rpow_nonneg hk0.le _
  have hA : 0 ≤ 2 * (G ^ θ * (2 * N) ^ θ) := by positivity
  have hB : 0 ≤ 2 * δ 0 * (N : ℝ) ^ θ := by have := hδ0 0; positivity
  refine (hdistz k).trans ?_
  rw [add_mul]
  rcases Nat.eq_zero_or_pos (k / N) with h0 | h1
  · have hkN : k < N := by
      by_contra hcon
      have := Nat.div_pos (not_lt.1 hcon) (by omega : 0 < N)
      omega
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ θ * (k : ℝ) ^ (-θ) := by
      rw [Real.rpow_neg hk0.le, ← div_eq_mul_inv, ← Real.div_rpow hNpos.le hk0.le]
      refine Real.one_le_rpow ?_ hθ0.le
      rw [le_div_iff₀ hk0, one_mul]
      exact_mod_cast hkN.le
    rw [h0]
    have h3 : 2 * δ 0 ≤ 2 * δ 0 * ((N : ℝ) ^ θ * (k : ℝ) ^ (-θ)) :=
      le_mul_of_one_le_right (by have := hδ0 0; positivity) h2
    have h4 : 0 ≤ 2 * (G ^ θ * (2 * (N : ℝ)) ^ θ) * (k : ℝ) ^ (-θ) := mul_nonneg hA hkθ
    linarith
  · have h2 := hrate (k / N) h1
    have ht0 : (0 : ℝ) < ((k / N : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : (k : ℝ) / (2 * N) ≤ ((k / N : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : k < (k / N + 1) * N := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
      have h5 : (k / N + 1) * N ≤ (k / N) * (2 * N) := by nlinarith
      have h6 : k ≤ (k / N) * (2 * N) := by omega
      exact_mod_cast h6
    have h4 : ((k / N : ℕ) : ℝ) ^ (-θ) ≤ (2 * N) ^ θ * (k : ℝ) ^ (-θ) := by
      calc ((k / N : ℕ) : ℝ) ^ (-θ) ≤ ((k : ℝ) / (2 * N)) ^ (-θ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
        _ = (2 * N) ^ θ * (k : ℝ) ^ (-θ) := by
            rw [Real.div_rpow hk0.le (by positivity),
              Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * N), div_inv_eq_mul, mul_comm]
    calc 2 * δ (k / N) ≤ 2 * (G ^ θ * ((k / N : ℕ) : ℝ) ^ (-θ)) := by linarith
      _ ≤ 2 * (G ^ θ * ((2 * N) ^ θ * (k : ℝ) ^ (-θ))) := by gcongr
      _ = 2 * (G ^ θ * (2 * N) ^ θ) * (k : ℝ) ^ (-θ) := by ring
      _ ≤ 2 * (G ^ θ * (2 * N) ^ θ) * (k : ℝ) ^ (-θ) + 2 * δ 0 * (N : ℝ) ^ θ * (k : ℝ) ^ (-θ) :=
          le_add_of_nonneg_right (mul_nonneg hB hkθ)

end APQuadratic
