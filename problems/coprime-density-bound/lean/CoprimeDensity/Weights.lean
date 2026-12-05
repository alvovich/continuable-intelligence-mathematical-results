import CoprimeDensity.Poly

/-!
# The weights of the supports

The moduli are grouped by the sets of their prime divisors.
-/

set_option autoImplicit false

open Finset

namespace CoprimeDensity

variable {κ : Type*}

/-- The set of the primes `p k` that divide `m`. -/
def supp [Fintype κ] (p : κ → ℕ) (m : ℕ) : Finset κ := {k | p k ∣ m}

theorem mem_supp [Fintype κ] {p : κ → ℕ} {m : ℕ} {k : κ} : k ∈ supp p m ↔ p k ∣ m := by
  simp [supp]

/-- The elements of `G` are greater than one, and all their prime divisors are among the `p k`. -/
def Over (p : κ → ℕ) (G : Finset ℕ) : Prop :=
  ∀ m ∈ G, 1 < m ∧ ∀ q, q.Prime → q ∣ m → ∃ k, p k = q

theorem Over.subset {p : κ → ℕ} {G H : Finset ℕ} (h : Over p G) (hH : H ⊆ G) : Over p H :=
  fun m hm => h m (hH hm)

theorem supp_nonempty [Fintype κ] {p : κ → ℕ} {G : Finset ℕ} (h : Over p G) {m : ℕ} (hm : m ∈ G) :
    supp p m ≠ ∅ := by
  obtain ⟨h1, h2⟩ := h m hm
  obtain ⟨k, hk⟩ := h2 m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
  exact ne_empty_of_mem (mem_supp.2 (hk ▸ Nat.minFac_dvd m))

theorem coprime_iff_disjoint [Fintype κ]
    {p : κ → ℕ} (hp : ∀ k, (p k).Prime) {G : Finset ℕ} (h : Over p G)
    {m n : ℕ} (hm : m ∈ G) : m.Coprime n ↔ Disjoint (supp p m) (supp p n) := by
  constructor
  · intro hc
    rw [disjoint_left]
    intro k hk hk'
    exact Nat.not_coprime_of_dvd_of_dvd (hp k).one_lt (mem_supp.1 hk) (mem_supp.1 hk') hc
  · intro hd
    by_contra hc
    obtain ⟨q, hq, hqm, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    obtain ⟨k, rfl⟩ := (h m hm).2 q hq hqm
    exact disjoint_left.1 hd (mem_supp.2 hqm) (mem_supp.2 hqn)

/-- The weight of a support. -/
def weight [Fintype κ] [DecidableEq κ] (p : κ → ℕ) (G : Finset ℕ) (T : Finset κ) : ℚ :=
  ∑ m ∈ G with supp p m = T, (1 / m : ℚ)

theorem weight_nonneg [Fintype κ] [DecidableEq κ]
    (p : κ → ℕ) (G : Finset ℕ) (T : Finset κ) : 0 ≤ weight p G T :=
  sum_nonneg fun _ _ => by positivity

theorem weight_empty [Fintype κ] [DecidableEq κ]
    {p : κ → ℕ} {G : Finset ℕ} (h : Over p G) : weight p G ∅ = 0 := by
  unfold weight
  rw [filter_false_of_mem fun m hm => supp_nonempty h hm, sum_empty]

theorem sum_weight [Fintype κ] [DecidableEq κ] (p : κ → ℕ) (G : Finset ℕ) :
    ∑ T, weight p G T = ∑ m ∈ G, (1 / m : ℚ) := by
  unfold weight
  exact sum_fiberwise G (supp p) fun m => (1 / m : ℚ)

/-- The reciprocal as a multiplicative function. -/
noncomputable def recip : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by
    push_cast
    rw [mul_inv]

theorem weight_le_prod [Fintype κ] [DecidableEq κ]
    {p : κ → ℕ} (hinj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    {G : Finset ℕ} (h : Over p G) (T : Finset κ) :
    weight p G T ≤ ∏ k ∈ T, (1 / ((p k : ℚ) - 1)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = T.image p := ⟨_, rfl⟩
  have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := recip) (fun {q} hq => by
      change ‖((q : ℝ))⁻¹‖ < 1
      rw [norm_inv, Real.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)) s).2
  have hfil : {q ∈ s | q.Prime} = s := by
    refine filter_true_of_mem fun q hq => ?_
    rw [hs] at hq
    obtain ⟨k, -, rfl⟩ := mem_image.1 hq
    exact hp k
  rw [hfil, hs, prod_image fun a _ b _ hab => hinj hab] at hsum
  have hsum' := (hasSum_subtype_iff_indicator (f := fun n => recip n)
    (s := Nat.factoredNumbers (T.image p))).1 hsum
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ k ∈ T, p k := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact prod_pos fun k _ => (hp k).pos
  have hdvd : ∀ m ∈ {m ∈ G | supp p m = T}, Q ∣ m := by
    intro m hm
    rw [hQ, ← prod_image (f := fun q => q) fun a _ b _ hab => hinj hab]
    refine Finset.prod_primes_dvd m (fun q hq => ?_) fun q hq => ?_
    · obtain ⟨k, -, rfl⟩ := mem_image.1 hq
      exact (hp k).prime
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hq
      exact mem_supp.1 ((mem_filter.1 hm).2 ▸ hk)
  have hle := sum_le_hasSum ({m ∈ G | supp p m = T}.image fun m => m / Q) (fun n _ => by
    refine Set.indicator_nonneg (fun n _ => ?_) n
    change (0 : ℝ) ≤ ((n : ℝ))⁻¹
    positivity) hsum'
  rw [sum_image fun a ha b hb hab => by
    have h1 := Nat.div_mul_cancel (hdvd a ha)
    have h2 := Nat.div_mul_cancel (hdvd b hb)
    rw [← h1, ← h2]
    exact congrArg (· * Q) hab] at hle
  have hterm : ∀ m ∈ {m ∈ G | supp p m = T},
      (Nat.factoredNumbers (T.image p)).indicator (fun n => recip n) (m / Q) =
        (Q : ℝ) * (1 / m : ℝ) := by
    intro m hm
    obtain ⟨hmG, hmT⟩ := mem_filter.1 hm
    obtain ⟨c, hc⟩ := hdvd m hm
    have hm0 : 0 < m := by have := (h m hmG).1; omega
    have hc0 : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ hm0)
    have hmQ : m / Q = c := by rw [hc, Nat.mul_div_cancel_left _ hQ0]
    have hmem : c ∈ Nat.factoredNumbers (T.image p) := by
      refine ⟨hc0.ne', fun q hq => ?_⟩
      rw [Nat.mem_primeFactorsList hc0.ne'] at hq
      obtain ⟨k, rfl⟩ := (h m hmG).2 q hq.1 (hq.2.trans (hc ▸ dvd_mul_left c Q))
      exact mem_image_of_mem p (hmT ▸ mem_supp.2 (hq.2.trans (hc ▸ dvd_mul_left c Q)))
    rw [hmQ, Set.indicator_of_mem hmem]
    change ((c : ℝ))⁻¹ = _
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
    rw [hc]
    push_cast
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum] at hle
  have hprod : ∏ k ∈ T, (1 - recip (p k))⁻¹ =
      (Q : ℝ) * ∏ k ∈ T, (1 / ((p k : ℝ) - 1)) := by
    rw [hQ, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    change (1 - ((p k : ℝ))⁻¹)⁻¹ = _
    have h1 : (1 : ℝ) < p k := by exact_mod_cast (hp k).one_lt
    have h2 : (p k : ℝ) ≠ 0 := by linarith
    have h3 : (p k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hprod] at hle
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hres := le_of_mul_le_mul_left hle hQR
  have hcast : ((weight p G T : ℚ) : ℝ) ≤ ((∏ k ∈ T, (1 / ((p k : ℚ) - 1)) : ℚ) : ℝ) := by
    unfold weight
    push_cast
    exact hres
  exact_mod_cast hcast

/-- The weights are bounded by products. -/
theorem weight_le [Fintype κ] [DecidableEq κ]
    {p : κ → ℕ} (hinj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    {G : Finset ℕ} (h : Over p G) {x : κ → ℚ} (hx : ∀ k, 1 / ((p k : ℚ) - 1) ≤ x k)
    (T : Finset κ) : weight p G T ≤ ∏ k ∈ T, x k := by
  refine (weight_le_prod hinj hp h T).trans (prod_le_prod (fun k _ => ?_) fun k _ => hx k)
  have h1 : (1 : ℚ) < p k := by exact_mod_cast (hp k).one_lt
  exact one_div_nonneg.2 (by linarith)

/-- The sum of the reciprocals. -/
theorem sum_le [Fintype κ] {p : κ → ℕ} (hinj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    {G : Finset ℕ} (h : Over p G) {x : κ → ℚ} (hx : ∀ k, 1 / ((p k : ℚ) - 1) ≤ x k) :
    ∑ m ∈ G, (1 / m : ℚ) ≤ ∏ k, (1 + x k) - 1 := by
  classical
  rw [← sum_weight p G, prod_one_add, powerset_univ, ← add_sum_erase univ _ (mem_univ ∅),
    ← add_sum_erase univ (fun T : Finset κ => ∏ k ∈ T, x k) (mem_univ ∅), weight_empty h,
    prod_empty]
  have : ∑ T ∈ univ.erase ∅, weight p G T ≤ ∑ T ∈ univ.erase ∅, ∏ k ∈ T, x k :=
    sum_le_sum fun T _ => weight_le hinj hp h hx T
  linarith

/-- The sum over coprime pairs. -/
theorem two_mul_coprimeSum {G : Finset ℕ} (h : ∀ m ∈ G, 1 < m) :
    2 * coprimeSum G 2 = ∑ m ∈ G, ∑ n ∈ G, if m.Coprime n then (1 / m : ℚ) * (1 / n) else 0 := by
  induction G using Finset.induction_on with
  | empty => rw [coprimeSum_eq_zero (by simp), mul_zero, sum_empty]
  | insert a G ha ih =>
    have ha1 := h a (mem_insert_self _ _)
    have hself : ¬ a.Coprime a := fun hc => by
      rw [Nat.coprime_self] at hc
      omega
    have e1 : ∑ n ∈ coprimeTo G a, (1 / n : ℚ) = ∑ n ∈ G, if a.Coprime n then (1 / n : ℚ) else 0 :=
      sum_filter _ _
    rw [coprimeSum_insert ha, coprimeSum_one, mul_add, ih fun m hm => h m (mem_insert_of_mem hm),
      e1, sum_insert ha, sum_insert ha, if_neg hself, zero_add]
    have e2 : ∀ m ∈ G, (∑ n ∈ insert a G, if m.Coprime n then (1 / m : ℚ) * (1 / n) else 0) =
        (if a.Coprime m then (1 / a : ℚ) * (1 / m) else 0) +
          ∑ n ∈ G, if m.Coprime n then (1 / m : ℚ) * (1 / n) else 0 := by
      intro m _
      rw [sum_insert ha]
      congr 1
      by_cases hc : m.Coprime a
      · rw [if_pos hc, if_pos hc.symm, mul_comm]
      · rw [if_neg hc, if_neg fun h => hc h.symm]
    rw [sum_congr rfl e2, sum_add_distrib]
    have e3 : (1 / a : ℚ) * ∑ n ∈ G, (if a.Coprime n then (1 / n : ℚ) else 0) =
        ∑ n ∈ G, if a.Coprime n then (1 / a : ℚ) * (1 / n) else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      split_ifs
      · rfl
      · rw [mul_zero]
    rw [← e3]
    ring

/-- The sum over coprime pairs, in terms of the weights. -/
theorem pairs_weight [Fintype κ] [DecidableEq κ]
    {p : κ → ℕ} (hp : ∀ k, (p k).Prime) {G H : Finset ℕ} (h : Over p G) :
    (∑ m ∈ G, ∑ n ∈ H, if m.Coprime n then (1 / m : ℚ) * (1 / n) else 0) =
      ∑ S, ∑ T, if Disjoint S T then weight p G S * weight p H T else 0 := by
  have e1 : ∀ m ∈ G, (∑ n ∈ H, if m.Coprime n then (1 / m : ℚ) * (1 / n) else 0) =
      (1 / m : ℚ) * ∑ T, if Disjoint (supp p m) T then weight p H T else 0 := by
    intro m hm
    rw [← sum_fiberwise H (supp p), mul_sum]
    refine sum_congr rfl fun T _ => ?_
    unfold weight
    split_ifs with hd
    · rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [if_pos]
      rw [coprime_iff_disjoint hp h hm, (mem_filter.1 hn).2]
      exact hd
    · rw [mul_zero]
      refine sum_eq_zero fun n hn => if_neg ?_
      rw [coprime_iff_disjoint hp h hm, (mem_filter.1 hn).2]
      exact hd
  rw [sum_congr rfl e1, ← sum_fiberwise G (supp p)]
  refine sum_congr rfl fun S _ => ?_
  have e2 : ∀ m ∈ {m ∈ G | supp p m = S},
      (1 / m : ℚ) * (∑ T, if Disjoint (supp p m) T then weight p H T else 0) =
        (1 / m : ℚ) * ∑ T, if Disjoint S T then weight p H T else 0 := by
    intro m hm
    rw [(mem_filter.1 hm).2]
  rw [sum_congr rfl e2, ← sum_mul, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  unfold weight
  split_ifs
  · rfl
  · rw [mul_zero]

end CoprimeDensity
