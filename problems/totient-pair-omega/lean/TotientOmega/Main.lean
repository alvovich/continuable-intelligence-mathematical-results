import TotientOmega.Statement

/-!
# Proof of the effective bound (Theorems 1 and 2 of the note)

Theorem 2 (`omega_bound_general`): if `φ n = φ (n + 1)`, `n ≥ 1` and `m = ω n + ω (n + 1)`, then
for every `c ≥ 2 m`, `n ≤ 2 * g c (m - 1)` where `g c 0 = 2`, `g c (j + 1) = c * g c j ^ 2`;
closed form `c * g c j = (2 c) ^ (2 ^ j)` (Lemma 9). Hence `m * n ≤ (4 m) ^ (2 ^ (m - 1))`
(`omega_closed`), and `main : Statement` (Theorem 1) adds the case `n = 0`.

Additional theorems: for every `M` every solution with `ω n + ω (n + 1) ≤ M` satisfies
`n ≤ 2 * g (2 * M) (M - 1)` (`bounded_omega_le`), so these solutions form a finite set
(`finite_bounded_omega`), and Erdős Problem 1003 is equivalent to the unboundedness of
`ω n + ω (n + 1)` on its solutions (`erdos1003_iff_omegaUnbounded`). The finiteness and the
equivalence were proved before, in prose: Theorem 4 of the erdosproblemaday report on Erdős Problem
1003 (dated 2026-07-28) proves finiteness for every fixed bound on `ω`, qualitatively and
ineffectively; the bound here is explicit.

Lemma 5 (`coprime_totient_ratio_eq`): coprime `u, v ≥ 1` with `v φ(u) = u φ(v)` are both `1`.
-/

set_option autoImplicit false

namespace TotientOmega

open Nat Finset
open scoped ArithmeticFunction.omega

/-! ## Lemma 5 -/

theorem coprime_totient_ratio_eq {u v : ℕ} (h : Nat.Coprime u v) (hu : 0 < u) (hv : 0 < v)
    (heq : v * φ u = u * φ v) : u = 1 ∧ v = 1 := by
  have hu1 : u ∣ φ u := by
    have : u ∣ v * φ u := heq ▸ Dvd.intro (φ v) rfl
    exact h.dvd_of_dvd_mul_left this
  have hv1 : v ∣ φ v := by
    have : v ∣ u * φ v := heq.symm ▸ Dvd.intro (φ u) rfl
    exact h.symm.dvd_of_dvd_mul_left this
  have hu2 : u ≤ φ u := Nat.le_of_dvd (Nat.totient_pos.2 hu) hu1
  have hv2 : v ≤ φ v := Nat.le_of_dvd (Nat.totient_pos.2 hv) hv1
  constructor
  · by_contra hne
    have := Nat.totient_lt u (by omega)
    omega
  · by_contra hne
    have := Nat.totient_lt v (by omega)
    omega

/-! ## The recursion `g` -/

/-- `g c 0 = 2`, `g c (j + 1) = c * g c j ^ 2`. -/
def g (c : ℕ) : ℕ → ℕ
  | 0 => 2
  | j + 1 => c * g c j ^ 2

theorem g_closed (c j : ℕ) : c * g c j = (2 * c) ^ (2 ^ j) := by
  induction j with
  | zero => simp [g]; ring
  | succ j ih =>
    calc c * g c (j + 1) = (c * g c j) ^ 2 := by simp only [g]; ring
      _ = (2 * c) ^ (2 ^ (j + 1)) := by rw [ih, ← pow_mul, pow_succ]

theorem g_pos (c j : ℕ) (hc : 1 ≤ c) : 1 ≤ g c j := by
  induction j with
  | zero => simp [g]
  | succ j ih =>
    simp only [g]
    have : 1 ≤ g c j ^ 2 := Nat.one_le_pow _ _ ih
    nlinarith

theorem g_le_succ (c j : ℕ) (hc : 1 ≤ c) : g c j ≤ g c (j + 1) := by
  simp only [g]
  have h1 := g_pos c j hc
  nlinarith [sq_nonneg (g c j)]

theorem g_mono (c : ℕ) (hc : 1 ≤ c) : Monotone (g c) :=
  monotone_nat_of_le_succ (fun j => g_le_succ c j hc)

/-! ## Lemma 6: Weierstrass product inequality -/

/-- Lemma 6, over any linearly ordered field `K` (used below with `K = ℚ`). -/
theorem one_sub_prod_le_sum {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (x : ι → K)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - x i) ∧ ∏ i ∈ s, (1 - x i) ≤ 1 ∧
      1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    obtain ⟨p0, p1, p2⟩ := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    have xa0 := h0 a (mem_insert_self a s)
    have xa1 := h1 a (mem_insert_self a s)
    refine ⟨mul_nonneg (by linarith) p0, ?_, ?_⟩
    · nlinarith
    · nlinarith

/-! ## Lemma 7: the key gap -/

/-- `(φ a : ℚ) = a * ∏ (1 - 1/p)` for `a` the product of a finset of primes. -/
theorem totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (φ (∏ p ∈ s, p) : ℚ) = (∏ p ∈ s, (p : ℚ)) * ∏ p ∈ s, (1 - (p : ℚ)⁻¹) := by
  rw [totient_eq_mul_prod_factors, Nat.primeFactors_prod hs]
  push_cast
  ring

/-- Key gap. If `A` is a part of the prime support `S` of `n (n + 1)` with `∏ A ≥ 2` and every
prime of `S \ A` exceeds `c * ∏ A` with `c ≥ 2 m`, then `n ≤ 2 * ∏ A`. -/
theorem key_gap (n c : ℕ) (hn : 0 < n) (h : φ n = φ (n + 1)) (A : Finset ℕ)
    (hA : A ⊆ n.primeFactors ∪ (n + 1).primeFactors) (hA2 : 2 ≤ ∏ p ∈ A, p)
    (hc : 2 * (n.primeFactors.card + (n + 1).primeFactors.card) ≤ c)
    (hgood : ∀ p ∈ (n.primeFactors ∪ (n + 1).primeFactors) \ A, c * ∏ q ∈ A, q < p) :
    n ≤ 2 * ∏ p ∈ A, p := by
  classical
  set P := n.primeFactors with hP
  set Q := (n + 1).primeFactors with hQ
  set m := P.card + Q.card with hm
  have hPQ : Disjoint P Q :=
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right n)).disjoint_primeFactors
  have hPpr : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hQpr : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  -- the four pieces
  set PA := P.filter (· ∈ A) with hPA
  set PT := P.filter (· ∉ A) with hPT
  set QA := Q.filter (· ∈ A) with hQA
  set QT := Q.filter (· ∉ A) with hQT
  set f : ℕ → ℚ := fun p => 1 - (p : ℚ)⁻¹ with hf
  set α := ∏ p ∈ PA, f p with hα
  set β := ∏ p ∈ QA, f p with hβ
  set τ := ∏ p ∈ PT, f p
  set σ := ∏ p ∈ QT, f p
  set a := ∏ p ∈ PA, p with ha
  set b := ∏ p ∈ QA, p with hb
  -- the equation n α τ = (n + 1) β σ
  have hE : (n : ℚ) * (α * τ) = ((n : ℚ) + 1) * (β * σ) := by
    have h1 : (φ n : ℚ) = (φ (n + 1) : ℚ) := by exact_mod_cast h
    rw [totient_eq_mul_prod_factors, totient_eq_mul_prod_factors] at h1
    rw [← prod_filter_mul_prod_filter_not P (· ∈ A),
      ← prod_filter_mul_prod_filter_not Q (· ∈ A)] at h1
    push_cast at h1
    exact h1
  -- bounds on the four products
  have hx0 : ∀ p ∈ P ∪ Q, (0 : ℚ) ≤ (p : ℚ)⁻¹ := fun p _ => by positivity
  have hx1 : ∀ p ∈ P ∪ Q, (p : ℚ)⁻¹ ≤ 1 := by
    intro p hp
    have hp' : p.Prime := by
      rcases mem_union.1 hp with h | h
      · exact hPpr p h
      · exact hQpr p h
    have : (1 : ℚ) ≤ p := by exact_mod_cast hp'.one_lt.le
    exact inv_le_one_of_one_le₀ this
  have bnd : ∀ s ⊆ P ∪ Q, 0 ≤ ∏ p ∈ s, f p ∧ ∏ p ∈ s, f p ≤ 1 ∧
      1 - ∏ p ∈ s, f p ≤ ∑ p ∈ s, (p : ℚ)⁻¹ := fun s hs =>
    one_sub_prod_le_sum s (fun p => (p : ℚ)⁻¹) (fun p hp => hx0 p (hs hp))
      (fun p hp => hx1 p (hs hp))
  have sPA : PA ⊆ P ∪ Q := (filter_subset _ _).trans subset_union_left
  have sPT : PT ⊆ P ∪ Q := (filter_subset _ _).trans subset_union_left
  have sQA : QA ⊆ P ∪ Q := (filter_subset _ _).trans subset_union_right
  have sQT : QT ⊆ P ∪ Q := (filter_subset _ _).trans subset_union_right
  obtain ⟨α0, α1, -⟩ := bnd PA sPA
  obtain ⟨β0, β1, -⟩ := bnd QA sQA
  obtain ⟨τ0, τ1, τ2⟩ := bnd PT sPT
  obtain ⟨σ0, σ1, σ2⟩ := bnd QT sQT
  -- Pr = a b
  set Pr := ∏ p ∈ A, p with hPr
  have hAeq : A = PA ∪ QA := by
    ext x
    simp only [hPA, hQA, mem_union, mem_filter]
    constructor
    · intro hx
      rcases mem_union.1 (hA hx) with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hx⟩
    · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
  have hdisjA : Disjoint PA QA :=
    disjoint_filter_filter hPQ
  have hPrab : Pr = a * b := by
    rw [hPr, hAeq, prod_union hdisjA]
  have ha0 : 0 < a := prod_pos fun p hp => (hPpr p (mem_filter.1 hp).1).pos
  have hb0 : 0 < b := prod_pos fun p hp => (hQpr p (mem_filter.1 hp).1).pos
  have hPrpos : 0 < Pr := by rw [hPrab]; exact Nat.mul_pos ha0 hb0
  -- Lemma 5: the determinant D = b φ a - a φ b is a nonzero integer
  have hcop : Nat.Coprime a b := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hp' := hPpr p (mem_filter.1 hp).1
    have hq' := hQpr q (mem_filter.1 hq).1
    refine (Nat.coprime_primes hp' hq').2 ?_
    rintro rfl
    exact Finset.disjoint_left.1 hPQ (mem_filter.1 hp).1 (mem_filter.1 hq).1
  have hD : b * φ a ≠ a * φ b := by
    intro heq
    obtain ⟨h1, h2⟩ := coprime_totient_ratio_eq hcop ha0 hb0 heq
    rw [hPrab, h1, h2] at hA2
    omega
  have hDZ : ((b : ℤ) * φ a - a * φ b) ≠ 0 := by
    intro h0
    apply hD
    have : ((b * φ a : ℕ) : ℤ) = ((a * φ b : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hDcases : (1 : ℤ) ≤ (b : ℤ) * φ a - a * φ b ∨ (b : ℤ) * φ a - a * φ b ≤ -1 := by omega
  have hφa : (φ a : ℚ) = (a : ℚ) * α := by
    rw [totient_prod_primes PA (fun p hp => hPpr p (mem_filter.1 hp).1), ha, Nat.cast_prod, hα]
  have hφb : (φ b : ℚ) = (b : ℚ) * β := by
    rw [totient_prod_primes QA (fun p hp => hQpr p (mem_filter.1 hp).1), hb, Nat.cast_prod, hβ]
  have hDQ : ((Pr : ℕ) : ℚ) * (α - β) = (b : ℚ) * φ a - a * φ b := by
    rw [hPrab, hφa, hφb]; push_cast; ring
  -- m ≥ 1 and c ≥ 2
  have hAne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with h0 | h0
    · rw [hPr, h0, prod_empty] at hA2; omega
    · exact h0
  have hcardS : (P ∪ Q).card = m := card_union_of_disjoint hPQ
  have hm1 : 1 ≤ m := by
    rw [← hcardS]; exact card_pos.2 (hAne.mono hA)
  have hcpos : 0 < c := by omega
  -- the tail: (1 - τ) + (1 - σ) ≤ m δ, δ = 1 / (c Pr)
  set δ : ℚ := ((c * Pr : ℕ) : ℚ)⁻¹ with hδ
  have hcPr : (0 : ℚ) < ((c * Pr : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hcpos hPrpos
  have hδpos : 0 ≤ δ := by positivity
  have hδc : δ * ((c : ℚ) * (Pr : ℚ)) = 1 := by
    rw [hδ]; push_cast; field_simp
  have htail : ∀ p ∈ PT ∪ QT, (p : ℚ)⁻¹ ≤ δ := by
    intro p hp
    have hpS : p ∈ (P ∪ Q) \ A := by
      rcases mem_union.1 hp with h | h
      · exact mem_sdiff.2 ⟨mem_union_left _ (mem_filter.1 h).1, (mem_filter.1 h).2⟩
      · exact mem_sdiff.2 ⟨mem_union_right _ (mem_filter.1 h).1, (mem_filter.1 h).2⟩
    have hlt := hgood p hpS
    have : ((c * Pr : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast hlt.le
    exact inv_anti₀ hcPr this
  have hsPT : ∑ p ∈ PT, (p : ℚ)⁻¹ ≤ PT.card * δ := by
    have := sum_le_card_nsmul PT (fun p => (p : ℚ)⁻¹) δ
      (fun p hp => htail p (mem_union_left _ hp))
    simpa [nsmul_eq_mul] using this
  have hsQT : ∑ p ∈ QT, (p : ℚ)⁻¹ ≤ QT.card * δ := by
    have := sum_le_card_nsmul QT (fun p => (p : ℚ)⁻¹) δ
      (fun p hp => htail p (mem_union_right _ hp))
    simpa [nsmul_eq_mul] using this
  have hcardT : PT.card + QT.card ≤ m := by
    have h1 : PT.card ≤ P.card := card_le_card (filter_subset _ _)
    have h2 : QT.card ≤ Q.card := card_le_card (filter_subset _ _)
    omega
  have hcardTQ : ((PT.card : ℚ) + QT.card) ≤ m := by exact_mod_cast hcardT
  have hT : (1 - τ) + (1 - σ) ≤ (m : ℚ) * δ := by
    have h3 : ((PT.card : ℚ) + QT.card) * δ ≤ (m : ℚ) * δ :=
      mul_le_mul_of_nonneg_right hcardTQ hδpos
    linarith
  have hcm : (2 * m : ℚ) ≤ c := by exact_mod_cast hc
  have hPrQ : (0 : ℚ) < (Pr : ℚ) := by exact_mod_cast hPrpos
  have hPrT : (Pr : ℚ) * ((1 - τ) + (1 - σ)) ≤ 1 / 2 := by
    have h1 : (Pr : ℚ) * ((1 - τ) + (1 - σ)) ≤ (Pr : ℚ) * ((m : ℚ) * δ) :=
      mul_le_mul_of_nonneg_left hT hPrQ.le
    have h2 : 2 * ((Pr : ℚ) * ((m : ℚ) * δ)) ≤ 1 := by
      have : 0 ≤ (Pr : ℚ) * δ := mul_nonneg hPrQ.le hδpos
      nlinarith
    linarith
  -- closing
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  set E := α * τ - β * σ with hEdef
  have hnE : (n : ℚ) * E = β * σ := by rw [hEdef]; linarith
  have hβσ0 : 0 ≤ β * σ := mul_nonneg β0 σ0
  have hβσ1 : β * σ ≤ 1 := mul_le_one₀ β1 σ0 σ1
  have hE0 : 0 ≤ E := by
    by_contra hneg
    have hneg' : E < 0 := lt_of_not_ge hneg
    have : (n : ℚ) * E < 0 := mul_neg_of_pos_of_neg hnQ hneg'
    linarith
  have hsplit : E - (α - β) = -(α * (1 - τ)) + β * (1 - σ) := by rw [hEdef]; ring
  have k1 : α * (1 - τ) ≤ 1 - τ := mul_le_of_le_one_left (by linarith) α1
  have k2 : 0 ≤ α * (1 - τ) := mul_nonneg α0 (by linarith)
  have k3 : β * (1 - σ) ≤ 1 - σ := mul_le_of_le_one_left (by linarith) β1
  have k4 : 0 ≤ β * (1 - σ) := mul_nonneg β0 (by linarith)
  have e1 : (Pr : ℚ) * E = (Pr : ℚ) * (α - β) + (Pr : ℚ) * (E - (α - β)) := by ring
  have e3 : (Pr : ℚ) * (-((1 - τ) + (1 - σ))) = -((Pr : ℚ) * ((1 - τ) + (1 - σ))) := by ring
  have hPrE0 : 0 ≤ (Pr : ℚ) * E := mul_nonneg hPrQ.le hE0
  rcases hDcases with hpos | hneg
  · have hpos' : (1 : ℚ) ≤ (Pr : ℚ) * (α - β) := by
      rw [hDQ]; exact_mod_cast hpos
    have hlow : -((1 - τ) + (1 - σ)) ≤ E - (α - β) := by linarith
    have e2 := mul_le_mul_of_nonneg_left hlow hPrQ.le
    have hPrE : 1 / 2 ≤ (Pr : ℚ) * E := by linarith
    have hfin : (n : ℚ) * ((Pr : ℚ) * E) ≤ (Pr : ℚ) := by
      have : (n : ℚ) * ((Pr : ℚ) * E) = (Pr : ℚ) * (β * σ) := by rw [← hnE]; ring
      rw [this]; exact mul_le_of_le_one_right hPrQ.le hβσ1
    have h5 := mul_le_mul_of_nonneg_left hPrE hnQ.le
    have : (n : ℚ) ≤ 2 * (Pr : ℚ) := by linarith
    exact_mod_cast this
  · exfalso
    have hneg' : (Pr : ℚ) * (α - β) ≤ -1 := by
      rw [hDQ]; exact_mod_cast hneg
    have hup : E - (α - β) ≤ (1 - τ) + (1 - σ) := by linarith
    have e2 := mul_le_mul_of_nonneg_left hup hPrQ.le
    linarith

/-! ## Lemma 8: the greedy chain -/

/-- Greedy chain: after `j` steps there is `A ⊆ S` containing `2` with `∏ A ≤ g c j` which has at
least `j + 1` elements or is already good (every prime of `S \ A` exceeds `c * ∏ A`). -/
theorem chain (S : Finset ℕ) (c : ℕ) (hc : 1 ≤ c) (h2 : 2 ∈ S) (j : ℕ) :
    ∃ A ⊆ S, 2 ∈ A ∧ ∏ p ∈ A, p ≤ g c j ∧
      (j + 1 ≤ A.card ∨ ∀ p ∈ S \ A, c * ∏ q ∈ A, q < p) := by
  induction j with
  | zero =>
    refine ⟨{2}, singleton_subset_iff.2 h2, mem_singleton_self 2, by simp [g], Or.inl (by simp)⟩
  | succ j ih =>
    obtain ⟨A, hAS, h2A, hprod, hor⟩ := ih
    by_cases hgood : ∀ p ∈ S \ A, c * ∏ q ∈ A, q < p
    · exact ⟨A, hAS, h2A, hprod.trans (g_le_succ c j hc), Or.inr hgood⟩
    · simp only [not_forall, not_lt] at hgood
      obtain ⟨s, hs, hsle⟩ := hgood
      have hcard : j + 1 ≤ A.card :=
        hor.resolve_right (fun hall => absurd (hall s hs) (not_lt.2 hsle))
      have hsA : s ∉ A := (mem_sdiff.1 hs).2
      refine ⟨insert s A, insert_subset (mem_sdiff.1 hs).1 hAS, mem_insert_of_mem h2A, ?_,
        Or.inl ?_⟩
      · rw [prod_insert hsA]
        calc s * ∏ q ∈ A, q ≤ (c * ∏ q ∈ A, q) * ∏ q ∈ A, q := Nat.mul_le_mul_right _ hsle
          _ = c * (∏ q ∈ A, q) ^ 2 := by ring
          _ ≤ c * g c j ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod 2)
          _ = g c (j + 1) := rfl
      · rw [card_insert_of_notMem hsA]; omega

theorem exists_good (S : Finset ℕ) (c : ℕ) (hc : 1 ≤ c) (h2 : 2 ∈ S) :
    ∃ A ⊆ S, 2 ∈ A ∧ ∏ p ∈ A, p ≤ g c (S.card - 1) ∧ ∀ p ∈ S \ A, c * ∏ q ∈ A, q < p := by
  obtain ⟨A, hAS, h2A, hprod, hor⟩ := chain S c hc h2 (S.card - 1)
  refine ⟨A, hAS, h2A, hprod, ?_⟩
  rcases hor with hcard | hgood
  · have hS1 : 1 ≤ S.card := card_pos.2 ⟨2, h2⟩
    have hAS' : A = S := eq_of_subset_of_card_le hAS (by omega)
    subst hAS'
    simp
  · exact hgood

/-! ## Theorem 2 -/

theorem omega_eq_card (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

/-- Preamble of Section 2 of the note: for `n ≥ 1` the prime sets `P` of `n` and `Q` of `n + 1`
are disjoint, `m = ω n + ω (n + 1)` is the number of elements of `S = P ∪ Q`, `2 ∈ S`, and
`m ≥ 1`. -/
theorem prime_support (n : ℕ) (hn : 0 < n) :
    Disjoint n.primeFactors (n + 1).primeFactors ∧
      ω n + ω (n + 1) = (n.primeFactors ∪ (n + 1).primeFactors).card ∧
      2 ∈ n.primeFactors ∪ (n + 1).primeFactors ∧ 1 ≤ ω n + ω (n + 1) := by
  have hPQ : Disjoint n.primeFactors (n + 1).primeFactors :=
    (Nat.coprime_self_add_right.2 (Nat.coprime_one_right n)).disjoint_primeFactors
  have hcardS : ω n + ω (n + 1) = (n.primeFactors ∪ (n + 1).primeFactors).card := by
    rw [omega_eq_card, omega_eq_card, card_union_of_disjoint hPQ]
  have h2 : 2 ∈ n.primeFactors ∪ (n + 1).primeFactors := by
    rcases Nat.even_or_odd n with he | ho
    · exact mem_union_left _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two, he.two_dvd, hn.ne'⟩)
    · exact mem_union_right _
        (Nat.mem_primeFactors.2 ⟨Nat.prime_two, ho.add_one.two_dvd, by omega⟩)
  refine ⟨hPQ, hcardS, h2, ?_⟩
  rw [hcardS]
  exact card_pos.2 ⟨2, h2⟩

/-- Theorem 2: for `n ≥ 1` a solution and every `c ≥ 2 m`, `n ≤ 2 * g c (m - 1)`,
`m = ω n + ω (n + 1)`. -/
theorem omega_bound_general (n c : ℕ) (hn : 0 < n) (h : φ n = φ (n + 1))
    (hc : 2 * (ω n + ω (n + 1)) ≤ c) :
    n ≤ 2 * g c (ω n + ω (n + 1) - 1) := by
  obtain ⟨-, hcardS', h2, -⟩ := prime_support n hn
  rw [omega_eq_card, omega_eq_card] at hc ⊢ hcardS'
  have hcardS : (n.primeFactors ∪ (n + 1).primeFactors).card =
      n.primeFactors.card + (n + 1).primeFactors.card := hcardS'.symm
  have hc1 : 1 ≤ c := by
    have := card_pos.2 ⟨2, h2⟩
    omega
  obtain ⟨A, hAS, h2A, hprod, hgood⟩ := exists_good _ c hc1 h2
  have hA2 : 2 ≤ ∏ p ∈ A, p := by
    have hone : ∀ p ∈ A, 1 ≤ p := by
      intro p hp
      rcases mem_union.1 (hAS hp) with h' | h'
      · exact (Nat.prime_of_mem_primeFactors h').one_lt.le
      · exact (Nat.prime_of_mem_primeFactors h').one_lt.le
    exact single_le_prod' (f := fun p => p) hone h2A
  have hkey := key_gap n c hn h A hAS hA2 hc hgood
  rw [hcardS] at hprod
  omega

/-- The instance `c = 4 m (m + 1)` of Theorem 2, `m = ω n + ω (n + 1)`. -/
theorem omega_bound (n : ℕ) (hn : 0 < n) (h : φ n = φ (n + 1)) :
    n ≤ 2 * g (4 * (ω n + ω (n + 1)) * (ω n + ω (n + 1) + 1)) (ω n + ω (n + 1) - 1) :=
  omega_bound_general n _ hn h (by nlinarith)

/-- Theorem 1 for `n ≥ 1` (the case `c = 2 m` of Theorem 2 with Lemma 9):
`m * n ≤ (4 m) ^ (2 ^ (m - 1))`, `m = ω n + ω (n + 1)`. -/
theorem omega_closed (n : ℕ) (hn : 0 < n) (h : φ n = φ (n + 1)) :
    (ω n + ω (n + 1)) * n ≤ (4 * (ω n + ω (n + 1))) ^ (2 ^ (ω n + ω (n + 1) - 1)) := by
  set m := ω n + ω (n + 1) with hm
  have h1 := omega_bound_general n (2 * m) hn h le_rfl
  have h2 := g_closed (2 * m) (m - 1)
  calc m * n ≤ m * (2 * g (2 * m) (m - 1)) := Nat.mul_le_mul_left _ h1
    _ = 2 * m * g (2 * m) (m - 1) := by ring
    _ = (2 * (2 * m)) ^ (2 ^ (m - 1)) := h2
    _ = (4 * m) ^ (2 ^ (m - 1)) := by ring

/-- Satisfiability witness for the hypotheses of Theorem 2: `n = 1` (`φ 1 = φ 2 = 1`). -/
theorem witness_one : 0 < 1 ∧ φ 1 = φ (1 + 1) := ⟨Nat.one_pos, by simp [Nat.totient_two]⟩

/-- Corollary 3, first sentence: for every `M`, every solution `n` of `φ n = φ (n + 1)` with
`ω n + ω (n + 1) ≤ M` satisfies `n ≤ 2 * g (2 * M) (M - 1)`. -/
theorem bounded_omega_le (M n : ℕ) (h : φ n = φ (n + 1)) (hM : ω n + ω (n + 1) ≤ M) :
    n ≤ 2 * g (2 * M) (M - 1) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp at h
    · exact hpos
  have h1 := omega_bound_general n (2 * M) hn h (by omega)
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    have : ω n + ω (n + 1) = 0 := by omega
    rw [this] at h1
    exact h1
  · exact h1.trans (Nat.mul_le_mul_left _ (g_mono (2 * M) (by omega) (by omega)))

/-- The hypotheses of `bounded_omega_le` have the model `n = 1`, `M = ω 1 + ω 2`. -/
theorem bounded_omega_le_witness :
    ∃ M n : ℕ, ∃ _ : φ n = φ (n + 1), ∃ _ : ω n + ω (n + 1) ≤ M, True :=
  ⟨ω 1 + ω (1 + 1), 1, by simp [Nat.totient_two], le_rfl, trivial⟩

/-- Corollary 3, second sentence: for every `M`, the solutions of `φ n = φ (n + 1)` with
`ω n + ω (n + 1) ≤ M` form a finite set; it lies in `[0, 2 * g (2 * M) (M - 1)]` by
`bounded_omega_le`. The finiteness (with `max (ω n) (ω (n + 1)) ≤ K` in place of the sum) is
Theorem 4 of the erdosproblemaday report on Erdős Problem 1003 (dated 2026-07-28), proved there
qualitatively and ineffectively. -/
theorem finite_bounded_omega (M : ℕ) :
    Set.Finite {n : ℕ | φ n = φ (n + 1) ∧ ω n + ω (n + 1) ≤ M} :=
  (Set.finite_Iic (2 * g (2 * M) (M - 1))).subset fun n hn => bounded_omega_le M n hn.1 hn.2

/-- The solution set is finite iff `ω n + ω (n + 1)` is bounded on it. The nontrivial arrow is
`finite_bounded_omega`; in substance both arrows are in Theorem 4 of the erdosproblemaday report on
Erdős Problem 1003 (dated 2026-07-28) and the sentence after it. -/
theorem finite_iff_bounded_omega :
    Set.Finite {n : ℕ | φ n = φ (n + 1)} ↔
      ∃ M, ∀ n, φ n = φ (n + 1) → ω n + ω (n + 1) ≤ M := by
  constructor
  · intro hfin
    obtain ⟨M, hM⟩ := (hfin.image (fun n => ω n + ω (n + 1))).bddAbove
    exact ⟨M, fun n hn => hM ⟨n, hn, rfl⟩⟩
  · rintro ⟨M, hM⟩
    exact (finite_bounded_omega M).subset fun n hn => ⟨hn, hM n hn⟩

/-! ## The statement -/

/-- The effective bound: every solution `n` of `φ n = φ (n + 1)` satisfies
`m * n ≤ (4 * m) ^ (2 ^ (m - 1))` with `m = ω n + ω (n + 1)`. -/
theorem main : Statement := by
  intro n h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact omega_closed n hn h

/-! ## The equivalent form of Erdős Problem 1003 (additional theorem) -/

/-- Erdős Problem 1003 as stated in formal-conjectures (`erdos_1003`, commit 8f228f29). -/
def erdos1003 : Prop := Set.Infinite {n | φ n = φ (n + 1)}

/-- `ω n + ω (n + 1)` is unbounded on the solutions of `φ n = φ (n + 1)`. -/
def OmegaUnbounded : Prop := ∀ M : ℕ, ∃ n : ℕ, φ n = φ (n + 1) ∧ M < ω n + ω (n + 1)

/-- Erdős Problem 1003 holds if and only if `ω n + ω (n + 1)` is unbounded on its solutions.
Proved before in prose (Theorem 4 of the erdosproblemaday report on Erdős Problem 1003, dated
2026-07-28, and the sentence after it); here it follows from the explicit bound. -/
theorem erdos1003_iff_omegaUnbounded : erdos1003 ↔ OmegaUnbounded := by
  unfold erdos1003 OmegaUnbounded
  rw [Set.Infinite, finite_iff_bounded_omega]
  simp only [not_exists, not_forall, not_le, exists_prop]

/-! ## Satisfiability witnesses of the additional theorems -/

/-- The hypotheses of `coprime_totient_ratio_eq` have the model `u = v = 1`. -/
theorem coprime_totient_ratio_eq_witness :
    ∃ u v : ℕ, ∃ _ : Nat.Coprime u v, ∃ _ : 0 < u, ∃ _ : 0 < v, ∃ _ : v * φ u = u * φ v, True :=
  ⟨1, 1, Nat.coprime_one_left 1, Nat.one_pos, Nat.one_pos, rfl, trivial⟩

/-- The hypotheses of `omega_closed` have the model `n = 1` (`φ 1 = φ 2 = 1`). -/
theorem omega_closed_witness : ∃ n : ℕ, ∃ _ : 0 < n, ∃ _ : φ n = φ (n + 1), True :=
  ⟨1, Nat.one_pos, by simp [Nat.totient_two], trivial⟩

end TotientOmega
