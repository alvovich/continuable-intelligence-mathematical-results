import SubdividedTrees.Statement
import SubdividedTrees.Weights

/-!
# Trees in coded form

A rooted tree with the vertices `0, …, t` is given by a function `par` with `par k ≤ k`: the vertex
`k + 1` is joined to `par k`, for `k < t`.
-/

set_option autoImplicit false

namespace SubdividedTrees

open Finset
open scoped Polynomial

/-- The vertices: the vertices `0, …, t` of the tree, its edges, and two leaves. -/
abbrev Code (t : ℕ) : Type := Fin (t + 1) ⊕ (Fin t ⊕ Fin 2)

/-- The edge `k` is joined to `k + 1` and to `par k`; the leaves are joined to `0`. -/
def codeLink (t : ℕ) (par : ℕ → ℕ) : Code t → Code t → Prop
  | Sum.inl w, Sum.inr (Sum.inl k) => (w : ℕ) = k + 1 ∨ (w : ℕ) = par k
  | Sum.inl w, Sum.inr (Sum.inr _) => (w : ℕ) = 0
  | _, _ => False

/-- The tree with all edges subdivided once and two leaves attached at the vertex `0`. -/
def coded (t : ℕ) (par : ℕ → ℕ) : SimpleGraph (Code t) := SimpleGraph.fromRel (codeLink t par)

variable {t : ℕ} {par : ℕ → ℕ}

/-- Proper colourings of the subdivided tree. -/
theorem proper_iff (hpar : ∀ k, par k ≤ k) {N : ℕ} (κ : Code t → Fin N) :
    (∀ u v, (coded t par).Adj u v → κ u ≠ κ v) ↔
      (∀ k : Fin t, κ (Sum.inr (Sum.inl k)) ≠ κ (Sum.inl k.succ) ∧
        κ (Sum.inr (Sum.inl k)) ≠ κ (Sum.inl ⟨par k, by have := hpar k; omega⟩)) ∧
      ∀ b : Fin 2, κ (Sum.inr (Sum.inr b)) ≠ κ (Sum.inl 0) := by
  constructor
  · intro h
    refine ⟨fun k => ⟨?_, ?_⟩, fun b => ?_⟩
    · refine (h _ _ ?_).symm
      rw [coded, SimpleGraph.fromRel_adj]
      exact ⟨by simp, Or.inl (Or.inl (by simp))⟩
    · refine (h _ _ ?_).symm
      rw [coded, SimpleGraph.fromRel_adj]
      exact ⟨by simp, Or.inl (Or.inr rfl)⟩
    · refine (h _ _ ?_).symm
      rw [coded, SimpleGraph.fromRel_adj]
      exact ⟨by simp, Or.inl (by simp [codeLink])⟩
  · rintro ⟨h1, h2⟩
    have key : ∀ u v, codeLink t par u v → κ u ≠ κ v := by
      rintro (w | x) (w' | (k | b)) hl
      · exact hl.elim
      · rcases hl with hl | hl
        · have e : w = k.succ := Fin.ext (by simpa using hl)
          rw [e]
          exact (h1 k).1.symm
        · have e : w = ⟨par k, by have := hpar k; omega⟩ := Fin.ext hl
          rw [e]
          exact (h1 k).2.symm
      · have e : w = 0 := Fin.ext hl
        rw [e]
        exact (h2 b).symm
      · exact hl.elim
      · exact hl.elim
      · exact hl.elim
    intro u v huv
    rw [coded, SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with h | h
    · exact key u v h
    · exact (key v u h).symm

/-- A sum of products over functions. -/
theorem sum_prod_fun {R : Type*} [CommRing R] {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (h : ι → α → R) : ∑ f : ι → α, ∏ i, h i (f i) = ∏ i, ∑ a, h i a := by
  have e := Finset.prod_univ_sum (fun _ : ι => (univ : Finset α)) h
  rw [Fintype.piFinset_univ] at e
  exact e.symm

section Evaluation

variable {R : Type*} [CommRing R] [Algebra ℝ R] {N : ℕ}

/-- The value of the chromatic symmetric polynomial. -/
theorem aeval_chromatic (hN : 3 ≤ N) {η : R} (hη : η * η = 0) (hpar : ∀ k, par k ≤ k) :
    MvPolynomial.aeval (val η) (chromatic (coded t par) N) =
      (-1) ^ t * (2 * η * (3 - 2 * accum par t (fun _ => 0) (fun _ => (1 : R)))) := by
  have h1 : MvPolynomial.aeval (val η) (chromatic (coded t par) N) =
      ∑ κ : Code t → Fin N, if (∀ k : Fin t,
        κ (Sum.inr (Sum.inl k)) ≠ κ (Sum.inl k.succ) ∧
        κ (Sum.inr (Sum.inl k)) ≠ κ (Sum.inl ⟨par k, by have := hpar k; omega⟩)) ∧
        (∀ b : Fin 2, κ (Sum.inr (Sum.inr b)) ≠ κ (Sum.inl 0)) then ∏ v, val η (κ v) else 0 := by
    classical
    rw [chromatic, map_sum, sum_filter]
    refine sum_congr (by ext; simp) fun κ _ => ?_
    simp only [map_prod, MvPolynomial.aeval_X]
    exact if_congr (proper_iff hpar κ) rfl rfl
  have h2 : total N η par hpar t (fun _ => 1) (fun _ => 0) (fun _ => 1) =
      (-1) ^ t * (2 * η * (3 - 2 * accum par t (fun _ => 0) (fun _ => (1 : R)))) := by
    rw [total_eq hN hη]
    simp
  rw [← h2, h1, ← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type, total]
  refine sum_congr (by ext; simp) fun a _ => ?_
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (b : Fin t → Fin N) (c : Fin 2 → Fin N),
      (if (∀ k : Fin t, b k ≠ a k.succ ∧ b k ≠ a ⟨par k, by have := hpar k; omega⟩) ∧
        (∀ j : Fin 2, c j ≠ a 0) then
        (∏ w, val η (a w)) * ((∏ k, val η (b k)) * ∏ j, val η (c j)) else 0) =
      (∏ w, val η (a w)) * ((∏ k : Fin t, if b k ≠ a k.succ ∧
        b k ≠ a ⟨par k, by have := hpar k; omega⟩ then val η (b k) else 0) *
        ∏ j : Fin 2, if c j ≠ a 0 then val η (c j) else 0) := by
    intro b c
    rw [prod_ite_zero, prod_ite_zero]
    by_cases hb : ∀ k ∈ (univ : Finset (Fin t)), b k ≠ a k.succ ∧
        b k ≠ a ⟨par k, by have := hpar k; omega⟩
    · by_cases hc : ∀ j ∈ (univ : Finset (Fin 2)), c j ≠ a 0
      · rw [if_pos hb, if_pos hc, if_pos ⟨fun k => hb k (mem_univ k), fun j => hc j (mem_univ j)⟩]
      · rw [if_neg hc, if_neg fun h => hc fun j _ => h.2 j, mul_zero, mul_zero]
    · rw [if_neg hb, if_neg fun h => hb fun k _ => h.1 k, zero_mul, mul_zero]
  have hcongr : ∀ (b : Fin t → Fin N) (c : Fin 2 → Fin N),
      (if (∀ k : Fin t, b k ≠ a k.succ ∧ b k ≠ a ⟨par k, by have := hpar k; omega⟩) ∧
        (∀ j : Fin 2, c j ≠ a 0) then
        ∏ v : Code t, val η ((Equiv.sumArrowEquivProdArrow _ _ _).symm
          (a, (Equiv.sumArrowEquivProdArrow _ _ _).symm (b, c)) v) else 0) =
      (∏ w, val η (a w)) * ((∏ k : Fin t, if b k ≠ a k.succ ∧
        b k ≠ a ⟨par k, by have := hpar k; omega⟩ then val η (b k) else 0) *
        ∏ j : Fin 2, if c j ≠ a 0 then val η (c j) else 0) := by
    intro b c
    rw [← hterm b c]
    refine if_congr Iff.rfl ?_ rfl
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    rfl
  refine (sum_congr rfl fun b _ => sum_congr rfl fun c _ => hcongr b c).trans ?_
  have hleaf : ∑ c : Fin N, (if c ≠ a 0 then val η c else 0) = -val η (a 0) := by
    have e : ∀ c : Fin N, (if c ≠ a 0 then val η c else 0) =
        val η c - if c = a 0 then val η (a 0) else 0 := by
      intro c
      by_cases h : c = a 0
      · rw [h]; simp
      · simp [h]
    rw [sum_congr rfl fun c _ => e c, sum_sub_distrib, sum_val hN, sum_ite_eq' univ (a 0),
      if_pos (mem_univ _), zero_sub]
  have hb : ∑ b : Fin t → Fin N, (∏ k : Fin t, if b k ≠ a k.succ ∧
      b k ≠ a ⟨par k, by have := hpar k; omega⟩ then val η (b k) else 0) =
      ∏ k : Fin t, both η (a k.succ) (a ⟨par k, by have := hpar k; omega⟩) :=
    sum_prod_fun fun (k : Fin t) (i : Fin N) => if i ≠ a k.succ ∧
      i ≠ a ⟨par k, by have := hpar k; omega⟩ then val η i else 0
  have hc : ∑ c : Fin 2 → Fin N, (∏ j : Fin 2, if c j ≠ a 0 then val η (c j) else 0) =
      val η (a 0) ^ 2 := by
    rw [sum_prod_fun fun (_ : Fin 2) (i : Fin N) => if i ≠ a 0 then val η i else 0,
      prod_congr rfl fun j _ => hleaf]
    simp
  have hweight : ∏ w : Fin (t + 1), weight η (fun _ => (1 : R)) (fun _ => 0) (fun _ => 1) w (a w) =
      (∏ w, val η (a w)) * val η (a 0) ^ 2 := by
    have hf : ∀ i : Fin N, factor η (0 : R) 1 i = 1 := fun i => by
      rw [factor]
      split_ifs <;> simp
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun w => val η (a w))]
    have e : ∀ w : Fin t, weight η (fun _ => (1 : R)) (fun _ => 0) (fun _ => 1)
        (w.succ : Fin (t + 1)) (a w.succ) = val η (a w.succ) := fun w => by
      simp [weight, hf]
    rw [prod_congr rfl fun w _ => e w]
    simp only [weight, Fin.val_zero, if_true, hf]
    ring
  rw [hweight]
  calc ∑ b : Fin t → Fin N, ∑ c : Fin 2 → Fin N, (∏ w, val η (a w)) * ((∏ k : Fin t,
        if b k ≠ a k.succ ∧ b k ≠ a ⟨par k, by have := hpar k; omega⟩ then val η (b k) else 0) *
        ∏ j : Fin 2, if c j ≠ a 0 then val η (c j) else 0)
      = (∏ w, val η (a w)) * ((∑ b : Fin t → Fin N, ∏ k : Fin t,
        if b k ≠ a k.succ ∧ b k ≠ a ⟨par k, by have := hpar k; omega⟩ then val η (b k) else 0) *
        ∑ c : Fin 2 → Fin N, ∏ j : Fin 2, if c j ≠ a 0 then val η (c j) else 0) := by
        rw [sum_mul_sum, mul_sum]
        exact sum_congr rfl fun b _ => by rw [mul_sum]
    _ = _ := by
        rw [hb, hc]
        ring

/-- The values of the elementary symmetric polynomials. -/
def eval (η : R) (k : ℕ) : R :=
  if k = 0 then 1 else if k = 2 then -1 else if k = 3 then 2 * η else 0

theorem aeval_esymm (hN : 3 ≤ N) {η : R} (hη : η * η = 0) (k : ℕ) :
    MvPolynomial.aeval (val η) (MvPolynomial.esymm (Fin N) ℝ k) = eval η k := by
  classical
  have h1 : MvPolynomial.aeval (val η) (MvPolynomial.esymm (Fin N) ℝ k) =
      ∑ s ∈ powersetCard k (univ : Finset (Fin N)), ∏ i ∈ s, val η i := by
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X]
  have h2 : ∏ i : Fin N, (1 + Polynomial.C (val η i) * Polynomial.X) =
      ∑ s ∈ (univ : Finset (Fin N)).powerset, Polynomial.C (∏ i ∈ s, val η i) *
        Polynomial.X ^ #s := by
    rw [prod_one_add]
    refine sum_congr rfl fun s _ => ?_
    rw [prod_mul_distrib, prod_const, map_prod]
  have h3 : ∏ i : Fin N, (1 + Polynomial.C (val η i) * Polynomial.X) =
      1 - Polynomial.X ^ 2 + Polynomial.C (2 * η) * Polynomial.X ^ 3 := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hrest : ∏ i : Fin M, (1 + Polynomial.C (val η i.succ.succ.succ) * Polynomial.X) = 1 := by
      refine prod_eq_one fun i _ => ?_
      rw [val_eq_zero η (by simp only [Fin.val_succ]; omega), map_zero, zero_mul, add_zero]
    have v0 : val η (0 : Fin (M + 3)) = -2 * η := by simp [val]
    have v1 : val η (Fin.succ (0 : Fin (M + 2))) = 1 + η := by simp [val]
    have v2 : val η (Fin.succ (Fin.succ (0 : Fin (M + 1)))) = -1 + η := by
      rw [val]
      simp only [Fin.val_succ, Fin.val_zero]
      norm_num
    have hη' : (Polynomial.C η : R[X]) * Polynomial.C η = 0 := by rw [← map_mul, hη, map_zero]
    rw [hrest, v0, v1, v2, mul_one]
    simp only [map_mul, map_add, map_neg, map_one, map_ofNat]
    linear_combination (-3 * Polynomial.X ^ 2 - 2 * Polynomial.C η * Polynomial.X ^ 3) * hη'
  have h4 : (∏ i : Fin N, (1 + Polynomial.C (val η i) * Polynomial.X)).coeff k =
      ∑ s ∈ powersetCard k (univ : Finset (Fin N)), ∏ i ∈ s, val η i := by
    rw [h2, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext s
    simp [mem_powersetCard, eq_comm]
  rw [h1, ← h4, h3]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, eval]
  by_cases k0 : k = 0
  · subst k0; norm_num
  · by_cases k2 : k = 2
    · subst k2; norm_num
    · by_cases k3 : k = 3
      · subst k3; norm_num
      · simp [k0, k2, k3]

omit [Algebra ℝ R] in
/-- Products over multisets of twos and threes. -/
theorem prod_eval (η : R) (s : Multiset ℕ) (hs : ∀ k ∈ s, k = 2 ∨ k = 3) :
    (s.map (eval η)).prod = (-1) ^ s.count 2 * (2 * η) ^ s.count 3 ∧
      s.sum = 2 * s.count 2 + 3 * s.count 3 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons k s ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => hs k (Multiset.mem_cons_of_mem hk)
    rcases hs k (Multiset.mem_cons_self k s) with rfl | rfl
    · rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, h1, h2,
        Multiset.count_cons_self, Multiset.count_cons_of_ne (by norm_num)]
      constructor
      · simp only [eval]
        norm_num
        ring
      · ring
    · rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, h1, h2,
        Multiset.count_cons_self, Multiset.count_cons_of_ne (by norm_num)]
      constructor
      · simp only [eval]
        norm_num
        ring
      · ring

/-- The value of a product of elementary symmetric polynomials of total degree `2 t + 3`. -/
theorem exists_delta (η : R) (hη : η * η = 0) (t : ℕ) (s : Multiset ℕ) (hpos : ∀ k ∈ s, 0 < k)
    (hsum : s.sum = 2 * t + 3) : ∃ δ : ℝ, 0 ≤ δ ∧
      (s.map (eval η)).prod = algebraMap ℝ R δ * ((-1) ^ t * (2 * η)) := by
  by_cases h : ∀ k ∈ s, k = 2 ∨ k = 3
  · obtain ⟨h1, h2⟩ := prod_eval η s h
    rw [hsum] at h2
    rcases Nat.lt_or_ge (s.count 3) 2 with hj | hj
    · have hj1 : s.count 3 = 1 := by omega
      have hi : s.count 2 = t := by omega
      refine ⟨1, zero_le_one, ?_⟩
      rw [h1, hj1, hi, pow_one, map_one, one_mul]
    · refine ⟨0, le_rfl, ?_⟩
      obtain ⟨j, hj'⟩ : ∃ j, s.count 3 = j + 2 := ⟨s.count 3 - 2, by omega⟩
      rw [h1, hj', map_zero, zero_mul, pow_add]
      linear_combination ((-1) ^ s.count 2 * (2 * η) ^ j * 4) * hη
  · push Not at h
    obtain ⟨k, hk, h2, h3⟩ := h
    refine ⟨0, le_rfl, ?_⟩
    rw [map_zero, zero_mul]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨k, hk, ?_⟩)
    rw [eval, if_neg (hpos k hk).ne', if_neg h2, if_neg h3]

end Evaluation

theorem card_code (t : ℕ) : Fintype.card (Code t) = 2 * t + 3 := by
  simp only [Code, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Trees in coded form are not e-positive. -/
theorem not_isEPositive_coded (hpar : ∀ k, par k ≤ k) (ht : 2 ≤ t) :
    ¬ IsEPositive (coded t par) := by
  rintro ⟨c, hc, hX⟩
  have hN : 3 ≤ Fintype.card (Code t) := by rw [card_code]; omega
  set η : DualNumber ℝ := DualNumber.eps with hηdef
  have hη : η * η = 0 := DualNumber.eps_mul_eps
  have h1 := aeval_chromatic (t := t) (par := par) hN hη hpar
  rw [hX, map_sum] at h1
  have h2 : ∀ μ : (Fintype.card (Code t)).Partition, ∃ δ : ℝ, 0 ≤ δ ∧
      MvPolynomial.aeval (val η) (MvPolynomial.esymmPart (Fin (Fintype.card (Code t))) ℝ μ) =
        algebraMap ℝ (DualNumber ℝ) δ * ((-1) ^ t * (2 * η)) := by
    intro μ
    obtain ⟨δ, hδ, h⟩ := exists_delta η hη t μ.parts (fun k hk => μ.parts_pos hk)
      (by rw [μ.parts_sum, card_code])
    refine ⟨δ, hδ, ?_⟩
    rw [← h, MvPolynomial.esymmPart, map_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun k _ => aeval_esymm hN hη k
  choose δ hδ hδeq using h2
  set C : ℝ := ∑ μ, c μ * δ μ with hC
  have hC0 : 0 ≤ C := sum_nonneg fun μ _ => mul_nonneg (hc μ) (hδ μ)
  have h3 : ∑ μ : (Fintype.card (Code t)).Partition, MvPolynomial.aeval (val η)
      (c μ • MvPolynomial.esymmPart (Fin (Fintype.card (Code t))) ℝ μ) =
      algebraMap ℝ (DualNumber ℝ) C * ((-1) ^ t * (2 * η)) := by
    rw [hC, map_sum, sum_mul]
    refine sum_congr rfl fun μ _ => ?_
    rw [map_smul, hδeq, Algebra.smul_def, map_mul, mul_assoc]
  set S : ℝ := ∑ w ∈ range (t + 1), (if w = 0 then 0 else (2 : ℝ) ^ children par t w) with hS
  have h4 : accum par t (fun _ => 0) (fun _ => (1 : DualNumber ℝ)) =
      algebraMap ℝ (DualNumber ℝ) S := by
    rw [accum, hS, map_sum]
    refine sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [map_zero, add_zero]
    · rw [zero_add, one_mul, map_pow, map_ofNat]
  rw [h3, h4] at h1
  have hsign : ((-1 : DualNumber ℝ) ^ t) * (-1) ^ t = 1 := by
    rw [← mul_pow]
    norm_num
  have h5 : algebraMap ℝ (DualNumber ℝ) C * (2 * η) =
      2 * η * (3 - 2 * algebraMap ℝ (DualNumber ℝ) S) := by
    linear_combination ((-1) ^ t) * h1 - (algebraMap ℝ (DualNumber ℝ) C * (2 * η) -
      2 * η * (3 - 2 * algebraMap ℝ (DualNumber ℝ) S)) * hsign
  have h6 : algebraMap ℝ (DualNumber ℝ) (2 * C - 2 * (3 - 2 * S)) * η = 0 := by
    simp only [map_sub, map_mul, map_ofNat]
    linear_combination h5
  have h7 : 2 * C - 2 * (3 - 2 * S) = 0 := by
    have := congrArg TrivSqZeroExt.snd h6
    simpa [hηdef, TrivSqZeroExt.algebraMap_eq_inl] using this
  have hSge : (2 : ℝ) ≤ S := by
    have h8 : ∀ w ∈ range (t + 1), (if w = 0 then (0 : ℝ) else 1) ≤
        if w = 0 then 0 else (2 : ℝ) ^ children par t w := by
      intro w _
      split_ifs
      · exact le_rfl
      · exact one_le_pow₀ one_le_two
    have h9 := sum_le_sum h8
    have h10 : ∑ w ∈ range (t + 1), (if w = 0 then (0 : ℝ) else 1) = t := by
      rw [sum_range_succ']
      simp
    rw [h10] at h9
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  linarith

end SubdividedTrees
