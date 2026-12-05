import SubdividedTrees.Sanity

/-!
# The coefficient of `e_(3, 2^t)`

For every expansion of the chromatic polynomial of `subdivided G r` in the products of elementary
symmetric polynomials, the coefficient of the partition `(3, 2^t)` (`t = |V| - 1`) is
`3 - ∑_{v ≠ r} 2^(deg v)`; it is negative when `G` has at least three vertices.
-/

set_option autoImplicit false

namespace SubdividedTrees

open Finset

/-- The parts of the partition `(3, 2^t)`. -/
def topParts (t : ℕ) : Multiset ℕ := 3 ::ₘ Multiset.replicate t 2

section Exact

variable {R : Type*} [CommRing R] [Algebra ℝ R]

omit [Algebra ℝ R] in
/-- The exact value of a product of elementary symmetric polynomials of degree `2 t + 3`. -/
theorem prod_eval_exact (η : R) (hη : η * η = 0) (t : ℕ) (s : Multiset ℕ) (hpos : ∀ k ∈ s, 0 < k)
    (hsum : s.sum = 2 * t + 3) :
    (s.map (eval η)).prod = (if s = topParts t then (1 : R) else 0) * ((-1) ^ t * (2 * η)) := by
  by_cases h : ∀ k ∈ s, k = 2 ∨ k = 3
  · obtain ⟨h1, h2⟩ := prod_eval η s h
    rw [hsum] at h2
    rcases Nat.lt_or_ge (s.count 3) 2 with hj | hj
    · have hj1 : s.count 3 = 1 := by omega
      have hi : s.count 2 = t := by omega
      have hs : s = topParts t := by
        ext k
        by_cases k2 : k = 2
        · subst k2
          simp [topParts, hi]
        · by_cases k3 : k = 3
          · subst k3
            simp [topParts, Multiset.count_replicate, hj1]
          · have h0 : s.count k = 0 := Multiset.count_eq_zero.2 fun hk => by
              rcases h k hk with h' | h'
              · exact k2 h'
              · exact k3 h'
            rw [h0, topParts, Multiset.count_cons, Multiset.count_replicate, if_neg (Ne.symm k2),
              if_neg k3]
      rw [if_pos hs, one_mul, h1, hj1, hi, pow_one]
    · have hs : s ≠ topParts t := by
        intro hs
        rw [hs, topParts, Multiset.count_cons, Multiset.count_replicate] at hj
        simp at hj
      rw [if_neg hs, zero_mul]
      obtain ⟨j, hj'⟩ : ∃ j, s.count 3 = j + 2 := ⟨s.count 3 - 2, by omega⟩
      rw [h1, hj', pow_add]
      linear_combination ((-1) ^ s.count 2 * (2 * η) ^ j * 4) * hη
  · push Not at h
    obtain ⟨k, hk, h2, h3⟩ := h
    have hs : s ≠ topParts t := by
      intro hs
      rw [hs, topParts] at hk
      rcases Multiset.mem_cons.1 hk with h' | h'
      · exact h3 h'
      · exact h2 (Multiset.eq_of_mem_replicate h')
    rw [if_neg hs, zero_mul]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨k, hk, ?_⟩)
    rw [eval, if_neg (hpos k hk).ne', if_neg h2, if_neg h3]

end Exact

variable {t : ℕ} {par : ℕ → ℕ}

/-- The coefficient of `(3, 2^t)` for a coded tree. -/
theorem coeff_coded (hpar : ∀ k, par k ≤ k) (N : ℕ) (hN : N = Fintype.card (Code t))
    (c : N.Partition → ℝ)
    (hX : chromatic (coded t par) N = ∑ μ, c μ • MvPolynomial.esymmPart (Fin N) ℝ μ)
    (μ : N.Partition) (hμ : μ.parts = topParts t) :
    c μ = 3 - 2 * ∑ w ∈ range (t + 1), (if w = 0 then 0 else (2 : ℝ) ^ children par t w) := by
  subst hN
  have hN : 3 ≤ Fintype.card (Code t) := by rw [card_code]; omega
  set η : DualNumber ℝ := DualNumber.eps with hηdef
  have hη : η * η = 0 := DualNumber.eps_mul_eps
  have h1 := aeval_chromatic (t := t) (par := par) hN hη hpar
  rw [hX, map_sum] at h1
  have h2 : ∀ ν : (Fintype.card (Code t)).Partition, MvPolynomial.aeval (val η)
      (c ν • MvPolynomial.esymmPart (Fin (Fintype.card (Code t))) ℝ ν) =
        algebraMap ℝ (DualNumber ℝ) (c ν * if ν.parts = topParts t then 1 else 0) *
          ((-1) ^ t * (2 * η)) := by
    intro ν
    have h := prod_eval_exact η hη t ν.parts (fun k hk => ν.parts_pos hk)
      (by rw [ν.parts_sum, card_code])
    have e := Multiset.map_congr
      (f := ⇑(MvPolynomial.aeval (val η)) ∘ MvPolynomial.esymm (Fin (Fintype.card (Code t))) ℝ)
      (g := eval η) (rfl : ν.parts = ν.parts) fun k _ => aeval_esymm hN hη k
    rw [map_smul, MvPolynomial.esymmPart, map_multiset_prod, Multiset.map_map, e, h,
      Algebra.smul_def, ← mul_assoc]
    congr 1
    split_ifs <;> simp
  have hsum : ∑ ν : (Fintype.card (Code t)).Partition,
      c ν * (if ν.parts = topParts t then 1 else 0) = c μ := by
    rw [Finset.sum_eq_single μ]
    · rw [if_pos hμ, mul_one]
    · intro ν _ hν
      rw [if_neg, mul_zero]
      intro h
      exact hν (Nat.Partition.ext (h.trans hμ.symm))
    · intro h
      exact absurd (mem_univ μ) h
  have h3 : ∑ ν : (Fintype.card (Code t)).Partition, MvPolynomial.aeval (val η)
      (c ν • MvPolynomial.esymmPart (Fin (Fintype.card (Code t))) ℝ ν) =
      algebraMap ℝ (DualNumber ℝ) (c μ) * ((-1) ^ t * (2 * η)) := by
    rw [← hsum, map_sum, sum_mul]
    exact sum_congr rfl fun ν _ => h2 ν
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
  have h5 : algebraMap ℝ (DualNumber ℝ) (c μ) * (2 * η) =
      2 * η * (3 - 2 * algebraMap ℝ (DualNumber ℝ) S) := by
    linear_combination ((-1) ^ t) * h1 - (algebraMap ℝ (DualNumber ℝ) (c μ) * (2 * η) -
      2 * η * (3 - 2 * algebraMap ℝ (DualNumber ℝ) S)) * hsign
  have h6 : algebraMap ℝ (DualNumber ℝ) (2 * c μ - 2 * (3 - 2 * S)) * η = 0 := by
    simp only [map_sub, map_mul, map_ofNat]
    linear_combination h5
  have h7 : 2 * c μ - 2 * (3 - 2 * S) = 0 := by
    have := congrArg TrivSqZeroExt.snd h6
    simpa [hηdef, TrivSqZeroExt.algebraMap_eq_inl] using this
  linarith

/-- The degree of a vertex of a tree in terms of a coded form. -/
theorem degree_code {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpar : ∀ k, par k ≤ k) (e : Fin (t + 1) ≃ V) (edge : Fin t ≃ G.edgeSet)
    (hedge : ∀ k : Fin t, (edge k : Sym2 V) = s(e k.succ, e ⟨par k, by have := hpar k; omega⟩))
    (w : Fin (t + 1)) :
    G.degree (e w) = #{k : Fin t | (w : ℕ) = k + 1 ∨ (w : ℕ) = par k} := by
  classical
  rw [← G.card_incidenceFinset_eq_degree]
  have h : G.incidenceFinset (e w) = ({k : Fin t | (w : ℕ) = k + 1 ∨ (w : ℕ) = par k} :
      Finset (Fin t)).map (edge.toEmbedding.trans (Function.Embedding.subtype _)) := by
    ext x
    rw [SimpleGraph.mem_incidenceFinset, mem_map]
    change x ∈ G.edgeSet ∧ e w ∈ x ↔ _
    constructor
    · rintro ⟨hx, hwx⟩
      have h1 : ((edge (edge.symm ⟨x, hx⟩)) : Sym2 V) = x := by rw [Equiv.apply_symm_apply]
      refine ⟨edge.symm ⟨x, hx⟩, ?_, h1⟩
      rw [← h1, hedge, Sym2.mem_iff] at hwx
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases hwx with h | h
      · left
        rw [e.injective h, Fin.val_succ]
      · right
        rw [e.injective h]
    · rintro ⟨k, hk, hkx⟩
      change ((edge k : G.edgeSet) : Sym2 V) = x at hkx
      subst hkx
      refine ⟨(edge k).2, ?_⟩
      rw [mem_filter] at hk
      rw [hedge, Sym2.mem_iff]
      rcases hk.2 with h | h
      · left
        exact congrArg e (Fin.ext (by rw [h, Fin.val_succ]))
      · right
        exact congrArg e (Fin.ext h)
  rw [h, card_map]

/-- A vertex other than the root has one parent and its children as neighbours. -/
theorem card_parent_children (hpar : ∀ k, par k ≤ k) (w : Fin (t + 1)) (hw : w ≠ 0) :
    #{k : Fin t | (w : ℕ) = k + 1 ∨ (w : ℕ) = par k} = 1 + children par t w := by
  have hw1 : 1 ≤ (w : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => hw (Fin.ext h)
  have h1 : #{k : Fin t | (w : ℕ) = k + 1 ∨ (w : ℕ) = par k} =
      #{k ∈ range t | (w : ℕ) = k + 1 ∨ (w : ℕ) = par k} := by
    refine Finset.card_bij (fun k _ => (k : ℕ)) (fun k hk => ?_) (fun a _ b _ h => Fin.ext h)
      (fun b hb => ?_)
    · rw [mem_filter] at hk ⊢
      exact ⟨mem_range.2 k.2, hk.2⟩
    · rw [mem_filter, mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by rw [mem_filter]; exact ⟨mem_univ _, hb.2⟩, rfl⟩
  have h2 : ({k ∈ range t | (w : ℕ) = k + 1 ∨ (w : ℕ) = par k} : Finset ℕ) =
      {k ∈ range t | (w : ℕ) = k + 1} ∪ {k ∈ range t | par k = w} := by
    ext k
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hk, h | h⟩
      · exact Or.inl ⟨hk, h⟩
      · exact Or.inr ⟨hk, h.symm⟩
    · rintro (⟨hk, h⟩ | ⟨hk, h⟩)
      · exact ⟨hk, Or.inl h⟩
      · exact ⟨hk, Or.inr h.symm⟩
  have h3 : Disjoint ({k ∈ range t | (w : ℕ) = k + 1} : Finset ℕ) {k ∈ range t | par k = w} := by
    rw [disjoint_filter]
    intro k _ h h'
    have := hpar k
    omega
  have h4 : ({k ∈ range t | (w : ℕ) = k + 1} : Finset ℕ) = {(w : ℕ) - 1} := by
    ext k
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      omega
    · intro h
      have := w.2
      omega
  rw [h1, h2, card_union_of_disjoint h3, h4, card_singleton, children]

/-- **The coefficient.** For every expansion `X = ∑ c_μ e_μ` of the chromatic polynomial of
`subdivided G r`, the coefficient of `(3, 2^(|V| - 1))` is `3 - ∑_{v ≠ r} 2^(deg v)`. -/
theorem coeff (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.Adj] (r : V) (hG : G.IsTree) (c : (Fintype.card (Vertex G)).Partition → ℝ)
    (hX : chromatic (subdivided G r) (Fintype.card (Vertex G)) =
      ∑ μ, c μ • MvPolynomial.esymmPart (Fin (Fintype.card (Vertex G))) ℝ μ)
    (μ : (Fintype.card (Vertex G)).Partition) (hμ : μ.parts = topParts (Fintype.card V - 1)) :
    c μ = 3 - ∑ v ∈ univ.filter (· ≠ r), (2 : ℝ) ^ G.degree v := by
  obtain ⟨t, par, hpar, e, edge, ht, he, hedge⟩ := exists_code hG r
  subst he
  have htv : Fintype.card V - 1 = t := by omega
  rw [htv] at hμ
  have hcong := chromatic_congr (rename e edge) (rename_adj hpar e edge hedge)
    (Fintype.card (Vertex G))
  rw [← hcong] at hX
  have h1 := coeff_coded hpar (Fintype.card (Vertex G))
    (Fintype.card_congr (rename e edge)).symm c hX μ hμ
  rw [h1]
  congr 1
  have h2 : ∑ v ∈ univ.filter (· ≠ e 0), (2 : ℝ) ^ G.degree v =
      ∑ w ∈ univ.filter (· ≠ (0 : Fin (t + 1))), (2 : ℝ) ^ G.degree (e w) := by
    refine Finset.sum_nbij' e.symm e (fun v hv => ?_) (fun w hw => ?_) (fun v _ => by simp)
      (fun w _ => by simp) (fun v _ => by rw [e.apply_symm_apply])
    · rw [mem_filter] at hv ⊢
      exact ⟨mem_univ _, fun h => hv.2 (by rw [← h, e.apply_symm_apply])⟩
    · rw [mem_filter] at hw ⊢
      exact ⟨mem_univ _, fun h => hw.2 (e.injective h)⟩
  have h3 : ∀ w ∈ univ.filter (· ≠ (0 : Fin (t + 1))), (2 : ℝ) ^ G.degree (e w) =
      2 * (2 : ℝ) ^ children par t w := by
    intro w hw
    rw [mem_filter] at hw
    rw [degree_code hpar e edge hedge, card_parent_children hpar w hw.2, pow_add, pow_one]
  rw [h2, sum_congr rfl h3, ← mul_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun w => if w = 0 then (0 : ℝ) else 2 ^ children par t w),
    sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w = 0
  · simp [hw]
  · rw [if_pos hw, if_neg fun h => hw (Fin.ext (by rw [h, Fin.val_zero]))]

/-- **The coefficient is negative** when `G` has at least three vertices. -/
theorem coeff_neg (V : Type) [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (r : V) (hG : G.IsTree) (hV : 3 ≤ Fintype.card V)
    (c : (Fintype.card (Vertex G)).Partition → ℝ)
    (hX : chromatic (subdivided G r) (Fintype.card (Vertex G)) =
      ∑ μ, c μ • MvPolynomial.esymmPart (Fin (Fintype.card (Vertex G))) ℝ μ)
    (μ : (Fintype.card (Vertex G)).Partition) (hμ : μ.parts = topParts (Fintype.card V - 1)) :
    c μ < 0 := by
  classical
  rw [coeff V G r hG c hX μ hμ]
  have h : ∀ v ∈ univ.filter (· ≠ r), (2 : ℝ) ≤ 2 ^ G.degree v := by
    intro v hv
    rw [mem_filter] at hv
    have hd : 0 < G.degree v := by
      rw [G.degree_pos_iff_exists_adj]
      obtain ⟨p⟩ := hG.1 v r
      cases p with
      | nil => exact absurd rfl hv.2
      | cons h _ => exact ⟨_, h⟩
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ G.degree v := pow_le_pow_right₀ one_le_two hd
  have h1 := sum_le_sum h
  have h2 : #(univ.filter (· ≠ r)) = Fintype.card V - 1 := by
    rw [Finset.filter_ne' univ r, card_erase_of_mem (mem_univ r), card_univ]
  rw [sum_const, h2, nsmul_eq_mul] at h1
  have h3 : (2 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ Fintype.card V - 1)
  nlinarith

/-- The partition `(3, 2^(|V| - 1))` of `2 |V| + 1`. -/
theorem exists_top (V : Type) [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree) :
    ∃ μ : (Fintype.card (Vertex G)).Partition, μ.parts = topParts (Fintype.card V - 1) := by
  obtain ⟨r⟩ := hG.1.nonempty
  have hc := (isTree_subdivided hG r).2
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
  refine ⟨⟨topParts (Fintype.card V - 1), fun {i} hi => ?_, ?_⟩, rfl⟩
  · rw [topParts] at hi
    rcases Multiset.mem_cons.1 hi with h | h
    · rw [h]
      norm_num
    · rw [Multiset.eq_of_mem_replicate h]
      norm_num
  · rw [topParts, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, hc]
    omega

end SubdividedTrees
