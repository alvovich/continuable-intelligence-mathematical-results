import EquiangularSeventh.Perron

/-!
# The maximal degree of the graph of negative pairs

* `perron_deg_le_31`: a `PerronCode` with `n ≥ 1129` has `Δ ≤ 31` (inequality (6) of
  arXiv:2606.29392v1 with `λ = (n + 6 - 2D)/7`, `D` the `x`-weighted mean degree; two polynomial
  certificates).
* `deg_le_nine`: `Q ⪰ 0`, `n ≥ 1129`, `Δ ≤ 31` give `Δ ≤ 9` (the quadratic form of `Q` at the test
  vector `3 e_u + 1_{N(u)}` at a vertex of maximal degree).
* `perron_rung_triangle_free`, `lines_rung_triangle_free`: assembly.
-/

namespace EquiangularSeventh.GramBridge

open Matrix Module Finset
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The polynomial certificate behind `Δ ≤ 31`. -/
theorem F_pos (a lam n : ℝ) (hn : 1129 ≤ n) (hlam : (n + 48) / 49 ≤ lam)
    (ha1 : n ≤ a) (ha2 : 58 + 7 * lam ≤ a) :
    n * lam * (49 * lam ^ 2 - 24 * (n + 48)) < a ^ 2 * (lam - 24) * (n + 48) := by
  have hl24 : 24 < lam := by linarith
  have hc : 0 ≤ (lam - 24) * (n + 48) := mul_nonneg (by linarith) (by linarith)
  by_cases hA : n ≤ 58 + 7 * lam
  · have hsq : (58 + 7 * lam) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) ha2 2
    have hid : (58 + 7 * lam) ^ 2 * (lam - 24) * (n + 48) -
        n * lam * (49 * lam ^ 2 - 24 * (n + 48)) =
        980 * (lam - 153) ^ 3 + 325920 * (lam - 153) ^ 2 + 28701580 * (lam - 153) + 263267904 +
        (58 - (n - 7 * lam)) * (28 * lam ^ 2 + 14972 * lam + 80736) +
        24 * (n - 7 * lam) ^ 2 * lam := by ring
    have e1 : 0 ≤ lam - 153 := by linarith
    have e2 : 0 ≤ 58 - (n - 7 * lam) := by linarith
    have t1 : 0 ≤ 980 * (lam - 153) ^ 3 := mul_nonneg (by norm_num) (pow_nonneg e1 3)
    have t2 : 0 ≤ 325920 * (lam - 153) ^ 2 := by positivity
    have t4 : 0 ≤ (58 - (n - 7 * lam)) * (28 * lam ^ 2 + 14972 * lam + 80736) :=
      mul_nonneg e2 (by nlinarith)
    have t5 : 0 ≤ 24 * (n - 7 * lam) ^ 2 * lam := mul_nonneg (by positivity) (by linarith)
    have hmono : (58 + 7 * lam) ^ 2 * (lam - 24) * (n + 48) ≤ a ^ 2 * (lam - 24) * (n + 48) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hsq hc
    nlinarith
  · push Not at hA
    have hsq : n ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) ha1 2
    have hid : ((n + 48) * ((n + 24) * lam - 24 * n) - 49 * lam ^ 3) * ((n - 58) / 7 - 24) =
        ((n - 58) / 7 - lam) * (576 * (n - 1128)) +
        (lam - 24) * ((20 * n ^ 2 - 21180 * n + 128296) / 7) +
        49 * (lam - 24) * ((n - 58) / 7 - lam) * (lam + 24 + (n - 58) / 7) *
          ((n - 58) / 7 - 24) := by
      ring
    have f1 : 0 < (n - 58) / 7 - lam := by linarith
    have f2 : 0 < 576 * (n - 1128) := by linarith
    have f3 : 0 < lam - 24 := by linarith
    have f4 : 0 < (20 * n ^ 2 - 21180 * n + 128296) / 7 := by nlinarith
    have f5 : 0 < (n - 58) / 7 - 24 := by linarith
    have f6 : 0 < lam + 24 + (n - 58) / 7 := by linarith
    have hrhs : 0 < ((n - 58) / 7 - lam) * (576 * (n - 1128)) +
        (lam - 24) * ((20 * n ^ 2 - 21180 * n + 128296) / 7) +
        49 * (lam - 24) * ((n - 58) / 7 - lam) * (lam + 24 + (n - 58) / 7) *
          ((n - 58) / 7 - 24) := by
      have g1 := mul_pos f1 f2
      have g2 := mul_pos f3 f4
      have g3 : 0 < 49 * (lam - 24) * ((n - 58) / 7 - lam) * (lam + 24 + (n - 58) / 7) *
          ((n - 58) / 7 - 24) := by positivity
      linarith
    have hg : 0 < (n + 48) * ((n + 24) * lam - 24 * n) - 49 * lam ^ 3 := by
      rw [← hid] at hrhs
      exact pos_of_mul_pos_left hrhs f5.le
    have hng : n * lam * (49 * lam ^ 2 - 24 * (n + 48)) =
        n ^ 2 * (lam - 24) * (n + 48) -
          n * ((n + 48) * ((n + 24) * lam - 24 * n) - 49 * lam ^ 3) := by
      ring
    have hmono : n ^ 2 * (lam - 24) * (n + 48) ≤ a ^ 2 * (lam - 24) * (n + 48) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hsq hc
    have hpos : 0 < n * ((n + 48) * ((n + 24) * lam - 24 * n) - 49 * lam ^ 3) :=
      mul_pos (by linarith) hg
    linarith

/-- Combination of Balla's inequality at the minimal coordinate with the degree relation. -/
theorem no_deg32 (a lam n m S : ℝ) (hn : 1129 ≤ n) (hlam : (n + 48) / 49 ≤ lam)
    (ha1 : n ≤ a) (ha2 : 58 + 7 * lam ≤ a) (hm : 0 ≤ m) (ham : a * m ≤ S)
    (hS : S ^ 2 ≤ n)
    (hb : (lam - 24) * ((n + 48) / 49) ≤ lam * (lam ^ 2 - 24 * ((n + 48) / 49)) * m ^ 2) :
    False := by
  have hF := F_pos a lam n hn hlam ha1 ha2
  have hl24 : 24 < lam := by linarith
  have hc : 0 < (lam - 24) * ((n + 48) / 49) := mul_pos (by linarith) (by positivity)
  have hK : 0 < lam * (lam ^ 2 - 24 * ((n + 48) / 49)) := by
    by_contra hK
    push Not at hK
    have : lam * (lam ^ 2 - 24 * ((n + 48) / 49)) * m ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg m)
    linarith
  have ha0 : 0 ≤ a * m := mul_nonneg (by linarith) hm
  have ham2 : (a * m) ^ 2 ≤ n := le_trans (pow_le_pow_left₀ ha0 ham 2) hS
  have h1 : a ^ 2 * ((lam - 24) * ((n + 48) / 49)) ≤
      a ^ 2 * (lam * (lam ^ 2 - 24 * ((n + 48) / 49)) * m ^ 2) :=
    mul_le_mul_of_nonneg_left hb (sq_nonneg a)
  have h3 : lam * (lam ^ 2 - 24 * ((n + 48) / 49)) * (a * m) ^ 2 ≤
      lam * (lam ^ 2 - 24 * ((n + 48) / 49)) * n :=
    mul_le_mul_of_nonneg_left ham2 hK.le
  nlinarith

omit [DecidableEq V] in
theorem sum_adj_mulVec (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    ∑ i, (G.adjMatrix ℝ *ᵥ x) i = ∑ j, (G.degree j : ℝ) * x j := by
  classical
  have hcol : ∀ j, ∑ i, G.adjMatrix ℝ i j = (G.degree j : ℝ) := by
    intro j
    have h := G.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := j)
    rw [mul_one] at h
    rw [← h]
    simp only [mulVec, dotProduct, Function.const_apply, mul_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, hcol]

omit [DecidableEq V] [FiniteDimensional ℝ E] in
/-- **Maximal degree, first bound.** A `PerronCode` of `n ≥ 1129` vectors has `Δ ≤ 31`. -/
theorem perron_deg_le_31 {v : V → E} (hv : IsCode v) (hP : PerronCode v)
    (hn : 1129 ≤ Fintype.card V) : ∀ i, (negGraph v).degree i ≤ 31 := by
  classical
  obtain ⟨x, hx0, hx1, hmax⟩ := hP
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨i0, -⟩ := id hne
  have heig := eig_of_max hv x hx1 hmax
  have hlamge := lam_ge hv x hmax i0
  have hnR : (1129 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hlam0 : 0 < ⟪W v x, W v x⟫_ℝ := by
    have : (0 : ℝ) < ((Fintype.card V : ℝ) + 48) / 49 := by positivity
    linarith
  have hb := balla hv x _ hx1 heig hlam0
  have hA := adj_eig hv x _ heig
  generalize ⟪W v x, W v x⟫_ℝ = lam at heig hlamge hlam0 hb hA
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (fun i => (negGraph v).degree i) hne
  intro i
  suffices hd : (negGraph v).degree u ≤ 31 from (hu i (Finset.mem_univ i)).trans hd
  by_contra hcon
  push Not at hcon
  obtain ⟨w0, -, hw0⟩ := Finset.exists_min_image Finset.univ x hne
  have hS2 : (∑ j, x j) ^ 2 ≤ (Fintype.card V : ℝ) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx1,
      one_mul] at this
    exact this
  have hSpos : 0 < ∑ j, x j := by
    by_contra hS
    push Not at hS
    have hx : ∀ j, x j = 0 := fun j => le_antisymm (by
        have := Finset.single_le_sum (fun k _ => hx0 k) (Finset.mem_univ j)
        linarith) (hx0 j)
    simp [hx] at hx1
  have hsumA : ∑ j, ((negGraph v).adjMatrix ℝ *ᵥ x) j =
      3 * ∑ j, x j + (Fintype.card V : ℝ) * ((∑ j, x j) / 2) - 7 / 2 * lam * ∑ j, x j := by
    rw [Finset.sum_congr rfl fun j _ => hA j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [sum_adj_mulVec] at hsumA
  have hdegsum : ∑ j, ((negGraph v).degree j : ℝ) * x j ≤
      ((negGraph v).degree u : ℝ) * ∑ j, x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have : ((negGraph v).degree j : ℝ) ≤ (negGraph v).degree u := by
      exact_mod_cast hu j (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_right this (hx0 j)
  have hdegsum0 : 0 ≤ ∑ j, ((negGraph v).degree j : ℝ) * x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx0 j)
  have hΔ : (Fintype.card V : ℝ) + 6 - 7 * lam ≤ 2 * ((negGraph v).degree u : ℝ) := by nlinarith
  have hAu : ((negGraph v).degree u : ℝ) * x w0 ≤ ((negGraph v).adjMatrix ℝ *ᵥ x) u := by
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    have := Finset.card_nsmul_le_sum ((negGraph v).neighborFinset u) x (x w0)
      (fun j _ => hw0 j (Finset.mem_univ j))
    rw [nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree] at this
    exact this
  have hxu : x w0 ≤ x u := hw0 u (Finset.mem_univ u)
  have hAu' := hA u
  have hl24 : 24 < lam := by linarith
  have ham : (2 * ((negGraph v).degree u : ℝ) + 7 * lam - 6) * x w0 ≤ ∑ j, x j := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 7 / 2 * lam - 3) (sub_nonneg.mpr hxu)]
  have hΔ32 : (32 : ℝ) ≤ (negGraph v).degree u := by exact_mod_cast hcon
  exact no_deg32 (2 * ((negGraph v).degree u : ℝ) + 7 * lam - 6) lam (Fintype.card V) (x w0)
    (∑ j, x j) hnR hlamge (by linarith) (by linarith) (hx0 w0) ham hS2 (hb w0)

omit [DecidableEq V] in
/-- **Maximal degree, inequality (L).** `Q ⪰ 0`, `n ≥ 1129` and `Δ ≤ 31` give `Δ ≤ 9`. -/
theorem deg_le_nine (G : SimpleGraph V) [DecidableRel G.Adj]
    (hQ : ∀ g : V → ℝ, g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ 3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2)
    (hn : 1129 ≤ Fintype.card V) (h31 : ∀ v, G.degree v ≤ 31) : ∀ v, G.degree v ≤ 9 := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (fun i => G.degree i) hne
  intro v0
  suffices hd : G.degree u ≤ 9 from (hu v0 (Finset.mem_univ v0)).trans hd
  by_contra hcon
  push Not at hcon
  have hnR : (1129 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have huN : u ∉ G.neighborFinset u := by
    rw [SimpleGraph.mem_neighborFinset]
    exact G.irrefl
  have hdeg : ∀ j, (G.degree j : ℝ) ≤ G.degree u := fun j => by
    exact_mod_cast hu j (Finset.mem_univ j)
  set z : V → ℝ := fun j => (if j = u then 3 else 0) + (if j ∈ G.neighborFinset u then 1 else 0)
    with hz
  have hz0 : ∀ j, 0 ≤ z j := fun j => by
    simp only [hz]
    split_ifs <;> norm_num
  have hzN : ∀ j ∈ G.neighborFinset u, z j = 1 := by
    intro j hj
    have hju : j ≠ u := fun h => huN (h ▸ hj)
    simp only [hz, if_neg hju, if_pos hj]
    norm_num
  have hzu : z u = 3 := by
    simp only [hz, if_neg huN]
    norm_num
  have hsumz : ∑ j, z j = 3 + G.degree u := by
    simp only [hz, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hzz : ∑ j, z j * z j = 9 + G.degree u := by
    have : ∀ j, z j * z j =
        (if j = u then 9 else 0) + (if j ∈ G.neighborFinset u then 1 else 0) := by
      intro j
      by_cases hju : j = u
      · rw [hju, hzu, if_pos rfl, if_neg huN]
        norm_num
      · simp only [hz, if_neg hju]
        split_ifs <;> norm_num
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hAz0 : ∀ i, 0 ≤ (G.adjMatrix ℝ *ᵥ z) i := fun i => by
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    exact Finset.sum_nonneg fun j _ => hz0 j
  have hzAz : 6 * (G.degree u : ℝ) ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) := by
    have hAu : (G.adjMatrix ℝ *ᵥ z) u = G.degree u := by
      rw [SimpleGraph.adjMatrix_mulVec_apply, Finset.sum_congr rfl hzN, Finset.sum_const,
        nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
    have hAi : ∀ i ∈ G.neighborFinset u, 3 ≤ (G.adjMatrix ℝ *ᵥ z) i := by
      intro i hi
      rw [SimpleGraph.adjMatrix_mulVec_apply]
      have hui : u ∈ G.neighborFinset i := by
        rw [SimpleGraph.mem_neighborFinset] at hi ⊢
        exact hi.symm
      have := Finset.single_le_sum (fun j _ => hz0 j) hui
      rw [hzu] at this
      exact this
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (insert u (G.neighborFinset u)))
      (fun i _ _ => mul_nonneg (hz0 i) (hAz0 i))
    rw [Finset.sum_insert huN] at h1
    have h2 : ∑ i ∈ G.neighborFinset u, (3 : ℝ) ≤
        ∑ i ∈ G.neighborFinset u, z i * (G.adjMatrix ℝ *ᵥ z) i :=
      Finset.sum_le_sum fun i hi => by
        rw [hzN i hi, one_mul]
        exact hAi i hi
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree] at h2
    rw [hzu, hAu] at h1
    simp only [dotProduct]
    linarith
  have hzD : ∑ j, z j * (G.degree j : ℝ) ≤ 3 * G.degree u + (G.degree u : ℝ) * G.degree u := by
    have e : ∑ j, z j * (G.degree j : ℝ) =
        3 * G.degree u + ∑ j ∈ G.neighborFinset u, (G.degree j : ℝ) := by
      simp only [hz, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ j ∈ G.neighborFinset u, (G.degree j : ℝ) ≤
        ∑ j ∈ G.neighborFinset u, (G.degree u : ℝ) := Finset.sum_le_sum fun j _ => hdeg j
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree] at h2
    linarith
  have hD0 : 0 ≤ ∑ j, (G.degree j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  set t : ℝ := (3 + G.degree u) / (Fintype.card V : ℝ) with ht
  have ht0 : 0 ≤ t := by positivity
  have htn : t * (Fintype.card V : ℝ) = 3 + G.degree u := by
    rw [ht]
    field_simp
  set g : V → ℝ := z - fun _ => t with hg
  have hQg := hQ g
  have hsumg : ∑ x, g x = 0 := by
    simp only [hg, Pi.sub_apply, Finset.sum_sub_distrib, hsumz, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    linarith
  have hAc : G.adjMatrix ℝ *ᵥ (fun _ => t) = fun j => (G.degree j : ℝ) * t := by
    funext j
    rw [SimpleGraph.adjMatrix_mulVec_apply, Finset.sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hgg : g ⬝ᵥ g =
      9 + G.degree u - 2 * t * (3 + G.degree u) + (Fintype.card V : ℝ) * t ^ 2 := by
    simp only [hg, dotProduct, Pi.sub_apply]
    have : ∀ j, (z j - t) * (z j - t) = z j * z j - 2 * t * z j + t ^ 2 := fun j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hzz, hsumz,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hgAg : g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) =
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) - 2 * t * ∑ j, z j * (G.degree j : ℝ) +
        t ^ 2 * ∑ j, (G.degree j : ℝ) := by
    rw [hg, mulVec_sub, hAc, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have e1 : z ⬝ᵥ (fun j => (G.degree j : ℝ) * t) = t * ∑ j, z j * (G.degree j : ℝ) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : (fun _ => t) ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = t * ∑ j, z j * (G.degree j : ℝ) := by
      simp only [dotProduct]
      rw [← Finset.mul_sum, sum_adj_mulVec]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have e3 : (fun _ => t) ⬝ᵥ (fun j => (G.degree j : ℝ) * t) = t ^ 2 * ∑ j, (G.degree j : ℝ) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2, e3]
    ring
  rw [hgAg, hgg, hsumg] at hQg
  have hineq : 6 * (G.degree u : ℝ) - 2 * t * (3 * G.degree u + (G.degree u : ℝ) * G.degree u) ≤
      3 * (9 + G.degree u - 2 * t * (3 + G.degree u) + (Fintype.card V : ℝ) * t ^ 2) := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hzD), mul_nonneg (sq_nonneg t) hD0]
  have e1 : (Fintype.card V : ℝ) * (6 * (G.degree u : ℝ) - 2 * t * (3 * G.degree u +
      (G.degree u : ℝ) * G.degree u)) = 6 * G.degree u * (Fintype.card V : ℝ) -
        2 * (3 + G.degree u) * (3 * G.degree u + (G.degree u : ℝ) * G.degree u) := by
    rw [show (Fintype.card V : ℝ) * (6 * (G.degree u : ℝ) - 2 * t * (3 * G.degree u +
      (G.degree u : ℝ) * G.degree u)) = 6 * G.degree u * (Fintype.card V : ℝ) -
        2 * (t * (Fintype.card V : ℝ)) * (3 * G.degree u + (G.degree u : ℝ) * G.degree u) by ring,
      htn]
  have e2 : (Fintype.card V : ℝ) * (3 * (9 + G.degree u - 2 * t * (3 + G.degree u) +
      (Fintype.card V : ℝ) * t ^ 2)) = 3 * (Fintype.card V : ℝ) * (9 + G.degree u) -
        6 * (3 + G.degree u) * (3 + G.degree u) + 3 * (3 + (G.degree u : ℝ)) ^ 2 := by
    rw [show (Fintype.card V : ℝ) * (3 * (9 + G.degree u - 2 * t * (3 + G.degree u) +
      (Fintype.card V : ℝ) * t ^ 2)) = 3 * (Fintype.card V : ℝ) * (9 + G.degree u) -
        6 * (t * (Fintype.card V : ℝ)) * (3 + G.degree u) + 3 * (t * (Fintype.card V : ℝ)) ^ 2 by
      ring, htn]
  have hmul := mul_le_mul_of_nonneg_left hineq hnpos.le
  rw [e1, e2] at hmul
  have hd10 : (10 : ℝ) ≤ G.degree u := by exact_mod_cast hcon
  have hd31 : (G.degree u : ℝ) ≤ 31 := by exact_mod_cast h31 u
  nlinarith [mul_nonneg (sub_nonneg.mpr hd10) (sub_nonneg.mpr hd31),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hd10) (sub_nonneg.mpr hd31))
      (by linarith : (0 : ℝ) ≤ (G.degree u : ℝ) + 41),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (G.degree u : ℝ) - 27) (sub_nonneg.mpr hnR)]

omit [DecidableEq V] [FiniteDimensional ℝ E] in
/-- **Maximal degree.** A `PerronCode` of `n ≥ 1129` vectors has `Δ ≤ 9`. -/
theorem perron_deg_le_nine {v : V → E} (hv : IsCode v) (hP : PerronCode v)
    (hn : 1129 ≤ Fintype.card V) : ∀ i, (negGraph v).degree i ≤ 9 :=
  deg_le_nine (negGraph v) (hQ_of_code hv) hn (perron_deg_le_31 hv hP hn)

omit [DecidableEq V] in
/-- The triangle-free bound for a code in Perron switching: if its graph of negative pairs is
connected
and triangle-free, then `3n + 4 ≤ 4d`. -/
theorem perron_rung_triangle_free {v : V → E} (hv : IsCode v) (hP : PerronCode v)
    (hn : 1129 ≤ Fintype.card V) (hc : (negGraph v).Connected)
    (htf : KClass.TriFree (negGraph v)) :
    3 * Fintype.card V + 4 ≤ 4 * finrank ℝ E :=
  code_rung_triangle_free hv hc hn (perron_deg_le_nine hv hP hn) htf

omit [DecidableEq V] in
/-- **Lines form.** Every `{±1/7}`-code of `n ≥ 1129` vectors has a Perron switching; in every
Perron
switching the graph of negative pairs has `Δ ≤ 9`, and if it is connected and triangle-free then
`3n + 4 ≤ 4d`. -/
theorem lines_rung_triangle_free (v : V → E) (hv : IsCode v) (hn : 1129 ≤ Fintype.card V) :
    (∃ σ : V → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ PerronCode (fun i => σ i • v i)) ∧
    ∀ σ : V → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) → PerronCode (fun i => σ i • v i) →
      (∀ i, (negGraph (fun i => σ i • v i)).degree i ≤ 9) ∧
      ((negGraph (fun i => σ i • v i)).Connected →
        KClass.TriFree (negGraph (fun i => σ i • v i)) →
        3 * Fintype.card V + 4 ≤ 4 * finrank ℝ E) := by
  classical
  classical
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i0⟩ := hne
  refine ⟨perron_switch v i0, fun σ hσ hP => ⟨perron_deg_le_nine (hv.switch σ hσ) hP hn,
    fun hc htf => perron_rung_triangle_free (hv.switch σ hσ) hP hn hc htf⟩⟩

end EquiangularSeventh.GramBridge
