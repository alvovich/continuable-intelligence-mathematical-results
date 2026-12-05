import EquiangularSeventh.LinesToGraph

/-!
# Removing connectivity, the case `A ≤ 3I`

If `yᵀ A y ≤ 3 yᵀ y` for every `y`, then for `f ∈ ker (A - 3)` also `|f|` is an eigenvector; a
nonnegative eigenvector vanishes on the component of each of its zeros and on every component with
all degrees `≤ 2`. Hence `dim ker (A - 3) ≤ #{components with a vertex of degree ≥ 3} ≤ n/4`, and
`dim ker Q ≤ dim ker (A - 3) - 1` (`|f|` is not orthogonal to `1`).
-/

namespace EquiangularSeventh.Unconnected

open Matrix Module Finset GramBridge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem adj_sym (a b : V → ℝ) :
    a ⬝ᵥ (G.adjMatrix ℝ *ᵥ b) = b ⬝ᵥ (G.adjMatrix ℝ *ᵥ a) := by
  classical
  rw [dotProduct_mulVec, ← mulVec_transpose, SimpleGraph.transpose_adjMatrix, dotProduct_comm]

omit [DecidableEq V] in
theorem self_nonneg (r : V → ℝ) : 0 ≤ r ⬝ᵥ r :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)

omit [DecidableEq V] in
/-- Under `A ≤ 3I`, a vector with Rayleigh quotient `≥ 3` is an eigenvector of `3`. -/
theorem eig_of_top (hA3 : ∀ y : V → ℝ, y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y))
    (g : V → ℝ) (hg : 3 * (g ⬝ᵥ g) ≤ g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) :
    G.adjMatrix ℝ *ᵥ g = (3 : ℝ) • g := by
  classical
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = G.adjMatrix ℝ *ᵥ g - (3 : ℝ) • g := ⟨_, rfl⟩
  have hAg : G.adjMatrix ℝ *ᵥ g = r + (3 : ℝ) • g := by rw [hr]; abel
  have h1 : g ⬝ᵥ (G.adjMatrix ℝ *ᵥ r) = r ⬝ᵥ r + 3 * (r ⬝ᵥ g) := by
    rw [adj_sym G g r, hAg, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have key : ∀ t : ℝ, 2 * t * (r ⬝ᵥ r) ≤
      t ^ 2 * (3 * (r ⬝ᵥ r) - r ⬝ᵥ (G.adjMatrix ℝ *ᵥ r)) := by
    intro t
    have h := hA3 (g + t • r)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul] at h
    rw [adj_sym G r g, h1, dotProduct_comm g r] at h
    nlinarith
  have hK0 : 0 ≤ 3 * (r ⬝ᵥ r) - r ⬝ᵥ (G.adjMatrix ℝ *ᵥ r) := by linarith [hA3 r]
  have hrr : r ⬝ᵥ r = 0 := by
    by_contra hne
    have hpos : 0 < r ⬝ᵥ r := lt_of_le_of_ne (self_nonneg r) (Ne.symm hne)
    set K := 3 * (r ⬝ᵥ r) - r ⬝ᵥ (G.adjMatrix ℝ *ᵥ r) with hK
    have hK1 : 0 < K + 1 := by linarith
    have ha : 0 < r ⬝ᵥ r / (K + 1) := div_pos hpos hK1
    have h1 := key (r ⬝ᵥ r / (K + 1))
    have h2 : 2 * (r ⬝ᵥ r) ≤ r ⬝ᵥ r / (K + 1) * K := by nlinarith
    have h3 : r ⬝ᵥ r / (K + 1) * K < r ⬝ᵥ r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
      nlinarith
    linarith
  have hr0 : r = 0 := dotProduct_self_eq_zero.mp hrr
  rw [hAg, hr0, zero_add]

omit [DecidableEq V] in
/-- Under `A ≤ 3I`, `|f|` is an eigenvector of `3` together with `f`. -/
theorem abs_eig (hA3 : ∀ y : V → ℝ, y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y))
    (f : V → ℝ) (hf : G.adjMatrix ℝ *ᵥ f = (3 : ℝ) • f) :
    G.adjMatrix ℝ *ᵥ (fun x => |f x|) = (3 : ℝ) • (fun x => |f x|) := by
  classical
  refine eig_of_top G hA3 _ ?_
  have h1 := KClass.quad_abs G f
  have h2 : (fun x => |f x|) ⬝ᵥ (fun x => |f x|) = f ⬝ᵥ f := by
    simp only [dotProduct, abs_mul_abs_self]
  have h3 : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = 3 * (f ⬝ᵥ f) := by
    rw [hf, dotProduct_smul, smul_eq_mul]
  linarith

omit [DecidableEq V] in
/-- A nonnegative eigenvector of `3` vanishing at `v` vanishes on everything reachable from `v`. -/
theorem zero_reach (g : V → ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hg : G.adjMatrix ℝ *ᵥ g = (3 : ℝ) • g) {v w : V} (hvw : G.Reachable v w) (hv : g v = 0) :
    g w = 0 := by
  classical
  obtain ⟨p⟩ := hvw
  induction p with
  | nil => exact hv
  | @cons a b c hab q ih =>
    apply ih
    have h1 := congrFun hg a
    rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hv, mul_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hg0 x)).mp h1 b
      ((SimpleGraph.mem_neighborFinset G a b).2 hab)
    exact h2

omit [DecidableEq V] in
/-- A nonnegative eigenvector of `3` vanishes on every component all of whose degrees are `≤ 2`. -/
theorem zero_low (g : V → ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hg : G.adjMatrix ℝ *ᵥ g = (3 : ℝ) • g) (v : V)
    (hlow : ∀ w, G.connectedComponentMk w = G.connectedComponentMk v → G.degree w ≤ 2) :
    g v = 0 := by
  classical
  classical
  set Sc := univ.filter (fun w => G.connectedComponentMk w = G.connectedComponentMk v) with hSc
  have hvS : v ∈ Sc := by simp [hSc]
  obtain ⟨w, hwS, hw⟩ := Finset.exists_max_image Sc g ⟨v, hvS⟩
  have hwc : G.connectedComponentMk w = G.connectedComponentMk v := (Finset.mem_filter.1 hwS).2
  have h1 := congrFun hg w
  rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : ∑ u ∈ G.neighborFinset w, g u ≤ ∑ u ∈ G.neighborFinset w, g w := by
    refine Finset.sum_le_sum fun u hu => hw u ?_
    rw [SimpleGraph.mem_neighborFinset] at hu
    simp only [hSc, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hwc]
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hu).symm
  rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree] at h2
  have hd : (G.degree w : ℝ) ≤ 2 := by exact_mod_cast hlow w hwc
  have hgw : g w ≤ 0 := by nlinarith [hg0 w]
  exact le_antisymm ((hw v hvS).trans hgw) (hg0 v)

omit [DecidableEq V] in
/-- **(M-II), multiplicity.** Under `A ≤ 3I`, `4 · dim ker (A - 3) ≤ n`. -/
theorem finrank_le_quarter (hA3 : ∀ y : V → ℝ, y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) :
    4 * finrank ℝ (CubicBound.eig3 (G.adjMatrix ℝ)) ≤ Fintype.card V := by
  classical
  classical
  set crit : Finset G.ConnectedComponent :=
    univ.filter (fun c => ∃ w, G.connectedComponentMk w = c ∧ 3 ≤ G.degree w) with hcrit
  have hrep : ∀ c : crit, ∃ w, G.connectedComponentMk w = c.1 ∧ 3 ≤ G.degree w :=
    fun c => (Finset.mem_filter.1 c.2).2
  let rep : crit → V := fun c => Classical.choose (hrep c)
  have hrep1 : ∀ c, G.connectedComponentMk (rep c) = c.1 := fun c =>
    (Classical.choose_spec (hrep c)).1
  let Φ : CubicBound.eig3 (G.adjMatrix ℝ) →ₗ[ℝ] (crit → ℝ) :=
    { toFun := fun f c => WithLp.ofLp (f : EuclideanSpace ℝ V) (rep c)
      map_add' := by
        intro f g
        ext c
        simp
      map_smul' := by
        intro a f
        ext c
        simp }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hf3 : G.adjMatrix ℝ *ᵥ WithLp.ofLp (f : EuclideanSpace ℝ V) =
        (3 : ℝ) • WithLp.ofLp (f : EuclideanSpace ℝ V) := f.2
    set F := WithLp.ofLp (f : EuclideanSpace ℝ V) with hF
    have hg := abs_eig G hA3 F hf3
    have hzero : ∀ v, F v = 0 := by
      intro v
      suffices h : |F v| = 0 from abs_eq_zero.mp h
      by_cases hc : G.connectedComponentMk v ∈ crit
      · have h0 : F (rep ⟨_, hc⟩) = 0 := by
          have := congrFun hf ⟨_, hc⟩
          simpa [Φ] using this
        have hreach : G.Reachable (rep ⟨_, hc⟩) v := SimpleGraph.ConnectedComponent.exact (hrep1 _)
        exact zero_reach G (fun x => |F x|) (fun x => abs_nonneg _) hg hreach (by simp [h0])
      · refine zero_low G (fun x => |F x|) (fun x => abs_nonneg _) hg v fun w hw => ?_
        by_contra h3
        push Not at h3
        exact hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hw, by omega⟩)
    apply Subtype.ext
    apply WithLp.ofLp_injective
    funext v
    exact hzero v
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  -- each critical component has at least 4 vertices
  have hbig : ∀ c ∈ crit, 4 ≤ (univ.filter (fun v => G.connectedComponentMk v = c)).card := by
    intro c hc
    obtain ⟨w, hw, hd⟩ := (Finset.mem_filter.1 hc).2
    have hwN : w ∉ G.neighborFinset w := by
      rw [SimpleGraph.mem_neighborFinset]
      exact G.irrefl
    have hsub : insert w (G.neighborFinset w) ⊆
        univ.filter (fun v => G.connectedComponentMk v = c) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h, hw]
      · rw [SimpleGraph.mem_neighborFinset] at h
        rw [← hw]
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h).symm
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hwN, SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  have hsum : ∑ c ∈ crit, (univ.filter (fun v => G.connectedComponentMk v = c)).card ≤
      Fintype.card V := by
    have e : ∑ c ∈ crit, (univ.filter (fun v => G.connectedComponentMk v = c)).card =
        ∑ v, ∑ c ∈ crit, (if G.connectedComponentMk v = c then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.card_filter]
    rw [e, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_ite_eq]
    split_ifs <;> omega
  have h4 : crit.card * 4 ≤
      ∑ c ∈ crit, (univ.filter (fun v => G.connectedComponentMk v = c)).card := by
    have := Finset.card_nsmul_le_sum crit _ 4 hbig
    simpa using this
  omega

/-- **(M-II).** Under `A ≤ 3I` and `n ≥ 4`, `dim ker Q ≤ n/4 - 1`. -/
theorem kerQ_caseII (hA3 : ∀ y : V → ℝ, y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y))
    (hn : 4 ≤ Fintype.card V) :
    (finrank ℝ (kerMat (Qm (G.adjMatrix ℝ))) : ℝ) ≤ Fintype.card V / 4 - 1 := by
  set A := G.adjMatrix ℝ with hAdef
  set m := finrank ℝ (CubicBound.eig3 A) with hm
  have hq := finrank_le_quarter G hA3
  -- every vector of ker Q has sum 0 and lies in ker (A - 3)
  have hker : ∀ x ∈ kerMat (Qm A), ∑ i, WithLp.ofLp x i = 0 ∧
      A *ᵥ WithLp.ofLp x = (3 : ℝ) • WithLp.ofLp x := by
    intro x hx
    have hq0 : Qm A *ᵥ WithLp.ofLp x = 0 := hx
    have h1 := quad_Qm A (WithLp.ofLp x)
    rw [hq0, dotProduct_zero] at h1
    have h2 := hA3 (WithLp.ofLp x)
    have hs : (∑ i, WithLp.ofLp x i) ^ 2 = 0 := by nlinarith [sq_nonneg (∑ i, WithLp.ofLp x i)]
    have hs0 : ∑ i, WithLp.ofLp x i = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hs
    refine ⟨hs0, ?_⟩
    rw [Qm_mulVec, hs0, zero_div] at hq0
    ext i
    have := congrFun hq0 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linarith
  let φ : CubicBound.eig3 A →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ i, WithLp.ofLp (f : EuclideanSpace ℝ V) i
      map_add' := by
        intro f g
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        simp [Finset.mul_sum] }
  let ψ : kerMat (Qm A) →ₗ[ℝ] LinearMap.ker φ :=
    { toFun := fun x => ⟨⟨(x : EuclideanSpace ℝ V), (hker x x.2).2⟩,
        LinearMap.mem_ker.mpr (hker x x.2).1⟩
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  have hinj : Function.Injective ψ := by
    intro x y h
    apply Subtype.ext
    have h' :=
      congrArg (fun z : LinearMap.ker φ => ((z : CubicBound.eig3 A) : EuclideanSpace ℝ V)) h
    exact h'
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hnR : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hqR : (4 * m : ℝ) ≤ Fintype.card V := by exact_mod_cast hq
  by_cases hm0 : m = 0
  · have : finrank ℝ (LinearMap.ker φ) = 0 := by omega
    have h2 : finrank ℝ (kerMat (Qm A)) = 0 := by omega
    rw [h2]
    push_cast
    linarith
  · -- some eigenvector, hence `|f|`, has positive sum
    have hne : CubicBound.eig3 A ≠ ⊥ := by
      intro h
      apply hm0
      rw [hm, h, finrank_bot]
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hf3 : A *ᵥ WithLp.ofLp f = (3 : ℝ) • WithLp.ofLp f := hf
    have hg := abs_eig G hA3 (WithLp.ofLp f) hf3
    have hgmem : WithLp.toLp 2 (fun x => |WithLp.ofLp f x|) ∈ CubicBound.eig3 A := by
      change A *ᵥ WithLp.ofLp (WithLp.toLp 2 (fun x => |WithLp.ofLp f x|)) =
        (3 : ℝ) • WithLp.ofLp (WithLp.toLp 2 (fun x => |WithLp.ofLp f x|))
      simpa using hg
    have hpos : 0 < ∑ i, |WithLp.ofLp f i| := by
      obtain ⟨j, hj⟩ : ∃ j, WithLp.ofLp f j ≠ 0 := by
        by_contra h
        push Not at h
        apply hf0
        apply WithLp.ofLp_injective
        funext j
        simp [h j]
      exact lt_of_lt_of_le (abs_pos.2 hj)
        (Finset.single_le_sum (fun x _ => abs_nonneg (WithLp.ofLp f x)) (Finset.mem_univ j))
    have hrange : 1 ≤ finrank ℝ (LinearMap.range φ) := by
      rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro h
      have : φ ⟨_, hgmem⟩ ∈ LinearMap.range φ := LinearMap.mem_range_self φ _
      rw [h, Submodule.mem_bot] at this
      have e : φ ⟨_, hgmem⟩ = ∑ i, |WithLp.ofLp f i| := by simp [φ]
      rw [e] at this
      linarith
    have h3 : finrank ℝ (kerMat (Qm A)) + 1 ≤ m := by omega
    have h3R : (finrank ℝ (kerMat (Qm A)) : ℝ) + 1 ≤ m := by exact_mod_cast h3
    linarith

end EquiangularSeventh.Unconnected
