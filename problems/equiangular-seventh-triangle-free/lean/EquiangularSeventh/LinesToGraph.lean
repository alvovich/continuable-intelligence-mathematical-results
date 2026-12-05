import EquiangularSeventh.ClassK

/-!
# From lines to the graph

`Q = 3I + J/2 - A`.
* (b) `dim ker Q ≤ dim ker (A - 3) + 1`.
* (e) the hypotheses of `KClass.rung_triangle_free` hold for the path on `n + 1` vertices.
* (a) unit vectors `v_i` with `⟪v_i, v_j⟫ = ±1/7` (`i ≠ j`): the Gram matrix is `(2/7) Q` for the
  graph of negative pairs, so `Q ⪰ 0` and `n - d ≤ dim ker Q`; with (b) and the triangle-free bound,
  `3n + 4 ≤ 4d`.
-/

namespace EquiangularSeventh.GramBridge

open Matrix Module WithLp Finset
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Q = 3I + J/2 - A`. -/
noncomputable def Qm (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => (if i = j then (3 : ℝ) else 0) + 1 / 2 - A i j

theorem Qm_mulVec (A : Matrix V V ℝ) (g : V → ℝ) :
    Qm A *ᵥ g = (3 : ℝ) • g + (fun _ => (∑ x, g x) / 2) - A *ᵥ g := by
  ext i
  simp only [Qm, mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  have h1 : ∑ x, ((if i = x then (3 : ℝ) else 0) + 1 / 2 - A i x) * g x
      = ∑ x, (if i = x then (3 : ℝ) * g x else 0) + (∑ x, g x) / 2 - ∑ x, A i x * g x := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [h1, Finset.sum_ite_eq]
  simp

theorem quad_Qm (A : Matrix V V ℝ) (g : V → ℝ) :
    g ⬝ᵥ (Qm A *ᵥ g) = 3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2 - g ⬝ᵥ (A *ᵥ g) := by
  have h : g ⬝ᵥ (fun _ => (∑ x, g x) / 2) = (∑ x, g x) ^ 2 / 2 := by
    simp only [dotProduct]
    rw [← Finset.sum_mul]
    ring
  rw [Qm_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, h]

/-- The kernel of a matrix as a subspace of `EuclideanSpace ℝ V`. -/
def kerMat (M : Matrix V V ℝ) : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x | M *ᵥ ofLp x = 0}
  add_mem' {x y} hx hy := by
    change M *ᵥ ofLp (x + y) = 0
    change M *ᵥ ofLp x = 0 at hx
    change M *ᵥ ofLp y = 0 at hy
    rw [ofLp_add, mulVec_add, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' a x hx := by
    change M *ᵥ ofLp (a • x) = 0
    change M *ᵥ ofLp x = 0 at hx
    rw [ofLp_smul, mulVec_smul, hx, smul_zero]

/-- **(b)** `dim ker Q ≤ dim ker (A - 3) + 1`: on `∑ x = 0` the kernel of `Q` lies in `ker (A - 3)`,
and the sum is one linear condition. -/
theorem finrank_kerQ_le (A : Matrix V V ℝ) :
    finrank ℝ (kerMat (Qm A)) ≤ finrank ℝ (CubicBound.eig3 A) + 1 := by
  set K := kerMat (Qm A) with hK
  let φ : K →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, ofLp (x : EuclideanSpace ℝ V) i
      map_add' := by
        intro x y
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [Finset.mul_sum] }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hr : finrank ℝ (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_self] at this
  have hmem : ∀ x : LinearMap.ker φ,
      A *ᵥ ofLp ((x : K) : EuclideanSpace ℝ V) = (3 : ℝ) • ofLp ((x : K) : EuclideanSpace ℝ V) := by
    intro x
    have hq : Qm A *ᵥ ofLp ((x : K) : EuclideanSpace ℝ V) = 0 := (x : K).2
    have hs : ∑ i, ofLp ((x : K) : EuclideanSpace ℝ V) i = 0 := LinearMap.mem_ker.mp x.2
    rw [Qm_mulVec, hs, zero_div] at hq
    ext i
    have := congrFun hq i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linarith
  let ψ : LinearMap.ker φ →ₗ[ℝ] CubicBound.eig3 A :=
    { toFun := fun x => ⟨((x : K) : EuclideanSpace ℝ V), hmem x⟩
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro c x
        rfl }
  have hinj : Function.Injective ψ := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    exact h'
  have := LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-! ## (e) satisfiability of the hypotheses of the triangle-free bound -/

omit [DecidableEq V] in
/-- `gᵀ A g ≤ ∑ deg(i) g_i²` (Laplacian `⪰ 0`). -/
theorem quad_le_deg (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ℝ) :
    g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ ∑ i, (G.degree i : ℝ) * g i * g i := by
  classical
  have h0 : 0 ≤ g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) := by
    rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']
    positivity
  rw [SimpleGraph.lapMatrix, sub_mulVec, dotProduct_sub, SimpleGraph.dotProduct_mulVec_degMatrix]
    at h0
  linarith

omit [DecidableEq V] in
/-- A graph with maximal degree at most `3` satisfies `Q ⪰ 0`. -/
theorem hQ_of_deg_le_three (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : ∀ v, G.degree v ≤ 3)
    (g : V → ℝ) :
    g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) ≤ 3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2 := by
  classical
  have h1 := quad_le_deg G g
  have h2 : ∑ i, (G.degree i : ℝ) * g i * g i ≤ 3 * (g ⬝ᵥ g) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hd : (G.degree i : ℝ) ≤ 3 := by exact_mod_cast hΔ i
    nlinarith [mul_self_nonneg (g i)]
  have h3 : 0 ≤ (∑ x, g x) ^ 2 / 2 := by positivity
  linarith

theorem path_degree_le (n : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj] (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (SimpleGraph.pathGraph n).neighborFinset v ⊆
      (univ.filter (fun u : Fin n => u.val + 1 = v.val)) ∪
        (univ.filter (fun u : Fin n => v.val + 1 = u.val)) := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hu
    rcases hu with h | h
    · exact Finset.mem_union_right _ (by simp [h])
    · exact Finset.mem_union_left _ (by simp [h])
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : (univ.filter (fun u : Fin n => u.val + 1 = v.val)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  have h2 : (univ.filter (fun u : Fin n => v.val + 1 = u.val)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  omega

theorem path_trifree (n : ℕ) : KClass.TriFree (SimpleGraph.pathGraph n) := by
  intro a b c h1 h2 h3
  rw [SimpleGraph.pathGraph_adj] at h1 h2 h3
  omega

/-- **(e)** The path on `n + 1 ≥ 1129` vertices satisfies every hypothesis of
`KClass.rung_triangle_free`. -/
theorem rung_hyps_satisfiable (n : ℕ) (hn : 1128 ≤ n)
    [DecidableRel (SimpleGraph.pathGraph (n + 1)).Adj] :
    (∀ g : Fin (n + 1) → ℝ, g ⬝ᵥ ((SimpleGraph.pathGraph (n + 1)).adjMatrix ℝ *ᵥ g) ≤
        3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2) ∧
      (SimpleGraph.pathGraph (n + 1)).Connected ∧ 1129 ≤ Fintype.card (Fin (n + 1)) ∧
      (∀ v, (SimpleGraph.pathGraph (n + 1)).degree v ≤ 9) ∧
      KClass.TriFree (SimpleGraph.pathGraph (n + 1)) := by
  have hdeg : ∀ v, (SimpleGraph.pathGraph (n + 1)).degree v ≤ 2 := by
    intro v
    exact path_degree_le (n + 1) v
  refine ⟨hQ_of_deg_le_three _ (fun v => (hdeg v).trans (by norm_num)),
    SimpleGraph.pathGraph_connected n, by simp; omega, fun v => (hdeg v).trans (by norm_num),
    path_trifree _⟩

/-! ## (a) lines to graph -/

section Lines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The graph of negative pairs of a `{±1/7}`-code. -/
def negGraph (v : V → E) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ⟪v i, v j⟫_ℝ = -1 / 7
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- Adjacency in the graph of negative pairs, decided classically. -/
noncomputable instance (v : V → E) : DecidableRel (negGraph v).Adj := Classical.decRel _

/-- A spherical `{1/7, -1/7}`-code. -/
structure IsCode (v : V → E) : Prop where
  unit : ∀ i, ⟪v i, v i⟫_ℝ = 1
  ang : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 1 / 7 ∨ ⟪v i, v j⟫_ℝ = -1 / 7

variable {v : V → E}

omit [Fintype V] [FiniteDimensional ℝ E] in
theorem gram_eq (hv : IsCode v) (i j : V) :
    ⟪v i, v j⟫_ℝ = 2 / 7 * Qm ((negGraph v).adjMatrix ℝ) i j := by
  classical
  simp only [Qm, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hna : ¬ (negGraph v).Adj i i := fun h => h.1 rfl
    simp only [hv.unit, if_true, hna, if_false]
    norm_num
  · rcases hv.ang i j hij with h | h
    · have hna : ¬ (negGraph v).Adj i j := fun ha => by
        have h2 := ha.2
        rw [h] at h2
        norm_num at h2
      simp only [hij, if_false, hna, h]
      norm_num
    · have ha : (negGraph v).Adj i j := ⟨hij, h⟩
      simp only [hij, if_false, ha, if_true, h]
      norm_num

omit [Fintype V] in
theorem Qm_symm (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    Qm (G.adjMatrix ℝ) i j = Qm (G.adjMatrix ℝ) j i := by
  classical
  simp only [Qm, Matrix.of_apply]
  by_cases h : i = j
  · subst h
    rfl
  · rw [if_neg h, if_neg (Ne.symm h), SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    simp only [SimpleGraph.adj_comm]

omit [FiniteDimensional ℝ E] in
theorem quad_gram (hv : IsCode v) (g : V → ℝ) :
    g ⬝ᵥ (Qm ((negGraph v).adjMatrix ℝ) *ᵥ g) =
      7 / 2 * ⟪∑ i, g i • v i, ∑ i, g i • v i⟫_ℝ := by
  simp only [dotProduct, mulVec, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [gram_eq hv, Qm_symm (negGraph v) j i]
  ring

omit [DecidableEq V] [FiniteDimensional ℝ E] in
/-- `Q ⪰ 0` for the graph of a code. -/
theorem hQ_of_code (hv : IsCode v) (g : V → ℝ) :
    g ⬝ᵥ ((negGraph v).adjMatrix ℝ *ᵥ g) ≤ 3 * (g ⬝ᵥ g) + (∑ x, g x) ^ 2 / 2 := by
  classical
  have h1 := quad_gram hv g
  rw [quad_Qm] at h1
  have h2 : 0 ≤ ⟪∑ i, g i • v i, ∑ i, g i • v i⟫_ℝ := real_inner_self_nonneg
  linarith

/-- `n ≤ d + dim ker Q`. -/
theorem card_le_dim_add (hv : IsCode v) :
    Fintype.card V ≤ finrank ℝ E + finrank ℝ (kerMat (Qm ((negGraph v).adjMatrix ℝ))) := by
  let B : EuclideanSpace ℝ V →ₗ[ℝ] E :=
    { toFun := fun x => ∑ i, ofLp x i • v i
      map_add' := by
        intro x y
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [Finset.smul_sum, smul_smul] }
  have hrn := LinearMap.finrank_range_add_finrank_ker B
  have hr : finrank ℝ (LinearMap.range B) ≤ finrank ℝ E := Submodule.finrank_le _
  have hle : LinearMap.ker B ≤ kerMat (Qm ((negGraph v).adjMatrix ℝ)) := by
    intro x hx
    have hx0 : ∑ i, ofLp x i • v i = 0 := LinearMap.mem_ker.mp hx
    change Qm _ *ᵥ ofLp x = 0
    ext j
    have hj : (Qm ((negGraph v).adjMatrix ℝ) *ᵥ ofLp x) j =
        7 / 2 * ⟪v j, ∑ i, ofLp x i • v i⟫_ℝ := by
      simp only [mulVec, dotProduct, inner_sum, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gram_eq hv]
      ring
    rw [Pi.zero_apply, hj, hx0, inner_zero_right, mul_zero]
  have hk := Submodule.finrank_mono hle
  rw [finrank_euclideanSpace] at hrn
  omega

omit [DecidableEq V] in
/-- **(a)** The triangle-free bound for codes: a `{±1/7}`-code of `n ≥ 1129` unit vectors in a space
of dimension `d` whose graph of negative pairs is connected, triangle-free and of maximal degree
at most `9` has `3n + 4 ≤ 4d`, i.e. `n ≤ 4(d - 1)/3`. -/
theorem code_rung_triangle_free (hv : IsCode v) (hc : (negGraph v).Connected)
    (hn : 1129 ≤ Fintype.card V) (hΔ : ∀ i, (negGraph v).degree i ≤ 9)
    (htf : KClass.TriFree (negGraph v)) :
    3 * Fintype.card V + 4 ≤ 4 * finrank ℝ E := by
  classical
  have h1 := card_le_dim_add hv
  have h2 := finrank_kerQ_le ((negGraph v).adjMatrix ℝ)
  have h3 := KClass.rung_triangle_free (negGraph v) (hQ_of_code hv) hc hn hΔ htf
  have h1' : (Fintype.card V : ℝ) ≤ finrank ℝ E +
      finrank ℝ (kerMat (Qm ((negGraph v).adjMatrix ℝ))) := by exact_mod_cast h1
  have h2' : (finrank ℝ (kerMat (Qm ((negGraph v).adjMatrix ℝ))) : ℝ) ≤
      finrank ℝ (CubicBound.eig3 ((negGraph v).adjMatrix ℝ)) + 1 := by exact_mod_cast h2
  have h4 : ((3 * Fintype.card V + 4 : ℕ) : ℝ) ≤ ((4 * finrank ℝ E : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h4

omit [DecidableEq V] in
theorem code_rung_triangle_free_floor (hv : IsCode v) (hc : (negGraph v).Connected)
    (hn : 1129 ≤ Fintype.card V) (hΔ : ∀ i, (negGraph v).degree i ≤ 9)
    (htf : KClass.TriFree (negGraph v)) :
    Fintype.card V ≤ 4 * (finrank ℝ E - 1) / 3 := by
  classical
  have h := code_rung_triangle_free hv hc hn hΔ htf
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

end Lines

end EquiangularSeventh.GramBridge
