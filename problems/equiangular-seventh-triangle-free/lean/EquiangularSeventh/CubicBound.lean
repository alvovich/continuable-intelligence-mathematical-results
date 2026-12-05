import Mathlib

/-!
# A local cubic bound for the multiplicity of the eigenvalue 3

For a symmetric real matrix `A` let `eig3 A` be the space of `x` with
`A x = 3 x` in `EuclideanSpace ℝ V`. If `Q` is symmetric and fixes every such `x`, then
`dim ≤ ∑ v, (Qᵀ Q) v v` (Bessel). With `Q = (A + 3)(A - c) / (6 (3 - c))` and the local norm bound
`‖A z‖ ≤ 3 ‖z‖` for the columns `z` of `A - c`, this gives the cubic bound.
-/

namespace EquiangularSeventh.CubicBound

open Matrix Module WithLp
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The eigenspace of the eigenvalue `3`. -/
def eig3 (A : Matrix V V ℝ) : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x | A *ᵥ ofLp x = (3 : ℝ) • ofLp x}
  add_mem' {x y} hx hy := by
    change A *ᵥ ofLp (x + y) = (3 : ℝ) • ofLp (x + y)
    change A *ᵥ ofLp x = (3 : ℝ) • ofLp x at hx
    change A *ᵥ ofLp y = (3 : ℝ) • ofLp y at hy
    rw [ofLp_add, mulVec_add, smul_add, hx, hy]
  zero_mem' := by simp
  smul_mem' a x hx := by
    change A *ᵥ ofLp (a • x) = (3 : ℝ) • ofLp (a • x)
    change A *ᵥ ofLp x = (3 : ℝ) • ofLp x at hx
    rw [ofLp_smul, mulVec_smul, hx, smul_comm]

/-- The column `v` of a matrix. -/
def col (M : Matrix V V ℝ) (v : V) : V → ℝ := fun w => M w v

omit [DecidableEq V] in
theorem col_dot (M N : Matrix V V ℝ) (v : V) : col M v ⬝ᵥ col N v = (Mᵀ * N) v v := by
  classical
  simp [col, dotProduct, mul_apply]

omit [DecidableEq V] in
theorem col_mul (M N : Matrix V V ℝ) (v : V) : col (M * N) v = M *ᵥ col N v := by
  classical
  ext w
  simp [col, mul_apply, mulVec, dotProduct]

omit [DecidableEq V] in
/-- **Bessel.** A symmetric matrix fixing the eigenspace bounds its dimension by a trace. -/
theorem finrank_le (A Q : Matrix V V ℝ) (hQ : Qᵀ = Q)
    (hfix : ∀ g : V → ℝ, A *ᵥ g = (3 : ℝ) • g → Q *ᵥ g = g) :
    (finrank ℝ (eig3 A) : ℝ) ≤ ∑ v, (Qᵀ * Q) v v := by
  classical
  classical
  set b := stdOrthonormalBasis ℝ (eig3 A)
  set f : Fin (finrank ℝ (eig3 A)) → EuclideanSpace ℝ V := fun i => ((b i : eig3 A) :
    EuclideanSpace ℝ V) with hf
  have ho : Orthonormal ℝ f := b.orthonormal.comp_linearIsometry (eig3 A).subtypeₗᵢ
  set x : V → EuclideanSpace ℝ V := fun v => toLp 2 (col Q v) with hx
  have hmem : ∀ i, A *ᵥ ofLp (f i) = (3 : ℝ) • ofLp (f i) := fun i => (b i).2
  have hinner : ∀ i v, ⟪f i, x v⟫_ℝ = ofLp (f i) v := by
    intro i v
    have h1 : Q *ᵥ ofLp (f i) = ofLp (f i) := hfix _ (hmem i)
    have h2 : ⟪f i, x v⟫_ℝ = ∑ w, Q v w * ofLp (f i) w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [hx, col, dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun w _ => ?_
      have : Q w v = Q v w := by
        rw [← transpose_apply Q v w, hQ]
      rw [this]
    rw [h2]
    have h3 := congrFun h1 v
    simpa [mulVec, dotProduct] using h3
  have hbes : ∀ v, ∑ i, ⟪f i, x v⟫_ℝ ^ 2 ≤ ‖x v‖ ^ 2 := by
    intro v
    have := ho.sum_inner_products_le (x := x v) (s := Finset.univ)
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hnorm : ∀ v, ‖x v‖ ^ 2 = (Qᵀ * Q) v v := by
    intro v
    rw [EuclideanSpace.real_norm_sq_eq, ← col_dot]
    simp [hx, dotProduct, sq]
  have hone : ∀ i, ∑ v, ofLp (f i) v ^ 2 = 1 := by
    intro i
    have h1 : ‖f i‖ = 1 := ho.1 i
    have h2 := EuclideanSpace.real_norm_sq_eq (f i)
    rw [h1, one_pow] at h2
    rw [h2]
  calc (finrank ℝ (eig3 A) : ℝ) = ∑ _i : Fin (finrank ℝ (eig3 A)), (1 : ℝ) := by simp
    _ = ∑ i, ∑ v, ofLp (f i) v ^ 2 := by simp only [hone]
    _ = ∑ v, ∑ i, ⟪f i, x v⟫_ℝ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [hinner]
    _ ≤ ∑ v, ‖x v‖ ^ 2 := Finset.sum_le_sum fun v _ => hbes v
    _ = ∑ v, (Qᵀ * Q) v v := by simp only [hnorm]

/-- The polynomial `(A + 3)(A - c) / (6 (3 - c))`. -/
noncomputable def cubicQ (A : Matrix V V ℝ) (c : ℝ) : Matrix V V ℝ :=
  (1 / (6 * (3 - c))) • ((A + (3 : ℝ) • 1) * (A - c • 1))

theorem cubicQ_transpose (A : Matrix V V ℝ) (hA : Aᵀ = A) (c : ℝ) :
    (cubicQ A c)ᵀ = cubicQ A c := by
  have hA3 : Commute (A + (3 : ℝ) • 1) A :=
    (Commute.refl A).add_left ((Commute.one_left A).smul_left 3)
  have hA3c : Commute (A + (3 : ℝ) • 1) (c • 1) :=
    ((Commute.one_right A).smul_right c).add_left
      (((Commute.one_right (1 : Matrix V V ℝ)).smul_right c).smul_left 3)
  have h : (A + (3 : ℝ) • 1) * (A - c • 1) = (A - c • 1) * (A + (3 : ℝ) • 1) :=
    (hA3.sub_right hA3c).eq
  rw [cubicQ, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, hA,
    ← h]

theorem cubicQ_fix (A : Matrix V V ℝ) {c : ℝ} (hc : c ≠ 3) (g : V → ℝ)
    (hg : A *ᵥ g = (3 : ℝ) • g) : cubicQ A c *ᵥ g = g := by
  have h3 : (3 : ℝ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have h1 : (A - c • 1) *ᵥ g = (3 - c) • g := by
    rw [sub_mulVec, hg, smul_mulVec, one_mulVec, sub_smul]
  have h2 : (A + (3 : ℝ) • 1) *ᵥ ((3 - c) • g) = (6 * (3 - c)) • g := by
    rw [add_mulVec, mulVec_smul, hg, smul_mulVec, one_mulVec, smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  rw [cubicQ, smul_mulVec, ← mulVec_mulVec, h1, h2, smul_smul, one_div,
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) h3), one_smul]

/-- The local estimate at one vertex. -/
theorem diag_le (A : Matrix V V ℝ) (hA : Aᵀ = A) (c : ℝ) (v : V)
    (h : (A *ᵥ col (A - c • 1) v) ⬝ᵥ (A *ᵥ col (A - c • 1) v) ≤
      9 * (col (A - c • 1) v ⬝ᵥ col (A - c • 1) v)) :
    ((cubicQ A c)ᵀ * cubicQ A c) v v ≤
      (1 / (6 * (3 - c))) ^ 2 * (6 * ((A * A * A) v v - 2 * c * (A * A) v v + c ^ 2 * A v v) +
        18 * ((A * A) v v - 2 * c * A v v + c ^ 2)) := by
  set M : Matrix V V ℝ := A - c • 1 with hM
  set z := col M v with hz
  set k : ℝ := 1 / (6 * (3 - c)) with hk
  have hMt : Mᵀ = M := by
    rw [hM, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hA]
  have hcol : col (cubicQ A c) v = k • (A *ᵥ z + (3 : ℝ) • z) := by
    have h1 : col (cubicQ A c) v = k • col ((A + (3 : ℝ) • 1) * M) v := by
      ext w
      simp only [col, cubicQ, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, hk, hM]
    rw [h1, col_mul, add_mulVec, smul_mulVec, one_mulVec]
  have hzz : z ⬝ᵥ z = (A * A) v v - 2 * c * A v v + c ^ 2 := by
    rw [hz, col_dot, hMt, hM]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, 
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring
  have hAz : (A *ᵥ z) ⬝ᵥ z = (A * A * A) v v - 2 * c * (A * A) v v + c ^ 2 * A v v := by
    rw [hz, ← col_mul, col_dot, transpose_mul, hMt, hA, hM]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, 
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
    ring
  have hexp : (A *ᵥ z + (3 : ℝ) • z) ⬝ᵥ (A *ᵥ z + (3 : ℝ) • z) =
      (A *ᵥ z) ⬝ᵥ (A *ᵥ z) + 6 * ((A *ᵥ z) ⬝ᵥ z) + 9 * (z ⬝ᵥ z) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm z (A *ᵥ z)]
    ring
  rw [← col_dot, hcol]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hexp, ← hAz, ← hzz]
  have hk2 : 0 ≤ k * k := mul_self_nonneg k
  nlinarith [h, hk2]

/-- **The cubic bound** for a symmetric matrix with zero diagonal. -/
theorem finrank_le_cubic (A : Matrix V V ℝ) (hA : Aᵀ = A) (hdiag : ∀ v, A v v = 0) {c : ℝ}
    (hc : c ≠ 3)
    (h : ∀ v, (A *ᵥ col (A - c • 1) v) ⬝ᵥ (A *ᵥ col (A - c • 1) v) ≤
      9 * (col (A - c • 1) v ⬝ᵥ col (A - c • 1) v)) :
    (finrank ℝ (eig3 A) : ℝ) ≤
      ∑ v, ((A * A * A) v v + (3 - 2 * c) * (A * A) v v + 3 * c ^ 2) / (6 * (3 - c) ^ 2) := by
  have h3 : (3 : ℝ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  refine (finrank_le A (cubicQ A c) (cubicQ_transpose A hA c)
    fun g hg => cubicQ_fix A hc g hg).trans
    (Finset.sum_le_sum fun v _ => (diag_le A hA c v (h v)).trans (le_of_eq ?_))
  rw [hdiag]
  field_simp
  ring

omit [DecidableEq V] in
/-- **The cubic bound for graphs.** If every vector supported on a closed neighbourhood satisfies
`‖A z‖ ≤ 3 ‖z‖`, the multiplicity of `3` is at most
`∑ v, ((A³) v v + (3 - 2 c) deg v + 3 c²) / (6 (3 - c)²)`, where `(A³) v v` is twice the number
of triangles at `v`. -/
theorem graph_bound (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} (hc : c ≠ 3)
    (hloc : ∀ v (z : V → ℝ), (∀ u, z u ≠ 0 → u = v ∨ G.Adj v u) →
      (G.adjMatrix ℝ *ᵥ z) ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 9 * (z ⬝ᵥ z)) :
    (finrank ℝ (eig3 (G.adjMatrix ℝ)) : ℝ) ≤
      ∑ v, ((G.adjMatrix ℝ * G.adjMatrix ℝ * G.adjMatrix ℝ) v v + (3 - 2 * c) * G.degree v +
        3 * c ^ 2) / (6 * (3 - c) ^ 2) := by
  classical
  have hdiag : ∀ v, G.adjMatrix ℝ v v = 0 := fun v => by
    simp [SimpleGraph.adjMatrix_apply]
  have h := finrank_le_cubic (G.adjMatrix ℝ) (SimpleGraph.transpose_adjMatrix G) hdiag hc
    fun v => hloc v _ fun u hu => by
      by_cases huv : u = v
      · exact Or.inl huv
      · right
        have h1 : G.adjMatrix ℝ u v ≠ 0 := by
          simpa [col, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, huv] using hu
        rw [SimpleGraph.adjMatrix_apply] at h1
        by_contra h2
        exact h1 (if_neg fun h3 => h2 h3.symm)
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
  rw [SimpleGraph.adjMatrix_mul_self_apply_self]

omit [DecidableEq V] in
/-- At `c = 0`: the multiplicity of `3` is at most `∑ v, ((A³) v v + 3 deg v) / 54`. -/
theorem graph_bound_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (hloc : ∀ v (z : V → ℝ), (∀ u, z u ≠ 0 → u = v ∨ G.Adj v u) →
      (G.adjMatrix ℝ *ᵥ z) ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 9 * (z ⬝ᵥ z)) :
    (finrank ℝ (eig3 (G.adjMatrix ℝ)) : ℝ) ≤
      ∑ v, ((G.adjMatrix ℝ * G.adjMatrix ℝ * G.adjMatrix ℝ) v v + 3 * G.degree v) / 54 := by
  classical
  refine (graph_bound G (c := 0) (by norm_num) hloc).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun v _ => ?_
  norm_num

section Ball

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ball of radius two around `v`. -/
def InBall2 (v u : V) : Prop :=
  u = v ∨ G.Adj v u ∨ ∃ w, G.Adj v w ∧ G.Adj w u

omit [DecidableEq V] in
theorem sym_dot {A : Matrix V V ℝ} (hA : Aᵀ = A) (u w : V → ℝ) :
    u ⬝ᵥ (A *ᵥ w) = (A *ᵥ u) ⬝ᵥ w := by
  classical
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

omit [DecidableEq V] in
/-- A nonnegative matrix: the quadratic form is bounded below by minus the bound above. -/
theorem quad_lower (v : V)
    (hball : ∀ y : V → ℝ, (∀ u, y u ≠ 0 → InBall2 G v u) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y))
    (y : V → ℝ) (hy : ∀ u, y u ≠ 0 → InBall2 G v u) :
    -(3 * (y ⬝ᵥ y)) ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
  classical
  set A := G.adjMatrix ℝ with hAdef
  set a : V → ℝ := fun u => |y u| with ha
  have hA0 : ∀ u w, 0 ≤ A u w := fun u w => by
    rw [hAdef, SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have h1 := hball a fun u hu => hy u fun h => hu (by simp [ha, h])
  have haa : a ⬝ᵥ a = y ⬝ᵥ y := by
    simp only [ha, dotProduct, abs_mul_abs_self]
  have hsum : 0 ≤ y ⬝ᵥ (A *ᵥ y) + a ⬝ᵥ (A *ᵥ a) := by
    have e : y ⬝ᵥ (A *ᵥ y) + a ⬝ᵥ (A *ᵥ a) =
        ∑ u, ∑ w, A u w * (y u * y w + |y u * y w|) := by
      simp only [ha, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, abs_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [e]
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => ?_
    exact mul_nonneg (hA0 u w) (by linarith [neg_abs_le (y u * y w)])
  rw [haa] at h1
  linarith

omit [DecidableEq V] in
/-- **From the ball to the column bound.** If the largest eigenvalue of `A` on every ball of radius
two is at most `3` (in Rayleigh form), then `‖A z‖ ≤ 3 ‖z‖` for every `z` supported on a closed
neighbourhood. -/
theorem norm_le_of_ball (v : V)
    (hball : ∀ y : V → ℝ, (∀ u, y u ≠ 0 → InBall2 G v u) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y))
    (z : V → ℝ) (hz : ∀ u, z u ≠ 0 → u = v ∨ G.Adj v u) :
    (G.adjMatrix ℝ *ᵥ z) ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ 9 * (z ⬝ᵥ z) := by
  classical
  set A := G.adjMatrix ℝ with hAdef
  have hA : Aᵀ = A := SimpleGraph.transpose_adjMatrix G
  have hzb : ∀ u, z u ≠ 0 → InBall2 G v u := fun u hu => by
    rcases hz u hu with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hyb : ∀ u, (A *ᵥ z) u ≠ 0 → InBall2 G v u := by
    intro u hu
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have h1 : A u w ≠ 0 := left_ne_zero_of_mul hw
    have h2 : z w ≠ 0 := right_ne_zero_of_mul hw
    have h3 : G.Adj u w := by
      by_contra h
      apply h1
      rw [hAdef, SimpleGraph.adjMatrix_apply, if_neg h]
    rcases hz w h2 with rfl | h4
    · exact Or.inr (Or.inl h3.symm)
    · exact Or.inr (Or.inr ⟨w, h4, h3.symm⟩)
  set x : V → ℝ := (3 : ℝ) • z with hx
  set y : V → ℝ := A *ᵥ z with hy
  have hp : ∀ u, (x + y) u ≠ 0 → InBall2 G v u := by
    intro u hu
    by_cases h : z u = 0
    · refine hyb u fun h' => hu ?_
      have hx0 : x u = 0 := by rw [hx, Pi.smul_apply, h, smul_zero]
      change x u + y u = 0
      rw [hx0, zero_add]
      exact h'
    · exact hzb u h
  have hq : ∀ u, (x - y) u ≠ 0 → InBall2 G v u := by
    intro u hu
    by_cases h : z u = 0
    · refine hyb u fun h' => hu ?_
      have hx0 : x u = 0 := by rw [hx, Pi.smul_apply, h, smul_zero]
      change x u - y u = 0
      rw [hx0, zero_sub, neg_eq_zero]
      exact h'
    · exact hzb u h
  have hup := hball (x + y) hp
  have hlow := quad_lower G v hball (x - y) hq
  have hs : z ⬝ᵥ (A *ᵥ (A *ᵥ z)) = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := sym_dot hA z (A *ᵥ z)
  have hc : (A *ᵥ z) ⬝ᵥ z = z ⬝ᵥ (A *ᵥ z) := dotProduct_comm _ _
  simp only [hx, hy, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_add,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hup hlow
  rw [hs, hc] at hup hlow
  nlinarith [hup, hlow]

omit [DecidableEq V] in
/-- **The cubic bound from balls of radius two.** -/
theorem graph_bound_ball {c : ℝ} (hc : c ≠ 3)
    (hball : ∀ v (y : V → ℝ), (∀ u, y u ≠ 0 → InBall2 G v u) →
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 3 * (y ⬝ᵥ y)) :
    (finrank ℝ (eig3 (G.adjMatrix ℝ)) : ℝ) ≤
      ∑ v, ((G.adjMatrix ℝ * G.adjMatrix ℝ * G.adjMatrix ℝ) v v + (3 - 2 * c) * G.degree v +
        3 * c ^ 2) / (6 * (3 - c) ^ 2) :=
  graph_bound G hc fun v z hz => norm_le_of_ball G v (hball v) z hz

end Ball

end EquiangularSeventh.CubicBound
