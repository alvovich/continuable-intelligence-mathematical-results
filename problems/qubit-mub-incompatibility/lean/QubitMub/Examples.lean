import QubitMub.Main

/-!
# Pairs of bases with prescribed overlaps

Rank-one projective measurements are the measurements of bases; pairs with exactly two and exactly
three overlaps above `1 / √2` in dimension three, and pairs of the two classes of `StatementEvery`
in dimensions three, four and five.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

variable {d : ℕ}

/-- A Hermitian idempotent matrix of rank one is `|w⟩⟨w|`. -/
theorem exists_vecMulVec_of_rank_one {P : Matrix (Fin d) (Fin d) ℂ} (hH : P.IsHermitian)
    (hP : P * P = P) (hr : P.rank = 1) : ∃ w : Fin d → ℂ, P = vecMulVec w (star w) := by
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hr
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hPv : P *ᵥ v = v := by
    obtain ⟨y, rfl⟩ := hv
    rw [mulVecLin_apply, mulVec_mulVec, hP]
  have hn : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.2 hv0'
  obtain ⟨hn1, hn2⟩ := Complex.pos_iff.1 hn
  set n : ℝ := (star v ⬝ᵥ v).re with hndef
  have hnn : star v ⬝ᵥ v = (n : ℂ) := Complex.ext rfl (by rw [← hn2, ofReal_im])
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn1.ne'
  have hs : ((√n : ℝ) : ℂ) * ((√n : ℝ) : ℂ) = n := by
    rw [← ofReal_mul, Real.mul_self_sqrt hn1.le]
  have hs0 : ((√n : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero]
    exact (Real.sqrt_pos.2 hn1).ne'
  refine ⟨((√n : ℝ) : ℂ)⁻¹ • v, ext_of_mulVec_single fun k => ?_⟩
  obtain ⟨c, hc⟩ := hspan ⟨P *ᵥ Pi.single k 1, ⟨_, rfl⟩⟩
  have hc' : c • v = P *ᵥ Pi.single k 1 := congrArg Subtype.val hc
  have hd : star v ⬝ᵥ (P *ᵥ Pi.single k 1) = star v ⬝ᵥ Pi.single k 1 := by
    rw [dotProduct_mulVec, ← hH.eq, ← star_mulVec, hPv]
  rw [← hc', dotProduct_smul, hnn, smul_eq_mul] at hd
  have hcv : c = (star v ⬝ᵥ Pi.single k 1) / n := by
    rw [← hd, mul_div_cancel_right₀ _ hn0]
  rw [← hc', hcv, star_smul, vecMulVec_mulVec, smul_dotProduct, star_def, map_inv₀, conj_ofReal]
  ext l
  simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [← hs]
  field_simp

/-- An orthonormal family of `d` vectors is an orthonormal basis. -/
theorem exists_basis_of_orthonormal (v : Fin d → EuclideanSpace ℂ (Fin d))
    (hv : Orthonormal ℂ v) : ∃ b : Bases d, ∀ j, b j = v j := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin d)) (ι := Fin d) (by simp) (v := v) (s := Set.univ)
    (hv.comp _ Subtype.val_injective)
  exact ⟨b, fun j => hb j (Set.mem_univ j)⟩

/-- Every family of `d` rank-one projections of `ℂ^d` with sum `1` is the measurement of an
orthonormal basis. -/
theorem exists_basis_of_projections (P : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ i, (P i).IsHermitian) (hP : ∀ i, P i * P i = P i) (hr : ∀ i, (P i).rank = 1)
    (hs : ∑ i, P i = 1) : ∃ a : Bases d, measurement a = P := by
  choose w hw using fun i => exists_vecMulVec_of_rank_one (hH i) (hP i) (hr i)
  set V : Matrix (Fin d) (Fin d) ℂ := fun i j => w j i with hV
  have hVV : V * Vᴴ = 1 := by
    rw [← hs]
    ext k l
    rw [Matrix.sum_apply, mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i, vecMulVec_apply]
    rfl
  have hVV' := mul_eq_one_comm.1 hVV
  have ho : Orthonormal ℂ fun j => (WithLp.toLp 2 (w j) : EuclideanSpace ℂ (Fin d)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    have h := congrFun (congrFun hVV' i) j
    rw [mul_apply, one_apply] at h
    exact h
  obtain ⟨b, hb⟩ := exists_basis_of_orthonormal _ ho
  refine ⟨b, funext fun i => ?_⟩
  rw [measurement, hb i, hw i]

/-- The measurement of a basis consists of rank-one projections with sum `1`. -/
theorem measurement_projection (a : Bases d) : (∀ i, (measurement a i).IsHermitian) ∧
    (∀ i, measurement a i * measurement a i = measurement a i) ∧
    (∀ i, (measurement a i).rank = 1) ∧ ∑ i, measurement a i = 1 := by
  have hself : ∀ i, star (a i).ofLp ⬝ᵥ (a i).ofLp = 1 := fun i => by
    have h := coord_self a i i
    rwa [coord, if_pos rfl] at h
  refine ⟨isHermitian_measurement a, fun i => ?_, fun i => ?_, sum_measurement a⟩
  · rw [measurement, vecMulVec_mul_vecMulVec, hself, one_smul]
  · refine le_antisymm (rank_vecMulVec_le _ _) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
    have h1 : measurement a i = 0 := by
      have h' : Module.finrank ℂ (measurement a i).mulVecLin.range = 0 := h
      have h'' := Submodule.finrank_eq_zero.1 h'
      refine ext_of_mulVec_single fun k => ?_
      rw [zero_mulVec]
      exact (Submodule.mem_bot ℂ).1 (h'' ▸ LinearMap.mem_range_self _ _)
    have h2 : measurement a i *ᵥ (a i).ofLp = (a i).ofLp := by
      rw [measurement_mulVec, coord, hself, one_smul]
    have h3 := hself i
    rw [← h2, h1, zero_mulVec, dotProduct_zero] at h3
    exact zero_ne_one h3

/-- A real orthogonal matrix is the overlap matrix of a pair of bases. -/
theorem exists_bases_of_orthogonal (U : Matrix (Fin d) (Fin d) ℝ) (hU : Uᵀ * U = 1) :
    ∃ a b : Bases d, ∀ i j, ‖⟪a i, b j⟫_ℂ‖ = |U i j| := by
  have ho : Orthonormal ℂ fun j =>
      (WithLp.toLp 2 fun i => ((U i j : ℝ) : ℂ) : EuclideanSpace ℂ (Fin d)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := congrFun (congrFun hU i) j
    rw [mul_apply, one_apply] at h
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    simp only [dotProduct, Pi.star_apply, star_def, conj_ofReal, ← ofReal_mul, ← ofReal_sum]
    simp only [transpose_apply] at h
    rw [h]
    split_ifs <;> simp
  obtain ⟨b, hb⟩ := exists_basis_of_orthonormal _ ho
  refine ⟨EuclideanSpace.basisFun (Fin d) ℂ, b, fun i j => ?_⟩
  rw [hb j, EuclideanSpace.basisFun_inner, norm_real, Real.norm_eq_abs]

theorem one_div_sqrt_two_bounds : 7 / 10 < 1 / √2 ∧ 1 / √2 < 71 / 100 := by
  have h1 : √2 < 10 / 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : 100 / 71 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- The reflection of `ℝ^d` in the space orthogonal to `v`. -/
noncomputable def reflectionMatrix (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

theorem reflectionMatrix_orthogonal {v : Fin d → ℝ} (hv : v ⬝ᵥ v ≠ 0) :
    (reflectionMatrix v)ᵀ * reflectionMatrix v = 1 := by
  have ht : (reflectionMatrix v)ᵀ = reflectionMatrix v := by
    rw [reflectionMatrix, transpose_sub, transpose_smul, transpose_vecMulVec, transpose_one]
  rw [ht, reflectionMatrix, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm,
    vecMulVec_mul_vecMulVec, one_mul, mul_one, one_mul, vecMulVec_smul, smul_smul]
  have e : 2 / (v ⬝ᵥ v) * (2 / (v ⬝ᵥ v)) * (v ⬝ᵥ v) = 2 * (2 / (v ⬝ᵥ v)) := by
    field_simp
  rw [e, two_mul, add_smul]
  abel

/-- The overlaps of the bases given by a reflection. -/
theorem exists_bases_of_reflection (v : Fin d → ℝ) {n : ℝ} (hn : v ⬝ᵥ v = n) (hn0 : n ≠ 0) :
    ∃ a b : Bases d, ∀ i j,
      ‖⟪a i, b j⟫_ℂ‖ = |(if i = j then 1 else 0) - 2 / n * (v i * v j)| := by
  obtain ⟨a, b, hab⟩ := exists_bases_of_orthogonal _ (reflectionMatrix_orthogonal (v := v)
    (by rwa [hn]))
  refine ⟨a, b, fun i j => ?_⟩
  rw [hab, reflectionMatrix, hn, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, one_apply,
    smul_eq_mul]

/-- A pair of bases of `ℂ³` with exactly two overlaps above `1 / √2`, all the others at most
`681 / 1000`. -/
theorem exists_twoLarge : ∃ a b : Bases 3,
    (∀ i j, 1 / √2 < ‖⟪a i, b j⟫_ℂ‖ ↔ (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) ∧
    ∀ i j, ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → ‖⟪a i, b j⟫_ℂ‖ ≤ 681 / 1000 := by
  obtain ⟨a, b, hab⟩ := exists_bases_of_reflection ![1, 1, 3] (n := 11)
    (by simp [dotProduct, Fin.sum_univ_three]; norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := one_div_sqrt_two_bounds
  have key : ∀ i j, ((i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) → 71 / 100 ≤ ‖⟪a i, b j⟫_ℂ‖) ∧
      (¬((i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) → ‖⟪a i, b j⟫_ℂ‖ ≤ 681 / 1000) := by
    intro i j
    rw [hab]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num [abs_div]
  refine ⟨a, b, fun i j => ⟨fun h => ?_, fun h => h2.trans_le ((key i j).1 h)⟩,
    fun i j h h' => (key i j).2 (not_or.2 ⟨h, h'⟩)⟩
  by_contra hne
  linarith [(key i j).2 hne]

/-- A pair of bases of `ℂ³` with exactly three overlaps above `1 / √2`, none of them `1`. -/
theorem exists_threeLarge : ∃ a b : Bases 3,
    (∀ i j, 1 / √2 < ‖⟪a i, b j⟫_ℂ‖ ↔ i = j) ∧ ∀ i j, ‖⟪a i, b j⟫_ℂ‖ < 1 := by
  obtain ⟨a, b, hab⟩ := exists_bases_of_reflection ![1, 1, 4] (n := 18)
    (by simp [dotProduct, Fin.sum_univ_three]; norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := one_div_sqrt_two_bounds
  have key : ∀ i j, (i = j → 71 / 100 ≤ ‖⟪a i, b j⟫_ℂ‖) ∧
      (i ≠ j → ‖⟪a i, b j⟫_ℂ‖ ≤ 7 / 10) ∧ ‖⟪a i, b j⟫_ℂ‖ < 1 := by
    intro i j
    rw [hab]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num [abs_div]
  refine ⟨a, b, fun i j => ⟨fun h => ?_, fun h => h2.trans_le ((key i j).1 h)⟩,
    fun i j => (key i j).2.2⟩
  by_contra hne
  linarith [(key i j).2.1 hne]

/-- A pair of bases of `ℂ⁴` with one overlap above `1 / √2` and below `1`, all the others at most
`697 / 1000`. -/
theorem exists_oneLarge_four : ∃ a b : Bases 4, 1 / √2 < ‖⟪a 0, b 0⟫_ℂ‖ ∧ ‖⟪a 0, b 0⟫_ℂ‖ < 1 ∧
    ∀ i j, ¬(i = 0 ∧ j = 0) → ‖⟪a i, b j⟫_ℂ‖ ≤ 697 / 1000 := by
  obtain ⟨a, b, hab⟩ := exists_bases_of_reflection ![1, 2, 2, 2] (n := 13)
    (by simp [dotProduct, Fin.sum_univ_four]; norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := one_div_sqrt_two_bounds
  refine ⟨a, b, h2.trans_le ?_, ?_, fun i j => ?_⟩ <;> rw [hab]
  · simp; norm_num [abs_div]
  · simp; norm_num [abs_div]
  · fin_cases i <;> fin_cases j <;> simp <;> norm_num [abs_div]

/-- A pair of bases of `ℂ⁵` with two overlaps above `1 / √2` and below `1`, all the others at most
`681 / 1000`. -/
theorem exists_twoLarge_five : ∃ a b : Bases 5, 1 / √2 < ‖⟪a 0, b 0⟫_ℂ‖ ∧
    1 / √2 < ‖⟪a 1, b 1⟫_ℂ‖ ∧ ‖⟪a 0, b 0⟫_ℂ‖ < 1 ∧ ‖⟪a 1, b 1⟫_ℂ‖ < 1 ∧
    ∀ i j, ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → ‖⟪a i, b j⟫_ℂ‖ ≤ 681 / 1000 := by
  obtain ⟨a, b, hab⟩ := exists_bases_of_reflection ![2, 2, 3, 3, 3] (n := 35)
    (by simp [dotProduct, Fin.sum_univ_five]; norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := one_div_sqrt_two_bounds
  refine ⟨a, b, h2.trans_le ?_, h2.trans_le ?_, ?_, ?_, fun i j => ?_⟩ <;> rw [hab]
  · simp; norm_num [abs_div]
  · simp; norm_num [abs_div]
  · simp; norm_num [abs_div]
  · simp; norm_num [abs_div]
  · fin_cases i <;> fin_cases j <;> simp <;> norm_num [abs_div]

end QubitMub
