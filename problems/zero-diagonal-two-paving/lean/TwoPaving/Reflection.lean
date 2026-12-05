import TwoPaving.Contraction

set_option autoImplicit false

/-!
# Reflections with zero diagonal, and the dilation

`exists_partition_reflection`: for a Hermitian unitary `R` with zero diagonal the indices split into
two sets `T` and `Tᶜ` such that the diagonal blocks of `1 + R` and of `1 - R` are positive definite.
`exists_dilation`: a Hermitian contraction with zero diagonal is the upper left corner of a
Hermitian unitary of twice the order with zero diagonal (Casazza, Edidin, Kalra, Paulsen).
-/

namespace TwoPaving

open Matrix Module
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Projections -/

/-- Let `Q` be an orthogonal projection, `R` a set of indices with `card R = rank Q` and `Q_R`
positive definite. Then the complementary block of `1 - Q` is positive definite. -/
lemma posDef_compl {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) {p : ι → Prop}
    [DecidablePred p] (hcard : Fintype.card {i // p i} = Q.rank)
    (hp : (Q.submatrix (fun i : {i // p i} => (i : ι)) (fun i : {i // p i} => (i : ι))).PosDef) :
    ((1 - Q).submatrix (fun i : {i // ¬ p i} => (i : ι))
      (fun i : {i // ¬ p i} => (i : ι))).PosDef := by
  have hQ' : Qᴴ = Q := hQ
  have hsub : ∀ (M : Matrix ι ι ℂ), Mᴴ * M = M → ∀ q : ι → Prop,
      M.submatrix (fun i : {i // q i} => (i : ι)) (fun i : {i // q i} => (i : ι)) =
      (M.submatrix id fun i : {i // q i} => (i : ι))ᴴ *
        M.submatrix id fun i : {i // q i} => (i : ι) := by
    intro M hM q
    conv_lhs => rw [← hM]
    rfl
  have hQ1 : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
    rw [conjTranspose_sub, conjTranspose_one, hQ', sub_mul, one_mul, mul_sub, mul_one, hQQ,
      sub_self, sub_zero]
  -- the columns of `Q` with indices in `p` span the range of `Q`
  set C := Q.submatrix id fun i : {i // p i} => (i : ι) with hC
  have hCr : C.rank = Q.rank := by
    rw [← rank_conjTranspose_mul_self, ← hsub Q (by rw [hQ', hQQ]) p, ← hcard]
    exact rank_of_isUnit _ hp.isUnit
  have hspan : LinearMap.range C.mulVecLin = LinearMap.range Q.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ hCr
    rw [range_mulVecLin, range_mulVecLin]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  rw [hsub _ hQ1]
  refine PosDef.conjTranspose_mul_self _ ?_
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  -- extend `y` by zero
  set x : ι → ℂ := fun i => if h : ¬ p i then y ⟨i, h⟩ else 0 with hx
  have hxp : ∀ i, p i → x i = 0 := fun i hi => by simp [hx, hi]
  have hxy : (1 - Q) *ᵥ x = 0 := by
    rw [← hy, mulVecLin_apply]
    funext k
    simp only [mulVec, dotProduct, submatrix_apply, id]
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    rw [Finset.sum_eq_zero fun i _ => by rw [hxp i i.2, mul_zero], zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hx, i.2]
  have hQx : Q *ᵥ x = x := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hxy
    exact hxy.symm
  obtain ⟨c, hc⟩ : x ∈ LinearMap.range C.mulVecLin := by
    rw [hspan]
    exact ⟨x, hQx⟩
  rw [mulVecLin_apply] at hc
  have h0 : star x ⬝ᵥ x = 0 := by
    have e1 : star x ⬝ᵥ x = star x ⬝ᵥ (C *ᵥ c) := by rw [hc]
    rw [e1, dotProduct_mulVec]
    have e2 : star x ᵥ* C = 0 := by
      have e3 : star x ᵥ* Q = star x := by
        rw [← hQ', ← star_mulVec, hQx]
      funext i
      have e4 := congrFun e3 (i : ι)
      rw [Pi.star_apply, hxp i i.2, star_zero] at e4
      exact e4
    rw [e2, zero_dotProduct]
  have hx0 : x = 0 := dotProduct_star_self_eq_zero.mp h0
  funext i
  have := congrFun hx0 (i : ι)
  simpa [hx, i.2] using this

/-! ## Reflections -/

/-- A Hermitian unitary matrix `R` with zero diagonal: the indices split into two sets such that
the diagonal blocks of `1 + R` and `1 - R` are positive definite. -/
theorem exists_partition_reflection {R : Matrix ι ι ℂ} (hR : R.IsHermitian) (hRR : R * R = 1)
    (hd : ∀ i, R i i = 0) :
    ∃ t : ι → Fin 2, ∀ c,
      ((1 + R).submatrix (fun i : {i // t i = c} => (i : ι))
        (fun i : {i // t i = c} => (i : ι))).PosDef ∧
      ((1 - R).submatrix (fun i : {i // t i = c} => (i : ι))
        (fun i : {i // t i = c} => (i : ι))).PosDef := by
  have hR' : Rᴴ = R := hR
  set Q : Matrix ι ι ℂ := (1 / 2 : ℝ) • (1 + R) with hQdef
  have hQ : Q.IsHermitian := by
    rw [Matrix.IsHermitian, hQdef, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hR',
      star_trivial]
  have hQQ : Q * Q = Q := by
    rw [hQdef, smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one, hRR, add_comm R 1,
      ← two_smul ℝ (1 + R), smul_smul]
    norm_num
  have hQ1 : 1 - Q = (1 / 2 : ℝ) • (1 - R) := by
    have : (1 : Matrix ι ι ℂ) = (1 / 2 : ℝ) • (1 + 1 : Matrix ι ι ℂ) := by
      rw [← two_smul ℝ (1 : Matrix ι ι ℂ), smul_smul]
      norm_num
    rw [hQdef]
    nth_rewrite 1 [this]
    rw [← smul_sub]
    congr 1
    abel
  have hQ1Q : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hQQ, sub_self, sub_zero]
  have hpsd : Q.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self Q
    rwa [hQ.eq, hQQ] at this
  have hpsd1 : (1 - Q).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (1 - Q)
    rwa [conjTranspose_sub, conjTranspose_one, hQ.eq, hQ1Q] at this
  have hdiag : ∀ i, Q i i = 1 / 2 := by
    intro i
    rw [hQdef, Matrix.smul_apply, Matrix.add_apply, one_apply_eq, hd, add_zero]
    simp
  obtain ⟨t, ht⟩ := exists_partition 2 hpsd hpsd1 (fun i => by rw [hdiag]; norm_num)
  -- the rank is the trace
  have htr : (Fintype.card ι : ℝ) / 2 ≤ Q.rank ∧ (Fintype.card ι : ℝ) / 2 ≤ (1 - Q).rank := by
    have e1 := trace_le_rank hpsd hpsd1
    have e2 := trace_le_rank hpsd1 (by rwa [sub_sub_cancel])
    have e3 : Q.trace = (Fintype.card ι : ℂ) / 2 := by
      rw [trace, Finset.sum_congr rfl fun i _ => (diag_apply Q i).trans (hdiag i)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    have e4 : Q.trace.re = (Fintype.card ι : ℝ) / 2 := by
      rw [e3, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [trace_sub, trace_one, Complex.sub_re, Complex.natCast_re, e4] at e2
    rw [e4] at e1
    exact ⟨e1, by linarith⟩
  have hsum : Q.rank + (1 - Q).rank ≤ Fintype.card ι := by
    have := rank_add_rank_le_card_of_mul_eq_zero (A := Q) (B := 1 - Q)
      (by rw [mul_sub, mul_one, hQQ, sub_self])
    exact this
  have hle : ∀ c, Fintype.card {i // t i = c} ≤ Q.rank := by
    intro c
    rw [← rank_of_isUnit _ (ht c).isUnit]
    have e1 : Q.submatrix (fun i : {i // t i = c} => (i : ι)) (fun i : {i // t i = c} => (i : ι)) =
        (1 : Matrix ι ι ℂ).submatrix (fun i : {i // t i = c} => (i : ι)) id * Q *
          (1 : Matrix ι ι ℂ).submatrix id (fun i : {i // t i = c} => (i : ι)) := by
      ext i j
      simp [mul_apply, one_apply]
    rw [e1]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hcard : Fintype.card {i // t i = 0} + Fintype.card {i // t i = 1} = Fintype.card ι := by
    have e1 := Finset.card_eq_sum_card_fiberwise (f := t) (s := Finset.univ) (t := Finset.univ)
      fun i _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [Fin.sum_univ_two, Finset.card_univ] at e1
    rw [Fintype.card_subtype, Fintype.card_subtype, e1]
  have hrank : ∀ c, Fintype.card {i // t i = c} = Q.rank := by
    have h1 : (Fintype.card ι : ℝ) ≤ 2 * (1 - Q).rank := by linarith [htr.2]
    have h2 : Fintype.card ι ≤ 2 * (1 - Q).rank := by exact_mod_cast h1
    have h3 := hle 0
    have h4 := hle 1
    intro c
    fin_cases c
    · change Fintype.card {i // t i = 0} = _
      omega
    · change Fintype.card {i // t i = 1} = _
      omega
  have hother : ∀ c, ((1 - Q).submatrix (fun i : {i // t i = c} => (i : ι))
        (fun i : {i // t i = c} => (i : ι))).PosDef := by
    intro c
    have h1 := posDef_compl hQ hQQ (p := fun i => t i = c + 1) (hrank _) (ht _)
    have hiff : ∀ i, t i = c ↔ ¬ t i = c + 1 := by
      have h : ∀ a b : Fin 2, a = b ↔ ¬ a = b + 1 := by decide
      exact fun i => h (t i) c
    exact h1.submatrix (e := fun i : {i // t i = c} => ⟨i, (hiff i).mp i.2⟩)
      fun a b h => Subtype.ext (Subtype.mk.inj h)
  have htwo : ∀ M : Matrix ι ι ℂ, M = (2 : ℝ) • ((1 / 2 : ℝ) • M) := fun M => by
    rw [smul_smul]
    norm_num
  refine ⟨t, fun c => ⟨?_, ?_⟩⟩
  · rw [htwo (1 + R)]
    exact (ht c).smul (two_pos (α := ℝ))
  · rw [htwo (1 - R), ← hQ1]
    exact (hother c).smul (two_pos (α := ℝ))

/-! ## The dilation -/

/-- A Hermitian contraction `A` with zero diagonal is the upper left corner of the matrix
`[[A, S], [S, -A]]` with `S = √(1 - A²)`: a Hermitian unitary with zero diagonal. -/
theorem exists_dilation {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (h1 : ‖A‖ ≤ 1)
    (hd : ∀ i, A i i = 0) :
    ∃ R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ, R.IsHermitian ∧ R * R = 1 ∧ (∀ i, R i i = 0) ∧
      ∀ i j, R (Sum.inl i) (Sum.inl j) = A i j := by
  have hA' : IsSelfAdjoint A := hA
  set S : Matrix ι ι ℂ := cfc (fun x : ℝ => √(1 - x * x)) A with hS
  have hSH : Sᴴ = S := IsSelfAdjoint.cfc (f := fun x : ℝ => √(1 - x * x)) (a := A)
  have hSS : S * S = 1 - A * A := by
    have hc : ContinuousOn (fun x : ℝ => √(1 - x * x)) (spectrum ℝ A) := by fun_prop
    rw [hS, ← cfc_mul _ _ A hc hc]
    have e1 : cfc (fun x : ℝ => √(1 - x * x) * √(1 - x * x)) A =
        cfc (fun x : ℝ => 1 - x * x) A := by
      rcases isEmpty_or_nonempty ι with h | h
      · exact Subsingleton.elim _ _
      refine cfc_congr fun x hx => Real.mul_self_sqrt ?_
      have hx1 : ‖x‖ ≤ ‖A‖ := spectrum.norm_le_norm_of_mem hx
      have hx2 := abs_le.mp ((Real.norm_eq_abs x ▸ hx1).trans h1)
      nlinarith [hx2.1, hx2.2]
    rw [e1, cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => x * x) A, cfc_const_one ℝ A,
      cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) A, cfc_id' ℝ A]
  have hcomm : A * S = S * A := by
    have e1 := cfc_commute_cfc (fun x : ℝ => x) (fun x : ℝ => √(1 - x * x)) A
    rw [cfc_id' ℝ A] at e1
    exact e1
  refine ⟨fromBlocks A S S (-A), ?_, ?_, ?_, fun i j => rfl⟩
  · rw [Matrix.IsHermitian, fromBlocks_conjTranspose, hSH, conjTranspose_neg, hA.eq]
  · rw [fromBlocks_multiply, hSS, hcomm, mul_neg, neg_mul, neg_mul_neg, hcomm, add_neg_cancel,
      add_sub_cancel, sub_add_cancel, fromBlocks_one]
  · rintro (i | i)
    · exact hd i
    · simp [hd i]

end TwoPaving
