import TwoPaving.Rado
import TwoPaving.Statement

set_option autoImplicit false

/-!
# Hermitian contractions and Rado-Horn partitions

`exists_partition`: if `0 ≤ Q ≤ 1` and all diagonal entries of `Q` are at least `1 / r`, then the
indices can be coloured with `r` colours such that all the diagonal blocks of `Q` are positive
definite.
-/

namespace TwoPaving

open Matrix Module
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Norm and order -/

omit [Fintype ι] in
lemma one_sub_submatrix {κ : Type*} [DecidableEq κ] (M : Matrix ι ι ℂ) {e : κ → ι}
    (he : Function.Injective e) : (1 - M).submatrix e e = 1 - M.submatrix e e := by
  rw [← submatrix_one e he]
  rfl

omit [Fintype ι] in
lemma one_add_submatrix {κ : Type*} [DecidableEq κ] (M : Matrix ι ι ℂ) {e : κ → ι}
    (he : Function.Injective e) : (1 + M).submatrix e e = 1 + M.submatrix e e := by
  rw [← submatrix_one e he]
  rfl

lemma posSemidef_one_sub {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (h : ‖M‖ ≤ 1) :
    (1 - M).PosSemidef := by
  have h1 : IsSelfAdjoint M := hM
  have h2 : M ≤ 1 := by
    refine h1.le_algebraMap_norm_self.trans ?_
    rw [← map_one (algebraMap ℝ (Matrix ι ι ℂ))]
    exact algebraMap_mono _ h
  exact Matrix.le_iff.mp h2

lemma norm_lt_one {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (h₁ : (1 - M).PosDef)
    (h₂ : (1 + M).PosDef) : ‖M‖ < 1 := by
  have hM' : IsSelfAdjoint M := hM
  have hev : ∀ i, -1 < hM.eigenvalues i ∧ hM.eigenvalues i < 1 := by
    intro i
    set v : ι → ℂ := ⇑(hM.eigenvectorBasis i) with hv
    have hv0 : v ≠ 0 := by
      intro h0
      apply hM.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      exact congrFun h0 j
    have hMv : M *ᵥ v = hM.eigenvalues i • v := hM.mulVec_eigenvectorBasis i
    have hpos : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.mpr hv0
    have e1 := h₁.dotProduct_mulVec_pos hv0
    have e2 := h₂.dotProduct_mulVec_pos hv0
    rw [sub_mulVec, one_mulVec, hMv, dotProduct_sub, dotProduct_smul] at e1
    rw [add_mulVec, one_mulVec, hMv, dotProduct_add, dotProduct_smul] at e2
    rw [Complex.lt_def] at hpos e1 e2
    simp only [Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.smul_re,
      smul_eq_mul] at hpos e1 e2
    constructor
    · nlinarith [hpos.1, e2.1]
    · nlinarith [hpos.1, e1.1]
  rcases isEmpty_or_nonempty ι with h | h
  · rw [Subsingleton.elim M 0, norm_zero]
    exact one_pos
  · have := CStarAlgebra.norm_or_neg_norm_mem_spectrum hM'
    rw [hM.spectrum_real_eq_range_eigenvalues] at this
    rcases this with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]
      exact (hev i).2
    · linarith [(hev i).1]

/-! ## Trace and rank -/

lemma trace_le_rank {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) (h1 : (1 - Q).PosSemidef) :
    Q.trace.re ≤ Q.rank := by
  have hev : ∀ i, hQ.1.eigenvalues i ≤ 1 := by
    intro i
    set v : ι → ℂ := ⇑(hQ.1.eigenvectorBasis i) with hv
    have hv0 : v ≠ 0 := by
      intro h0
      apply hQ.1.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      exact congrFun h0 j
    have hMv : Q *ᵥ v = hQ.1.eigenvalues i • v := hQ.1.mulVec_eigenvectorBasis i
    have hpos : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.mpr hv0
    have e1 := h1.dotProduct_mulVec_nonneg v
    rw [sub_mulVec, one_mulVec, hMv, dotProduct_sub, dotProduct_smul] at e1
    rw [Complex.lt_def] at hpos
    rw [Complex.le_def] at e1
    simp only [Complex.zero_re, Complex.sub_re, Complex.smul_re, smul_eq_mul] at hpos e1
    nlinarith [hpos.1, e1.1]
  rw [hQ.1.trace_eq_sum_eigenvalues, hQ.1.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · simpa using hev i
  · simp only [ne_eq, not_not] at h
    simp [h]

/-! ## The partition -/

omit [Fintype ι] in
/-- If `0 ≤ Q ≤ 1` and every diagonal entry of `Q` is at least `1 / r`, then the indices can be
coloured with `r` colours such that all the diagonal blocks of `Q` are positive definite. -/
theorem exists_partition [Finite ι] (r : ℕ) {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef)
    (h1 : (1 - Q).PosSemidef) (hd : ∀ i, 1 ≤ r * (Q i i).re) :
    ∃ t : ι → Fin r, ∀ c, (Q.submatrix (fun i : {i // t i = c} => (i : ι))
      (fun i : {i // t i = c} => (i : ι))).PosDef := by
  have := Fintype.ofFinite ι
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hQ)
  have hB' : Q = Bᴴ * B := hB
  have hsub : ∀ p : ι → Prop, Q.submatrix (fun i : {i // p i} => (i : ι))
      (fun i : {i // p i} => (i : ι)) =
      (B.submatrix id fun i : {i // p i} => (i : ι))ᴴ *
        B.submatrix id fun i : {i // p i} => (i : ι) := by
    intro p
    rw [hB']
    rfl
  obtain ⟨t, ht⟩ := radoHorn (K := ℂ) r (fun i => B.col i) (by
    intro F
    set QF := Q.submatrix (fun i : {i // i ∈ F} => (i : ι)) (fun i : {i // i ∈ F} => (i : ι))
      with hQF
    have e1 : QF.rank = finrank ℂ (Submodule.span ℂ ((fun i => B.col i) '' (F : Set ι))) := by
      rw [hQF, hsub, rank_conjTranspose_mul_self, rank_eq_finrank_span_cols]
      rw [Set.image_eq_range]
      rfl
    rw [← e1]
    have e2 : (1 - QF).PosSemidef := by
      have := h1.submatrix (fun i : {i // i ∈ F} => (i : ι))
      rwa [one_sub_submatrix _ Subtype.val_injective] at this
    have e3 := trace_le_rank (hQ.submatrix (fun i : {i // i ∈ F} => (i : ι))) e2
    have e4 : (F.card : ℝ) ≤ r * QF.trace.re := by
      rw [trace, Complex.re_sum, Finset.mul_sum, ← Fintype.card_coe, ← Finset.card_univ,
        Finset.cast_card]
      exact Finset.sum_le_sum fun i _ => hd i
    have e5 : (F.card : ℝ) ≤ r * QF.rank := e4.trans (by gcongr)
    exact_mod_cast e5)
  refine ⟨t, fun c => ?_⟩
  rw [hsub fun i => t i = c]
  refine PosDef.conjTranspose_mul_self _ ?_
  rw [mulVec_injective_iff]
  exact ht c

/-! ## Positive contractions -/

/-- A positive contraction whose diagonal entries are at most `1 - 1 / r` has an `r`-paving with
all the norms less than one. -/
theorem exists_paving_of_posSemidef (r : ℕ) {T : Matrix ι ι ℂ} (hT : T.PosSemidef)
    (hT1 : ‖T‖ ≤ 1) (hd : ∀ i, r * (T i i).re ≤ r - 1) :
    ∃ t : ι → Fin r, ∀ c, ‖T.submatrix (fun i : {i // t i = c} => (i : ι))
      (fun i : {i // t i = c} => (i : ι))‖ < 1 := by
  obtain ⟨t, ht⟩ := exists_partition r (Q := 1 - T) (posSemidef_one_sub hT.1 hT1)
    (by rwa [sub_sub_cancel]) (fun i => by
      have := hd i
      rw [Matrix.sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re]
      linarith)
  refine ⟨t, fun c => ?_⟩
  have h1 := ht c
  rw [one_sub_submatrix _ Subtype.val_injective] at h1
  have h2 := hT.submatrix (fun i : {i // t i = c} => (i : ι))
  exact norm_lt_one h2.1 h1 (PosDef.one.add_posSemidef h2)

end TwoPaving
