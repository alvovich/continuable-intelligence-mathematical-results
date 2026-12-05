import TwoPaving.Reflection

set_option autoImplicit false

/-!
# The main theorem
-/

namespace TwoPaving

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ## One matrix -/

section Single

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma compress_smul (z : ℂ) (A : Matrix ι ι ℂ) (S : Finset ι) :
    compress (z • A) S = z • compress A S := rfl

/-- A Hermitian contraction with zero diagonal: both blocks of some partition have norm below
one. -/
lemma exists_paving_of_norm_le_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (h1 : ‖A‖ ≤ 1)
    (hd : ∀ i, A i i = 0) :
    ∃ S : Finset ι, ‖compress A S‖ < 1 ∧ ‖compress A Sᶜ‖ < 1 := by
  obtain ⟨R, hR, hRR, hRd, hRA⟩ := exists_dilation hA h1 hd
  obtain ⟨t, ht⟩ := exists_partition_reflection hR hRR hRd
  have key : ∀ (S : Finset ι) (c : Fin 2), (∀ i ∈ S, t (Sum.inl i) = c) →
      ‖compress A S‖ < 1 := by
    intro S c hS
    let e : S → {j // t j = c} := fun i => ⟨Sum.inl (i : ι), hS i i.2⟩
    have he : Function.Injective e := fun a b h =>
      Subtype.ext (Sum.inl_injective (Subtype.mk.inj h))
    have hsub : compress A S = R.submatrix (fun i : S => Sum.inl (i : ι))
        (fun i : S => Sum.inl (i : ι)) := by
      ext i j
      exact (hRA i j).symm
    have he' : Function.Injective fun i : S => (Sum.inl (i : ι) : ι ⊕ ι) := fun a b h =>
      Subtype.ext (Sum.inl_injective h)
    refine norm_lt_one (hA.submatrix _) ?_ ?_
    · rw [hsub, ← one_sub_submatrix _ he']
      exact (ht c).2.submatrix he
    · rw [hsub, ← one_add_submatrix _ he']
      exact (ht c).1.submatrix he
  refine ⟨Finset.univ.filter fun i => t (Sum.inl i) = 0, key _ 0 (by simp), key _ 1 ?_⟩
  intro i hi
  have h0 : t (Sum.inl i) ≠ 0 := by simpa using hi
  exact Fin.eq_one_of_ne_zero _ h0

/-- Every nonzero Hermitian matrix with zero diagonal has a partition of the indices into two sets
such that both compressions have smaller norm. -/
theorem exists_paving {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hd : ∀ i, A i i = 0)
    (h0 : A ≠ 0) : ∃ S : Finset ι, ‖compress A S‖ < ‖A‖ ∧ ‖compress A Sᶜ‖ < ‖A‖ := by
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr h0
  have hz : ‖((‖A‖⁻¹ : ℝ) : ℂ)‖ = ‖A‖⁻¹ := by
    rw [Complex.norm_real, norm_inv, norm_norm]
  obtain ⟨S, hS, hS'⟩ := exists_paving_of_norm_le_one (A := ((‖A‖⁻¹ : ℝ) : ℂ) • A)
    (by
      rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal])
    (by rw [norm_smul, hz, inv_mul_cancel₀ hpos.ne'])
    (fun i => by rw [Matrix.smul_apply, hd, smul_zero])
  refine ⟨S, ?_, ?_⟩
  · rwa [compress_smul, norm_smul, hz, inv_mul_lt_iff₀ hpos, mul_one] at hS
  · rwa [compress_smul, norm_smul, hz, inv_mul_lt_iff₀ hpos, mul_one] at hS'

/-- A positive contraction with diagonal entries at most `1 / 2` has a partition of the indices into
two sets such that both compressions have norm less than one. -/
theorem exists_paving_of_diag_le_half {T : Matrix ι ι ℂ} (hT : T.PosSemidef) (hT1 : ‖T‖ ≤ 1)
    (hd : ∀ i, (T i i).re ≤ 1 / 2) :
    ∃ S : Finset ι, ‖compress T S‖ < 1 ∧ ‖compress T Sᶜ‖ < 1 := by
  obtain ⟨t, ht⟩ := exists_partition 2 (Q := 1 - T) (posSemidef_one_sub hT.1 hT1)
    (by rwa [sub_sub_cancel]) (fun i => by
      have := hd i
      rw [Matrix.sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re]
      push_cast
      linarith)
  have key : ∀ (S : Finset ι) (c : Fin 2), (∀ i ∈ S, t i = c) → ‖compress T S‖ < 1 := by
    intro S c hS
    let e : S → {j // t j = c} := fun i => ⟨(i : ι), hS i i.2⟩
    have he : Function.Injective e := fun a b h => Subtype.ext (Subtype.mk.inj h)
    have h1 := (ht c).submatrix he
    have h2 : (1 - compress T S).PosDef := by
      rw [compress, ← one_sub_submatrix _ Subtype.val_injective]
      exact h1
    exact norm_lt_one (hT.1.submatrix _) h2 (PosDef.one.add_posSemidef (hT.submatrix _))
  refine ⟨Finset.univ.filter fun i => t i = 0, key _ 0 (by simp), key _ 1 ?_⟩
  intro i hi
  have h0 : t i ≠ 0 := by simpa using hi
  exact Fin.eq_one_of_ne_zero _ h0

end Single

/-! ## The number `β₂` -/

variable {n : ℕ}

lemma beta₂_lt_one {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsZeroDiagHermitian A) (h0 : A ≠ 0) :
    beta₂ A < 1 := by
  obtain ⟨S, hS, hS'⟩ := exists_paving hA.1 hA.2 h0
  rw [beta₂, div_lt_one (norm_pos_iff.mpr h0)]
  exact (Finset.inf'_lt_iff _).mpr ⟨S, Finset.mem_univ S, max_lt hS hS'⟩

lemma beta₂_smul {z : ℂ} (hz : z ≠ 0) (A : Matrix (Fin n) (Fin n) ℂ) :
    beta₂ (z • A) = beta₂ A := by
  have h1 : ∀ S : Finset (Fin n), max ‖compress (z • A) S‖ ‖compress (z • A) Sᶜ‖ =
      ‖z‖ * max ‖compress A S‖ ‖compress A Sᶜ‖ := by
    intro S
    rw [compress_smul, compress_smul, norm_smul, norm_smul, mul_max_of_nonneg _ _ (norm_nonneg z)]
  have h2 : Finset.univ.inf' Finset.univ_nonempty
      (fun S : Finset (Fin n) => max ‖compress (z • A) S‖ ‖compress (z • A) Sᶜ‖) =
      ‖z‖ * Finset.univ.inf' Finset.univ_nonempty
        (fun S : Finset (Fin n) => max ‖compress A S‖ ‖compress A Sᶜ‖) := by
    simp only [h1]
    exact (Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty (fun x : ℝ => ‖z‖ * x)
      fun x y => mul_min_of_nonneg x y (norm_nonneg z)).symm
  rw [beta₂, h2, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hz), beta₂]

/-- The zero-diagonal Hermitian matrices of norm one. -/
def unitMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | IsZeroDiagHermitian A ∧ ‖A‖ = 1}

lemma isCompact_unitMatrices (n : ℕ) : IsCompact (unitMatrices n) := by
  have : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℂ _
  have h1 : IsClosed {A : Matrix (Fin n) (Fin n) ℂ | IsZeroDiagHermitian A} := by
    simp only [IsZeroDiagHermitian, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (isClosed_iInter fun i => ?_)
    · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
    · exact isClosed_eq (continuous_id.matrix_elem i i) continuous_const
  have h2 := (isCompact_sphere (0 : Matrix (Fin n) (Fin n) ℂ) 1).inter_left h1
  have h3 : unitMatrices n =
      {A : Matrix (Fin n) (Fin n) ℂ | IsZeroDiagHermitian A} ∩ Metric.sphere 0 1 := by
    ext A
    rw [unitMatrices, Set.mem_inter_iff, mem_sphere_zero_iff_norm]
    rfl
  rw [h3]
  exact h2

lemma continuousOn_beta₂ (n : ℕ) : ContinuousOn beta₂ (unitMatrices n) := by
  refine ContinuousOn.div ?_ continuous_norm.continuousOn fun A hA => ?_
  · refine Continuous.continuousOn (Continuous.finset_inf'_apply _ fun S _ => ?_)
    exact (continuous_norm.comp (continuous_id.matrix_submatrix _ _)).max
      (continuous_norm.comp (continuous_id.matrix_submatrix _ _))
  · rw [hA.2]
    exact one_ne_zero

/-- For every order the numbers `β₂` are bounded away from one. -/
theorem exists_bound (n : ℕ) : ∃ c : ℝ, c < 1 ∧ ∀ A : Matrix (Fin n) (Fin n) ℂ,
    IsZeroDiagHermitian A → A ≠ 0 → beta₂ A ≤ c := by
  obtain ⟨c, hc, hmax⟩ : ∃ c : ℝ, c < 1 ∧ ∀ A ∈ unitMatrices n, beta₂ A ≤ c := by
    rcases (unitMatrices n).eq_empty_or_nonempty with h | h
    · exact ⟨0, zero_lt_one, fun A hA => by simp [h] at hA⟩
    · obtain ⟨A₀, hA₀, hmax⟩ := (isCompact_unitMatrices n).exists_isMaxOn h (continuousOn_beta₂ n)
      refine ⟨beta₂ A₀, beta₂_lt_one hA₀.1 ?_, fun A hA => hmax hA⟩
      intro h0
      have h1 := hA₀.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
  refine ⟨c, hc, fun A hA h0 => ?_⟩
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr h0
  have hz : ((‖A‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
  rw [← beta₂_smul hz A]
  refine hmax _ ⟨⟨?_, fun i => by rw [Matrix.smul_apply, hA.2, smul_zero]⟩, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, hA.1.eq, Complex.star_def, Complex.conj_ofReal]
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

/-- The main theorem. -/
theorem main : Statement :=
  ⟨fun _ _ hA h0 => exists_paving hA.1 hA.2 h0,
    fun ⟨_, _, hA, h0, h⟩ => (beta₂_lt_one hA h0).ne h, exists_bound⟩

end TwoPaving
