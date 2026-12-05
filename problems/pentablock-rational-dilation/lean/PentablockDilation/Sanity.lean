import PentablockDilation.Unitary

/-!
# Checks of the statement

Degenerate and model cases: the zero triple, scalar triples, pentablock unitaries, the implication
between the two forms, and the reason for the choice of the joint spectrum.
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace PentablockDilation

universe u v w

/-! ## The two forms of the answer -/

section General

variable {d : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The rational reading of "spectral set" contains the polynomial one. -/
theorem IsRationalSpectralSet.isSpectralSet {X : Set (Fin d → ℂ)} {T : Fin d → (H →L[ℂ] H)}
    (h : IsRationalSpectralSet X T) : IsSpectralSet X T := by
  intro p C hC
  have := (h p 1 fun z _ => by simp).2 C fun z hz => by simpa using hC z hz
  simpa [polyEval_one] using this

omit [CompleteSpace H] in
theorem IsSubnormalIn.mono {X Y : Set (Fin d → ℂ)} (hXY : X ⊆ Y) {V : Fin d → (H →L[ℂ] H)}
    (h : IsSubnormalIn.{u, w} X V) : IsSubnormalIn.{u, w} Y V := by
  obtain ⟨L, i1, i2, i3, e, N, hN, heq⟩ := h
  exact ⟨L, i1, i2, i3, e, N, ⟨hN.1, hN.2.1, hN.2.2.trans hXY⟩, heq⟩

theorem HasDilationIn.mono {X Y : Set (Fin d → ℂ)} (hXY : X ⊆ Y) {T : Fin d → (H →L[ℂ] H)}
    (h : HasDilationIn.{u, v, w} X T) : HasDilationIn.{u, v, w} Y T := by
  obtain ⟨K, i1, i2, i3, j, V, hV, hd⟩ := h
  exact ⟨K, i1, i2, i3, j, V, hV.mono hXY, hd⟩

/-- An `Ω`-isometric dilation is a dilation to a normal tuple with joint spectrum in `b Ω`. -/
theorem hasIsometricDilation_iff {Ω : Set (Fin d → ℂ)} {T : Fin d → (H →L[ℂ] H)} :
    HasIsometricDilation.{u, v, w} Ω T ↔ HasDilationIn.{u, v, w} (distinguishedBoundary Ω) T :=
  Iff.rfl

/-- The isometric and the normal dilation are the same thing: the normal extension of an isometric
dilation dilates `T` itself ([PT], Section 7). -/
theorem HasDilationIn.normal {X : Set (Fin d → ℂ)} {T : Fin d → (H →L[ℂ] H)}
    (h : HasDilationIn.{u, v, w} X T) :
    ∃ (L : Type w) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
      (j : H →ₗᵢ[ℂ] L) (N : Fin d → (L →L[ℂ] L)), IsNormalTupleIn X N ∧ Dilates j T N := by
  obtain ⟨K, i1, i2, i3, j, V, ⟨L, i4, i5, i6, e, N, hN, heq⟩, hd⟩ := h
  refine ⟨L, i4, i5, i6, e.comp j, N, hN, fun α => ?_⟩
  have hpow : ∀ i (n : ℕ) x, (N i ^ n) (e x) = e ((V i ^ n) x) := fun i n => by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ, pow_succ]; simp [heq, ih]
  have hmon : ∀ x, monomialAt N α (e x) = e (monomialAt V α x) := by
    have : ∀ (l : List (Fin d)) x, (l.map fun i => N i ^ α i).prod (e x) =
        e ((l.map fun i => V i ^ α i).prod x) := fun l => by
      induction l with
      | nil => intro x; simp
      | cons a l ih => intro x; simp [ih, hpow]
    intro x
    have h := this (List.finRange d) x
    rwa [← List.ofFn_eq_map, ← List.ofFn_eq_map] at h
  rw [hd α]
  ext1 x
  refine ext_inner_left ℂ fun y => ?_
  simp [ContinuousLinearMap.adjoint_inner_right, hmon]

/-- Unitaries dilate themselves. -/
theorem IsUnitaryOf.hasIsometricDilation {Ω : Set (Fin d → ℂ)} {N : Fin d → (H →L[ℂ] H)}
    (hN : IsUnitaryOf Ω N) : HasIsometricDilation.{u, u, u} Ω N := by
  refine ⟨H, inferInstance, inferInstance, inferInstance, LinearIsometry.id, N,
    ⟨H, inferInstance, inferInstance, inferInstance, LinearIsometry.id, N, hN, fun i x => rfl⟩,
    fun α => ?_⟩
  ext1 x
  refine ext_inner_left ℂ fun y => ?_
  simp [ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace H] in
/-- A scalar tuple at a point of the closure is a contraction. -/
theorem isContractionOf_scalar {Ω : Set (Fin d → ℂ)} {z : Fin d → ℂ} (hz : z ∈ closure Ω) :
    IsContractionOf Ω (fun i => z i • (1 : H →L[ℂ] H)) := by
  refine ⟨fun i j => ((Commute.one_left _).smul_left _).smul_right _, fun p C hC => ?_⟩
  have h : polyEval (fun i => z i • (1 : H →L[ℂ] H)) p =
      MvPolynomial.eval z p • (1 : H →L[ℂ] H) := by
    have := map_polyEval (Algebra.ofId ℂ (H →L[ℂ] H)) z p
    simp only [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, polyEval_point] at this
    exact this.symm
  rw [h]
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC z hz)

/-- **Why the polynomial joint spectrum is not used.** Read with the polynomial joint spectrum of
[PT], Section 1, no tuple of zeros on a nonzero space dilates to a commuting normal tuple with joint
spectrum in a set that misses the origin; in particular the zero triple would have no `ℙ`-isometric
dilation, and the question would have the trivial answer "no". -/
theorem zero_mem_polynomialJointSpectrum [Nontrivial H] {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (j : H →ₗᵢ[ℂ] K) (N : Fin d → (K →L[ℂ] K))
    (hc : ∀ i k, Commute (N i) (N k)) (hd : Dilates j (0 : Fin d → (H →L[ℂ] H)) N) :
    (0 : Fin d → ℂ) ∈ polynomialJointSpectrum N := by
  obtain ⟨h₀, hh₀⟩ := exists_ne (0 : H)
  -- the state `ω` of the vector `j h₀`
  let ω : (K →L[ℂ] K) →L[ℂ] ℂ :=
    (innerSL ℂ (j h₀)).comp (ContinuousLinearMap.apply ℂ K (j h₀))
  have hω : ∀ X, ω X = ⟪j h₀, X (j h₀)⟫_ℂ := fun X => rfl
  have hmon : ∀ (i : Fin d) (p : MvPolynomial (Fin d) ℂ), ω (N i * polyEval N p) = 0 := by
    intro i p
    rw [← polyEval_X N i, ← polyEval_mul N hc, polyEval, map_sum]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hα0 : α i ≠ 0 := by
      intro h0
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul'] at hα
      simp [h0] at hα
    have hz : monomialAt (0 : Fin d → (H →L[ℂ] H)) α = 0 := by
      rw [monomialAt, List.prod_eq_zero]
      exact List.mem_ofFn.2 ⟨i, by simp [hα0]⟩
    have h1 := congrArg (fun X : H →L[ℂ] H => ⟪h₀, X h₀⟫_ℂ) (hd α)
    simp only [hz, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right] at h1
    rw [map_smul, hω]
    simp only [zero_apply, inner_zero_right, LinearIsometry.coe_toContinuousLinearMap] at h1
    rw [← h1, smul_zero]
  have hcl : ∀ (i : Fin d), ∀ X ∈ (Algebra.adjoin ℂ (range N)).topologicalClosure,
      ω (N i * X) = 0 := by
    intro i X hX
    have hcont : Continuous fun X : K →L[ℂ] K => ω (N i * X) :=
      ω.continuous.comp (continuous_const.mul continuous_id)
    refine (isClosed_eq hcont continuous_const).closure_subset_iff.2 ?_ hX
    intro Y hY
    obtain ⟨φ, hφ⟩ := exists_algHom_eq_polyEval N hc
    have hrange : Algebra.adjoin ℂ (range N) ≤ φ.range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨MvPolynomial.X k, (hφ _).trans (polyEval_X N k)⟩
    obtain ⟨p, hp⟩ := hrange hY
    have hp' : polyEval N p = Y := by rw [← hφ]; exact hp
    change ω (N i * Y) = 0
    rw [← hp']
    exact hmon i p
  intro B hB hsum
  have h1 := congrArg ω hsum
  rw [map_sum, Finset.sum_eq_zero fun i _ => by
    simpa using hcl i (B i) (hB i)] at h1
  rw [hω] at h1
  have h2 : ⟪j h₀, j h₀⟫_ℂ = 0 := h1.symm
  rw [inner_self_eq_zero, map_eq_zero_iff j j.injective] at h2
  exact hh₀ h2

end General

/-- The zero triple has no dilation to commuting operators with polynomial joint spectrum in the
distinguished boundary of the pentablock. -/
theorem zero_no_dilation_polynomial_reading {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (j : H →ₗᵢ[ℂ] K) (N : Fin 3 → (K →L[ℂ] K))
    (hc : ∀ i k, Commute (N i) (N k)) (hd : Dilates j (0 : Fin 3 → (H →L[ℂ] H)) N) :
    ¬ polynomialJointSpectrum N ⊆ distinguishedBoundary pentablock := by
  intro h
  have := h (zero_mem_polynomialJointSpectrum j N hc hd)
  rw [distinguishedBoundary_pentablock] at this
  simpa using this.2.1

/-- The strongest form implies the answer to the question. -/
theorem statement_of_strong (h : StatementStrong.{v, w}) : Statement.{v, w} := by
  obtain ⟨T, hc, hs, hd⟩ := h
  refine ⟨T, ⟨hc, hs.isSpectralSet⟩, fun h => hd (HasDilationIn.mono ?_ h)⟩
  rw [distinguishedBoundary_pentablock]
  exact bP_subset

/-- Both forms are existence statements without hypotheses, so the telescope of hypotheses to be
witnessed is empty. The conditions inside the definitions are witnessed by the theorems below. -/
theorem empty_telescope : True := trivial

/-! ## Model cases -/

section Models

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A pentablock unitary is a pentablock contraction. -/
theorem IsUnitaryOf.isContractionOf_pentablock {N : Fin 3 → (H →L[ℂ] H)}
    (hN : IsUnitaryOf pentablock N) : IsContractionOf pentablock N := by
  refine ⟨hN.1, isSpectralSet_of_isNormalTupleIn (X := closure pentablock)
    ⟨_, bP_subset point_mem_bP⟩ ⟨hN.1, hN.2.1, hN.2.2.trans ?_⟩⟩
  rw [distinguishedBoundary_pentablock]
  exact bP_subset

/-- Scalar unitaries: a point of the distinguished boundary. -/
theorem isUnitaryOf_scalar {z : Fin 3 → ℂ} (hz : z ∈ bP) :
    IsUnitaryOf pentablock (fun i => z i • (1 : H →L[ℂ] H)) := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hs : ∀ a : ℂ, star (a • (1 : H →L[ℂ] H)) = conj a • 1 := fun a => by simp
  rw [isUnitaryOf_pentablock_iff]
  refine ⟨fun i j => ((Commute.one_left _).smul_left _).smul_right _, fun i => ⟨?_⟩, ?_, ?_, ?_⟩
  · rw [hs]
    exact ((Commute.one_left _).smul_left _).smul_right _
  · simp only [hs, smul_mul_smul_comm, mul_one, smul_smul, ← add_smul, Complex.conj_mul']
    have h : ((‖z 0‖ ^ 2 + 4⁻¹ * ‖z 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [show ‖z 0‖ ^ 2 + 4⁻¹ * ‖z 1‖ ^ 2 = 1 by linarith, Complex.ofReal_one]
    push_cast at h
    rw [h, one_smul]
  · simp only [hs, smul_mul_smul_comm, mul_one, Complex.conj_mul', h2]
    simp
  · simp only [hs, smul_mul_smul_comm, mul_one]
    rw [← h3]

/-- Pentablock unitaries exist on every Hilbert space, and dilate. -/
theorem exists_unitary : ∃ N : Fin 3 → (H →L[ℂ] H),
    IsContractionOf pentablock N ∧ HasIsometricDilation.{u, u, u} pentablock N :=
  ⟨_, (isUnitaryOf_scalar point_mem_bP).isContractionOf_pentablock,
    (isUnitaryOf_scalar point_mem_bP).hasIsometricDilation⟩

omit [CompleteSpace H] in
/-- The zero triple is a pentablock contraction. -/
theorem isContractionOf_zero : IsContractionOf pentablock (0 : Fin 3 → (H →L[ℂ] H)) := by
  have h : (0 : Fin 3 → ℂ) ∈ closure pentablock :=
    subset_closure ⟨0, (norm_zero.trans_lt one_pos : ‖(0 : Matrix (Fin 2) (Fin 2) ℂ)‖ < 1), by
      funext i; fin_cases i <;> simp [pentaMap]⟩
  have e : (0 : Fin 3 → (H →L[ℂ] H)) = fun i => (0 : Fin 3 → ℂ) i • (1 : H →L[ℂ] H) := by
    funext i; simp
  rw [e]
  exact isContractionOf_scalar h

omit [CompleteSpace H] in
/-- Pentablock contractions satisfy `‖A‖ ≤ 1`, `‖S‖ ≤ 2`, `‖P‖ ≤ 1`; the condition excludes
triples. -/
theorem IsContractionOf.norm_le {T : Fin 3 → (H →L[ℂ] H)} (hT : IsContractionOf pentablock T) :
    ‖T 0‖ ≤ 1 ∧ ‖T 1‖ ≤ 2 ∧ ‖T 2‖ ≤ 1 := by
  have key : ∀ i C, (∀ z ∈ closure pentablock, ‖z i‖ ≤ C) → ‖T i‖ ≤ C := fun i C h => by
    have := hT.2 (MvPolynomial.X i) C fun z hz => by rw [MvPolynomial.eval_X]; exact h z hz
    rwa [polyEval_X] at this
  refine ⟨key 0 1 fun z hz => ?_, key 1 2 fun z hz => ?_, key 2 1 fun z hz => (bounds_of_mem hz).2⟩
  · have := (bounds_of_mem hz).1
    nlinarith [norm_nonneg (z 0), sq_nonneg ‖z 1‖]
  · have := (bounds_of_mem hz).1
    nlinarith [norm_nonneg (z 1), sq_nonneg ‖z 0‖]

end Models

/-! ## The zero triple dilates -/

section Shift

/-- The Hilbert space `ℓ²(ℤ × ℤ)`. -/
abbrev L2 : Type := lp (fun _ : ℤ × ℤ => ℂ) 2

/-- Its standard basis. -/
noncomputable def stdBasis : HilbertBasis (ℤ × ℤ) ℂ L2 :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ L2)

/-- The standard basis permuted. -/
noncomputable def permBasis (σ : Equiv.Perm (ℤ × ℤ)) : HilbertBasis (ℤ × ℤ) ℂ L2 :=
  HilbertBasis.mk (stdBasis.orthonormal.comp σ σ.injective) (by
    rw [EquivLike.range_comp, stdBasis.dense_span])

/-- The permutation unitary. -/
noncomputable def permIso (σ : Equiv.Perm (ℤ × ℤ)) : L2 ≃ₗᵢ[ℂ] L2 :=
  stdBasis.repr.trans (permBasis σ).repr.symm

theorem permIso_apply (σ : Equiv.Perm (ℤ × ℤ)) (i : ℤ × ℤ) :
    permIso σ (stdBasis i) = stdBasis (σ i) := by
  classical
  rw [permIso, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self,
    HilbertBasis.repr_symm_single, permBasis, HilbertBasis.coe_mk, Function.comp_apply]

/-- The permutation unitary as an operator. -/
noncomputable def permOp (σ : Equiv.Perm (ℤ × ℤ)) : L2 →L[ℂ] L2 :=
  ((permIso σ).toContinuousLinearEquiv : L2 →L[ℂ] L2)

theorem permOp_apply (σ : Equiv.Perm (ℤ × ℤ)) (i : ℤ × ℤ) :
    permOp σ (stdBasis i) = stdBasis (σ i) := permIso_apply σ i

theorem op_ext {X Y : L2 →L[ℂ] L2} (h : ∀ i, X (stdBasis i) = Y (stdBasis i)) : X = Y := by
  refine ContinuousLinearMap.ext_on (s := range stdBasis) ?_ ?_
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact stdBasis.dense_span
  · rintro _ ⟨i, rfl⟩; exact h i

theorem permOp_mul (σ τ : Equiv.Perm (ℤ × ℤ)) : permOp σ * permOp τ = permOp (σ * τ) :=
  op_ext fun i => by simp [permOp_apply]

theorem permOp_one : permOp 1 = 1 := op_ext fun i => by simp [permOp_apply]

theorem star_permOp_mul (σ : Equiv.Perm (ℤ × ℤ)) : star (permOp σ) * permOp σ = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (permOp σ)).1 (permIso σ).norm_map

theorem star_permOp (σ : Equiv.Perm (ℤ × ℤ)) : star (permOp σ) = permOp σ⁻¹ := by
  have h : permOp σ * permOp σ⁻¹ = 1 := by rw [permOp_mul, mul_inv_cancel, permOp_one]
  calc star (permOp σ) = star (permOp σ) * (permOp σ * permOp σ⁻¹) := by rw [h, mul_one]
    _ = permOp σ⁻¹ := by rw [← mul_assoc, star_permOp_mul, one_mul]

/-- The two coordinate shifts. -/
def shiftA : Equiv.Perm (ℤ × ℤ) := (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℤ)

/-- The second coordinate shift. -/
def shiftP : Equiv.Perm (ℤ × ℤ) := (Equiv.refl ℤ).prodCongr (Equiv.addRight (1 : ℤ))

theorem shift_comm : shiftA * shiftP = shiftP * shiftA := by
  ext i <;> simp [shiftA, shiftP]

/-- The triple `(U, 0, W)` of commuting bilateral shifts is a pentablock unitary. -/
theorem isUnitaryOf_shift : IsUnitaryOf pentablock ![permOp shiftA, 0, permOp shiftP] := by
  have hAP : Commute (permOp shiftA) (permOp shiftP) := by
    rw [Commute, SemiconjBy, permOp_mul, permOp_mul, shift_comm]
  have hn : ∀ σ, IsStarNormal (permOp σ) := fun σ => ⟨by
    rw [Commute, SemiconjBy, star_permOp, permOp_mul, permOp_mul]; simp⟩
  rw [isUnitaryOf_pentablock_iff]
  refine ⟨fun i j => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hAP, hAP.symm]
  · fin_cases i
    · exact hn _
    · exact IsStarNormal.zero
    · exact hn _
  · simp [star_permOp_mul]
  · simp [star_permOp_mul]
  · simp

/-- The triple of shifts dilates the zero triple on `ℂ`, along a basis vector. -/
theorem dilates_shift : ∃ j : ℂ →ₗᵢ[ℂ] L2,
    Dilates j (0 : Fin 3 → (ℂ →L[ℂ] ℂ)) ![permOp shiftA, 0, permOp shiftP] := by
  let N : Fin 3 → (L2 →L[ℂ] L2) := ![permOp shiftA, 0, permOp shiftP]
  have he : ‖stdBasis (0, 0)‖ = 1 := stdBasis.orthonormal.1 _
  let j : ℂ →ₗᵢ[ℂ] L2 := LinearIsometry.toSpanSingleton ℂ L2 he
  have hj : ∀ c, j c = c • stdBasis (0, 0) := fun c => rfl
  refine ⟨j, fun α => ?_⟩
  change monomialAt (0 : Fin 3 → (ℂ →L[ℂ] ℂ)) α =
    (ContinuousLinearMap.adjoint j.toContinuousLinearMap) ∘L monomialAt N α ∘L
      j.toContinuousLinearMap
  ext1
  have hpowA : ∀ n : ℕ, shiftA ^ n = (Equiv.addRight (n : ℤ)).prodCongr (Equiv.refl ℤ) := by
    intro n
    induction n with
    | zero => ext i <;> simp
    | succ n ih => rw [pow_succ, ih]; ext i <;> simp [shiftA] ; ring
  have hpowP : ∀ n : ℕ, shiftP ^ n = (Equiv.refl ℤ).prodCongr (Equiv.addRight (n : ℤ)) := by
    intro n
    induction n with
    | zero => ext i <;> simp
    | succ n ih => rw [pow_succ, ih]; ext i <;> simp [shiftP] ; ring
  have hpow : ∀ σ (n : ℕ), permOp σ ^ n = permOp (σ ^ n) := by
    intro σ n
    induction n with
    | zero => simp [permOp_one]
    | succ n ih => rw [pow_succ, ih, permOp_mul, pow_succ]
  have hmon : ∀ {A : Type} [Ring A] [Algebra ℂ A] (T : Fin 3 → A),
      monomialAt T α = T 0 ^ α 0 * (T 1 ^ α 1 * T 2 ^ α 2) := fun T => by
    simp [monomialAt, List.ofFn_succ]
  have hL : ((ContinuousLinearMap.adjoint j.toContinuousLinearMap) ∘L monomialAt N α ∘L
      j.toContinuousLinearMap) 1 = ⟪stdBasis (0, 0), monomialAt N α (stdBasis (0, 0))⟫_ℂ := by
    have h1 : j 1 = stdBasis (0, 0) := by rw [hj, one_smul]
    have := ContinuousLinearMap.adjoint_inner_right j.toContinuousLinearMap 1
      (monomialAt N α (j 1))
    rw [RCLike.inner_apply] at this
    simpa [h1] using this
  rw [hL, hmon, hmon]
  by_cases h1 : α 1 = 0
  · have hN : N 0 ^ α 0 * (N 1 ^ α 1 * N 2 ^ α 2) = permOp (shiftA ^ α 0 * shiftP ^ α 2) := by
      rw [h1, pow_zero, one_mul, ← permOp_mul, ← hpow, ← hpow]
      rfl
    have hval : (shiftA ^ α 0 * shiftP ^ α 2) (0, 0) = ((α 0 : ℤ), (α 2 : ℤ)) := by
      rw [hpowA, hpowP]; simp
    rw [hN, permOp_apply, hval, h1, pow_zero, one_mul]
    by_cases h : α 0 = 0 ∧ α 2 = 0
    · rw [h.1, h.2]
      simp [inner_self_eq_norm_sq_to_K, he]
    · have hne : ((0, 0) : ℤ × ℤ) ≠ ((α 0 : ℤ), (α 2 : ℤ)) := by
        intro e
        rw [Prod.mk.injEq] at e
        exact h ⟨by exact_mod_cast e.1.symm, by exact_mod_cast e.2.symm⟩
      rw [stdBasis.orthonormal.2 hne]
      rcases not_and_or.1 h with h0 | h0 <;> simp [h0]
  · simp [N, h1]

/-- The zero triple on `ℂ` has a pentablock isometric dilation. -/
theorem hasIsometricDilation_zero :
    HasIsometricDilation.{0, 0, 0} pentablock (0 : Fin 3 → (ℂ →L[ℂ] ℂ)) := by
  obtain ⟨j, hj⟩ := dilates_shift
  exact ⟨L2, inferInstance, inferInstance, inferInstance, j, _,
    ⟨L2, inferInstance, inferInstance, inferInstance, LinearIsometry.id, _, isUnitaryOf_shift,
      fun i x => rfl⟩, hj⟩

end Shift

end PentablockDilation
