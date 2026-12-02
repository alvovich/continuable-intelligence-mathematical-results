import Isoholonomic.LinearAlgebra.SpectralMinMax
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Inertia: the positive index `n₊` and the Courant–Fischer minimax

`posIndex hD` counts the strictly positive eigenvalues of a symmetric operator with
multiplicity. It is characterized variationally as the
largest dimension of a positive-definite subspace (`posIndex_isGreatest`), as the least
codimension of a nonpositive subspace (`posIndex_isLeast_codim`), and as the least number of
scalar linear measurements whose common kernel is nonpositive (`posIndex_isLeast_measurements`).
Sylvester's law of inertia follows (`posIndex_conj_le`, `posIndex_conj_equiv`). The ordered
eigenvalues satisfy the two Courant–Fischer extremal principles (`eigenvalue_isGreatest`,
`eigenvalue_isLeast`), built on the `SpectralMinMax` inequalities. A matrix bridge
identifies the count for `Matrix.IsHermitian.eigenvalues`.
-/

namespace Isoholonomic.Foundation

open Module Isoholonomic.LinearAlgebra

noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The positive index `n₊`: strictly positive eigenvalues counted with multiplicity. -/
def posIndex {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) : ℕ :=
  (Finset.univ.filter fun i : Fin (finrank 𝕜 E) => 0 < hD.eigenvalues rfl i).card

/-- The negative index `n₋`. -/
def negIndex {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) : ℕ :=
  (Finset.univ.filter fun i : Fin (finrank 𝕜 E) => hD.eigenvalues rfl i < 0).card

/-- The null index `n₀`. -/
def zeroIndex {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) : ℕ :=
  (Finset.univ.filter fun i : Fin (finrank 𝕜 E) => hD.eigenvalues rfl i = 0).card

/-- The count does not depend on the chosen indexing length. -/
theorem posIndex_eq_card {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) {m : ℕ}
    (hm : finrank 𝕜 E = m) :
    posIndex hD = (Finset.univ.filter fun i : Fin m => 0 < hD.eigenvalues hm i).card := by
  subst hm
  rfl

/-- The three indices exhaust the dimension. -/
theorem posIndex_add_zeroIndex_add_negIndex {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) :
    posIndex hD + zeroIndex hD + negIndex hD = finrank 𝕜 E := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin (finrank 𝕜 E) => 0 < hD.eigenvalues rfl i)
  have h' := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i : Fin (finrank 𝕜 E) => ¬0 < hD.eigenvalues rfl i)
    (fun i => hD.eigenvalues rfl i = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at h'
  have e1 : (Finset.univ.filter fun i : Fin (finrank 𝕜 E) =>
      ¬0 < hD.eigenvalues rfl i ∧ hD.eigenvalues rfl i = 0) =
      Finset.univ.filter fun i => hD.eigenvalues rfl i = 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h]; exact lt_irrefl 0, h⟩
  have e2 : (Finset.univ.filter fun i : Fin (finrank 𝕜 E) =>
      ¬0 < hD.eigenvalues rfl i ∧ ¬hD.eigenvalues rfl i = 0) =
      Finset.univ.filter fun i => hD.eigenvalues rfl i < 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact lt_of_le_of_ne (not_lt.mp h1) h2
    · intro h
      exact ⟨not_lt.mpr h.le, h.ne⟩
  rw [e1, e2] at h'
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp only [posIndex, zeroIndex, negIndex]
  omega

/-- The null index is the dimension of the kernel. -/
theorem zeroIndex_eq_finrank_ker {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) :
    zeroIndex hD = finrank 𝕜 (LinearMap.ker D) := by
  have h := hD.card_filter_eigenvalues_eq rfl 0
  rw [Module.End.eigenspace_zero] at h
  rw [← h, zeroIndex]
  congr 1
  ext i
  simp

/-! ## The positive spectral subspace -/

/-- The span of the eigenvectors with strictly positive eigenvalue. -/
def posSpectralSubspace {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range fun i : {i : Fin (finrank 𝕜 E) // 0 < hD.eigenvalues rfl i} =>
    hD.eigenvectorBasis rfl i.1)

theorem finrank_posSpectralSubspace {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) :
    finrank 𝕜 (posSpectralSubspace hD) = posIndex hD := by
  have h := finrank_span_eq_card
    ((hD.eigenvectorBasis rfl).orthonormal.linearIndependent.comp _
      (Subtype.val_injective (p := fun i : Fin (finrank 𝕜 E) => 0 < hD.eigenvalues rfl i)))
  rw [Fintype.card_subtype] at h
  exact h

/-- An eigenvector coordinate outside the chosen set vanishes on its span. -/
theorem inner_eigenvector_eq_zero_of_mem_span {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric)
    (s : Set (Fin (finrank 𝕜 E))) {x : E}
    (hx : x ∈ Submodule.span 𝕜 (Set.range fun i : s => hD.eigenvectorBasis rfl i.1))
    (j : Fin (finrank 𝕜 E)) (hj : j ∉ s) :
    inner 𝕜 (hD.eigenvectorBasis rfl j) x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hne : j ≠ i.1 := fun h => hj (h ▸ i.2)
    exact (hD.eigenvectorBasis rfl).orthonormal.2 hne
  | zero => exact inner_zero_right _
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]

/-- The form is positive definite on the positive spectral subspace. -/
theorem posSpectralSubspace_pos {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) {x : E}
    (hx : x ∈ posSpectralSubspace hD) (hx0 : x ≠ 0) :
    0 < RCLike.re (inner 𝕜 x (D x)) := by
  let b := hD.eigenvectorBasis rfl
  have hq := UnitaryTransition.diagonal_quadratic b D (hD.eigenvalues rfl)
    (hD.apply_eigenvectorBasis rfl) x
  have hz : ∀ j, ¬0 < hD.eigenvalues rfl j → inner 𝕜 (b j) x = 0 :=
    fun j hj => inner_eigenvector_eq_zero_of_mem_span hD {i | 0 < hD.eigenvalues rfl i} hx j hj
  have hex : ∃ j, inner 𝕜 (b j) x ≠ 0 := by
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    exact hx0 (b.repr.injective (by
      ext j
      rw [b.repr_apply_apply, hall j, map_zero, PiLp.zero_apply]))
  obtain ⟨j, hj⟩ := hex
  have hjpos : 0 < hD.eigenvalues rfl j := by
    by_contra h
    exact hj (hz j h)
  rw [hq]
  refine Finset.sum_pos' ?_ ⟨j, Finset.mem_univ _, ?_⟩
  · intro i _
    by_cases hi : 0 < hD.eigenvalues rfl i
    · exact mul_nonneg hi.le (sq_nonneg _)
    · rw [hz i hi, norm_zero]
      simp
  · exact mul_pos hjpos (pow_pos (norm_pos_iff.mpr hj) 2)

/-- The form is nonpositive on the orthogonal complement of the positive spectral subspace. -/
theorem posSpectralSubspace_orthogonal_nonpos {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) {x : E}
    (hx : x ∈ (posSpectralSubspace hD)ᗮ) : RCLike.re (inner 𝕜 x (D x)) ≤ 0 := by
  let b := hD.eigenvectorBasis rfl
  rw [UnitaryTransition.diagonal_quadratic b D (hD.eigenvalues rfl)
    (hD.apply_eigenvectorBasis rfl) x]
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : 0 < hD.eigenvalues rfl i
  · have hmem : b i ∈ posSpectralSubspace hD :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    rw [(Submodule.mem_orthogonal _ _).mp hx (b i) hmem, norm_zero]
    simp
  · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (sq_nonneg _)

/-! ## Variational characterizations -/

/-- A positive-definite subspace and a nonpositive subspace have complementary dimensions at
most. -/
theorem finrank_add_le_of_pos_nonpos (D : E →ₗ[𝕜] E) (V W : Submodule 𝕜 E)
    (hV : ∀ x ∈ V, x ≠ 0 → 0 < RCLike.re (inner 𝕜 x (D x)))
    (hW : ∀ x ∈ W, RCLike.re (inner 𝕜 x (D x)) ≤ 0) :
    finrank 𝕜 V + finrank 𝕜 W ≤ finrank 𝕜 E := by
  by_contra h
  obtain ⟨x, hxV, hxW, hx⟩ :=
    SpectralMinMax.exists_intersection_ne_zero V W (not_le.mp h)
  exact absurd (hW x hxW) (not_le.mpr (hV x hxV hx))

theorem finrank_orthogonal_posSpectralSubspace {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) :
    finrank 𝕜 (posSpectralSubspace hD)ᗮ + posIndex hD = finrank 𝕜 E := by
  rw [← finrank_posSpectralSubspace hD, add_comm]
  exact Submodule.finrank_add_finrank_orthogonal _

/-- `n₊` is the largest dimension of a subspace on which the form is positive definite. -/
theorem posIndex_isGreatest {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) :
    IsGreatest {d | ∃ V : Submodule 𝕜 E, finrank 𝕜 V = d ∧
      ∀ x ∈ V, x ≠ 0 → 0 < RCLike.re (inner 𝕜 x (D x))} (posIndex hD) := by
  refine ⟨⟨posSpectralSubspace hD, finrank_posSpectralSubspace hD,
    fun x hx hx0 => posSpectralSubspace_pos hD hx hx0⟩, ?_⟩
  rintro d ⟨V, rfl, hV⟩
  have h := finrank_add_le_of_pos_nonpos D V _ hV
    (fun x hx => posSpectralSubspace_orthogonal_nonpos hD hx)
  have h' := finrank_orthogonal_posSpectralSubspace hD
  omega

/-- `n₊` is the least codimension of a subspace on which the form is nonpositive. -/
theorem posIndex_isLeast_codim {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) :
    IsLeast {k | ∃ W : Submodule 𝕜 E, finrank 𝕜 E ≤ finrank 𝕜 W + k ∧
      ∀ x ∈ W, RCLike.re (inner 𝕜 x (D x)) ≤ 0} (posIndex hD) := by
  refine ⟨⟨(posSpectralSubspace hD)ᗮ, (finrank_orthogonal_posSpectralSubspace hD).ge,
    fun x hx => posSpectralSubspace_orthogonal_nonpos hD hx⟩, ?_⟩
  rintro k ⟨W, hk, hW⟩
  have h := finrank_add_le_of_pos_nonpos D _ W
    (fun x hx hx0 => posSpectralSubspace_pos hD hx hx0) hW
  rw [finrank_posSpectralSubspace] at h
  omega

/-- `n₊` is the least number of scalar linear measurements `O` such that the form is
nonpositive on `ker O`. -/
theorem posIndex_isLeast_measurements {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) :
    IsLeast {k | ∃ O : E →ₗ[𝕜] (Fin k → 𝕜),
      ∀ x ∈ LinearMap.ker O, RCLike.re (inner 𝕜 x (D x)) ≤ 0} (posIndex hD) := by
  constructor
  · let P := posSpectralSubspace hD
    have hdim : finrank 𝕜 P = finrank 𝕜 (Fin (posIndex hD) → 𝕜) := by
      rw [finrank_posSpectralSubspace, finrank_fin_fun]
    let e : P ≃ₗ[𝕜] (Fin (posIndex hD) → 𝕜) := LinearEquiv.ofFinrankEq _ _ hdim
    refine ⟨e.toLinearMap ∘ₗ P.orthogonalProjectionOnto.toLinearMap, ?_⟩
    intro x hx
    apply posSpectralSubspace_orthogonal_nonpos hD
    have h0 : P.orthogonalProjectionOnto x = 0 := by
      apply e.injective
      rw [map_zero]
      exact hx
    exact (Submodule.orthogonalProjectionOnto_eq_zero_iff).mp h0
  · rintro k ⟨O, hO⟩
    apply (posIndex_isLeast_codim hD).2
    refine ⟨LinearMap.ker O, ?_, hO⟩
    have h := O.finrank_range_add_finrank_ker
    have hr := (LinearMap.range O).finrank_le
    rw [finrank_fin_fun] at hr
    omega

/-! ## Sylvester's law of inertia -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Congruence `J* D J` of a symmetric operator is symmetric. -/
theorem isSymmetric_conj {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) (J : F →ₗ[𝕜] E) :
    (J.adjoint ∘ₗ D ∘ₗ J).IsSymmetric := by
  intro x y
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right,
    hD (J x) (J y)]

/-- Congruence can only lower the positive index, for every linear `J`. -/
theorem posIndex_conj_le {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) (J : F →ₗ[𝕜] E) :
    posIndex (isSymmetric_conj hD J) ≤ posIndex hD := by
  obtain ⟨⟨V, hVdim, hV⟩, -⟩ := posIndex_isGreatest (isSymmetric_conj hD J)
  have hval : ∀ x, RCLike.re (inner 𝕜 x ((J.adjoint ∘ₗ D ∘ₗ J) x)) =
      RCLike.re (inner 𝕜 (J x) (D (J x))) := by
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  have hinj : Function.Injective (J.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hpos := hV x x.property (fun h => hx0 (Subtype.ext h))
    rw [hval] at hpos
    have hJ : J x = 0 := hx
    rw [hJ, map_zero, inner_zero_left, map_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [← hVdim, ← LinearMap.finrank_range_of_inj hinj, LinearMap.range_domRestrict]
  apply (posIndex_isGreatest hD).2
  refine ⟨V.map J, rfl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hx0
  have hx0' : x ≠ 0 := by
    rintro rfl
    exact hx0 (map_zero J)
  rw [← hval]
  exact hV x hx hx0'

/-- Sylvester's law of inertia: congruence by an invertible map preserves `n₊`. -/
theorem posIndex_conj_equiv {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric) (J : F ≃ₗ[𝕜] E) :
    posIndex (isSymmetric_conj hD J.toLinearMap) = posIndex hD := by
  apply le_antisymm (posIndex_conj_le hD J.toLinearMap)
  have h := posIndex_conj_le (isSymmetric_conj hD J.toLinearMap) J.symm.toLinearMap
  have heq : (J.symm.toLinearMap.adjoint ∘ₗ (J.toLinearMap.adjoint ∘ₗ D ∘ₗ J.toLinearMap) ∘ₗ
      J.symm.toLinearMap) = D := by
    have hadj : J.symm.toLinearMap.adjoint ∘ₗ J.toLinearMap.adjoint = LinearMap.id := by
      rw [← LinearMap.adjoint_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.adjoint_id]
    ext x
    have h1 := LinearMap.congr_fun hadj (D (J (J.symm x)))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1 ⊢
    exact h1
  calc posIndex hD = posIndex (isSymmetric_conj (isSymmetric_conj hD J.toLinearMap)
        J.symm.toLinearMap) := by
          congr 1
          exact heq.symm
    _ ≤ _ := h

/-! ## Courant–Fischer -/

/-- Max–min principle: `λ_k` is the largest `a` admitting a `(k+1)`-dimensional subspace with
Rayleigh quotient at least `a`. -/
theorem eigenvalue_isGreatest {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric)
    (k : Fin (finrank 𝕜 E)) :
    IsGreatest {a : ℝ | ∃ V : Submodule 𝕜 E, k.val < finrank 𝕜 V ∧
      ∀ x ∈ V, a * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (D x))} (hD.eigenvalues rfl k) := by
  refine ⟨⟨leadingSubspace (hD.eigenvectorBasis rfl) (k.val + 1), ?_,
    fun x hx => SpectralMinMax.leading_rayleigh D hD k hx⟩, ?_⟩
  · rw [finrank_leadingSubspace, Nat.min_eq_left k.isLt]
    exact Nat.lt_succ_self _
  · rintro a ⟨V, hV, hlow⟩
    exact SpectralMinMax.le_eigenvalue_of_subspace D hD k V a hV hlow

/-- Min–max principle: `λ_k` is the least `a` admitting a subspace of codimension at most `k`
with Rayleigh quotient at most `a`. -/
theorem eigenvalue_isLeast {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric)
    (k : Fin (finrank 𝕜 E)) :
    IsLeast {a : ℝ | ∃ W : Submodule 𝕜 E, finrank 𝕜 E ≤ k.val + finrank 𝕜 W ∧
      ∀ x ∈ W, RCLike.re (inner 𝕜 x (D x)) ≤ a * ‖x‖ ^ 2} (hD.eigenvalues rfl k) := by
  refine ⟨⟨(leadingSubspace (hD.eigenvectorBasis rfl) k.val)ᗮ, ?_,
    fun x hx => SpectralMinMax.trailing_rayleigh D hD k hx⟩, ?_⟩
  · have hd := Submodule.finrank_add_finrank_orthogonal
      (leadingSubspace (hD.eigenvectorBasis rfl) k.val)
    rw [finrank_leadingSubspace, Nat.min_eq_left k.isLt.le] at hd
    omega
  · rintro a ⟨W, hW, hupp⟩
    exact SpectralMinMax.eigenvalue_le_of_subspace D hD k W a hW hupp

/-! ## Matrix bridge -/

/-- The number of positive eigenvalues of a Hermitian matrix is the operator `n₊` of its
Euclidean action. -/
theorem matrix_posIndex_eq {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    (Finset.univ.filter fun i => 0 < hA.eigenvalues i).card =
      posIndex (D := Matrix.toEuclideanLin A) (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) := by
  rw [posIndex_eq_card _ (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))]
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  apply Finset.card_bij (fun i _ => e.symm i)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i _ j _ h
    exact e.symm.injective h
  · intro j hj
    refine ⟨e j, ?_, e.symm_apply_apply j⟩
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    change 0 < hA.eigenvalues₀ (e.symm (e j))
    rw [e.symm_apply_apply]
    exact hj.2

end

end Isoholonomic.Foundation
