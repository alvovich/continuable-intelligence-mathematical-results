import Isoholonomic.Foundation.Inertia
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Cauchy interlacing for isometric compressions -/

namespace Isoholonomic.Foundation

open Module
open scoped InnerProductSpace Matrix

noncomputable section

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- An isometric image of a subspace has its original dimension. -/
private theorem finrank_map_isometry (J : E →ₗᵢ[𝕜] F) (V : Submodule 𝕜 E) :
    finrank 𝕜 (V.map J.toLinearMap) = finrank 𝕜 V := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro x y h
  exact Subtype.ext (J.injective h)

/-- The symmetric compression of an operator along a linear isometry. -/
def isometricCompression (J : E →ₗᵢ[𝕜] F) (D : F →ₗ[𝕜] F) : E →ₗ[𝕜] E :=
  J.toLinearMap.adjoint ∘ₗ D ∘ₗ J.toLinearMap

theorem isSymmetric_isometricCompression (J : E →ₗᵢ[𝕜] F) {D : F →ₗ[𝕜] F}
    (hD : D.IsSymmetric) : (isometricCompression J D).IsSymmetric :=
  hD.adjoint_conj J.toLinearMap

private theorem inner_compression (J : E →ₗᵢ[𝕜] F) (D : F →ₗ[𝕜] F) (x : E) :
    inner 𝕜 x (isometricCompression J D x) = inner 𝕜 (J x) (D (J x)) :=
  LinearMap.adjoint_inner_right J.toLinearMap x (D (J x))

/-- Cauchy interlacing in decreasing order. The (k)-th compressed eigenvalue lies between
the (k)-th and ((k + dim F - dim E))-th ambient eigenvalues, with indices from zero. -/
theorem isometricCompression_interlacing (J : E →ₗᵢ[𝕜] F)
    {D : F →ₗ[𝕜] F} (hD : D.IsSymmetric) (k : Fin (finrank 𝕜 E)) :
    let hC := isSymmetric_isometricCompression J hD
    let hdim := LinearMap.finrank_le_finrank_of_injective
      (f := J.toLinearMap) J.injective
    let upper : Fin (finrank 𝕜 F) := ⟨k.val, k.isLt.trans_le hdim⟩
    let lower : Fin (finrank 𝕜 F) :=
      ⟨k.val + (finrank 𝕜 F - finrank 𝕜 E), by omega⟩
    hD.eigenvalues rfl lower ≤ hC.eigenvalues rfl k ∧
      hC.eigenvalues rfl k ≤ hD.eigenvalues rfl upper := by
  intro hC hdim upper lower
  constructor
  · obtain ⟨W, hW, hray⟩ := (eigenvalue_isLeast hC k).1
    apply (eigenvalue_isLeast hD lower).2
    refine ⟨W.map J.toLinearMap, ?_, ?_⟩
    · rw [finrank_map_isometry]
      change finrank 𝕜 F ≤ k.val + (finrank 𝕜 F - finrank 𝕜 E) + finrank 𝕜 W
      omega
    · rintro y ⟨x, hx, rfl⟩
      simpa only [inner_compression, LinearIsometry.coe_toLinearMap,
        LinearIsometry.norm_map] using hray x hx
  · obtain ⟨V, hV, hray⟩ := (eigenvalue_isGreatest hC k).1
    apply (eigenvalue_isGreatest hD upper).2
    refine ⟨V.map J.toLinearMap, ?_, ?_⟩
    · rw [finrank_map_isometry]
      exact hV
    · rintro y ⟨x, hx, rfl⟩
      simpa only [inner_compression, LinearIsometry.coe_toLinearMap,
        LinearIsometry.norm_map] using hray x hx

/-- Interlacing with separately named dimensions, useful for matrix index types. -/
theorem isometricCompression_interlacing_of_dim (J : E →ₗᵢ[𝕜] F)
    {D : F →ₗ[𝕜] F} (hD : D.IsSymmetric)
    {C : E →ₗ[𝕜] E} (hC : C.IsSymmetric) (hcomp : C = isometricCompression J D)
    {n N : ℕ} (hE : finrank 𝕜 E = n) (hF : finrank 𝕜 F = N)
    (hn : n ≤ N) (k : Fin n) :
    hD.eigenvalues hF ⟨k.val + (N - n), by omega⟩ ≤ hC.eigenvalues hE k ∧
      hC.eigenvalues hE k ≤ hD.eigenvalues hF ⟨k.val, k.isLt.trans_le hn⟩ := by
  subst n
  subst N
  subst C
  exact isometricCompression_interlacing J hD k

section Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype ι] in
private theorem toEuclideanLin_comp [Finite ι] {ν : Type*} [Fintype ν] [DecidableEq ν]
    (A : Matrix ι κ 𝕜) (B : Matrix κ ν 𝕜) :
    Matrix.toEuclideanLin (A * B) = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  let := Fintype.ofFinite ι
  exact Matrix.toLin_mul (PiLp.basisFun 2 𝕜 ν) (PiLp.basisFun 2 𝕜 κ)
    (PiLp.basisFun 2 𝕜 ι) A B

/-- A rectangular complex or real matrix with orthonormal columns as a linear isometry. -/
def matrixLinearIsometry (V : Matrix ι κ 𝕜) (hV : Vᴴ * V = 1) :
    EuclideanSpace 𝕜 κ →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι := by
  have hprod : V.toEuclideanLin.adjoint ∘ₗ V.toEuclideanLin = LinearMap.id := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_comp, hV]
    exact Matrix.toLin_one (PiLp.basisFun 2 𝕜 κ)
  refine ⟨V.toEuclideanLin, fun x => ?_⟩
  have hinner : inner 𝕜 (V.toEuclideanLin x) (V.toEuclideanLin x) = inner 𝕜 x x := by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hprod, LinearMap.id_apply]
  simp only [norm_eq_sqrt_re_inner (𝕜 := 𝕜), hinner]

omit [DecidableEq ι] in
/-- A rectangular orthonormal-column matrix has at most as many columns as rows. -/
theorem card_le_of_matrixLinearIsometry (V : Matrix ι κ 𝕜) (hV : Vᴴ * V = 1) :
    Fintype.card κ ≤ Fintype.card ι := by
  classical
  have hdim := LinearMap.finrank_le_finrank_of_injective
    (f := (matrixLinearIsometry V hV).toLinearMap) (matrixLinearIsometry V hV).injective
  simpa only [finrank_euclideanSpace] using hdim

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Hermitian matrix compression along an orthonormal-column matrix. -/
theorem isHermitian_matrixCompression {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (V : Matrix ι κ 𝕜) : (Vᴴ * H * V).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Matrix Cauchy interlacing in decreasing order, including multiplicities. -/
theorem matrixCompression_interlacing {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    (V : Matrix ι κ 𝕜) (hV : Vᴴ * V = 1) (k : Fin (Fintype.card κ))
    (hn : Fintype.card κ ≤ Fintype.card ι) :
    let hC := isHermitian_matrixCompression hH V
    hH.eigenvalues₀ ⟨k.val + (Fintype.card ι - Fintype.card κ), by omega⟩ ≤ hC.eigenvalues₀ k ∧
      hC.eigenvalues₀ k ≤ hH.eigenvalues₀ ⟨k.val, k.isLt.trans_le hn⟩ := by
  intro hC
  unfold Matrix.IsHermitian.eigenvalues₀
  let J := matrixLinearIsometry V hV
  have hcomp : (Vᴴ * H * V).toEuclideanLin = isometricCompression J H.toEuclideanLin := by
    simp only [Matrix.mul_assoc, toEuclideanLin_comp, isometricCompression,
      J, matrixLinearIsometry, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact isometricCompression_interlacing_of_dim J
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (Matrix.isSymmetric_toEuclideanLin_iff.mpr hC)
    hcomp finrank_euclideanSpace finrank_euclideanSpace hn k

end Matrix

#print axioms isometricCompression_interlacing
#print axioms matrixCompression_interlacing

end

end Isoholonomic.Foundation
