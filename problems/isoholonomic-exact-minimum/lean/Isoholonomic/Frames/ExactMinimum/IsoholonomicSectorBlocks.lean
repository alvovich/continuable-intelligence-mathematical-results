import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Finite phase sectors of a Hermitian generator -/

namespace Isoholonomic.SectorBlocks

open Matrix NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable section

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- The compression of a matrix to the coordinate fiber of a label. -/
def sectorBlock (f : ι → σ) (A : Matrix ι ι ℂ) (c : σ) :
    Matrix {i // f i = c} {i // f i = c} ℂ :=
  A.submatrix Subtype.val Subtype.val

omit [Fintype ι] [DecidableEq ι] [Fintype σ] in
/-- If entries joining different labels vanish, the fiber reindexing is block diagonal. -/
theorem submatrix_sigmaFiberEquiv_eq_blockDiagonal (f : ι → σ) (A : Matrix ι ι ℂ)
    (hA : ∀ i j, f i ≠ f j → A i j = 0) :
    A.submatrix (Equiv.sigmaFiberEquiv f) (Equiv.sigmaFiberEquiv f) =
      blockDiagonal' (sectorBlock f A) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst b
    rw [blockDiagonal'_apply_eq]
    rfl
  · rw [blockDiagonal'_apply_ne _ _ _ hab]
    apply hA i.val j.val
    simpa only [i.property, j.property] using hab

omit [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] in
/-- Restriction preserves Hermitian symmetry on every phase sector. -/
theorem isHermitian_sectorBlock (f : ι → σ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (c : σ) : (sectorBlock f A c).IsHermitian :=
  hA.submatrix Subtype.val

omit [Fintype σ] [DecidableEq σ] in
/-- Matrix exponentials commute with a square coordinate relabeling. -/
theorem exp_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (e : κ ≃ ι) :
    (exp A).submatrix e e = exp (A.submatrix e e) := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hcont : Continuous E := continuous_id.matrix_submatrix e e
  have hball : A ∈ Metric.eball (0 : Matrix ι ι ℂ)
      (expSeries ℂ (Matrix ι ι ℂ)).radius := by
    rw [Metric.mem_eball, expSeries_radius_eq_top]
    exact edist_lt_top _ _
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) E hcont A hball

omit [Fintype σ] in
/-- The exponential of a sector equals the sector of the exponential. -/
theorem exp_sectorBlock [Finite σ] (f : ι → σ) (A : Matrix ι ι ℂ)
    (hA : ∀ i j, f i ≠ f j → A i j = 0) (c : σ) :
    exp (sectorBlock f A c) = sectorBlock f (exp A) c := by
  let := Fintype.ofFinite σ
  let e := Equiv.sigmaFiberEquiv f
  have hexp := exp_submatrix_equiv A e
  rw [submatrix_sigmaFiberEquiv_eq_blockDiagonal f A hA, Matrix.exp_blockDiagonal'] at hexp
  ext i j
  have hij := congrArg (fun M : Matrix (Σ b, {i // f i = b}) (Σ b, {i // f i = b}) ℂ =>
    M ⟨c, i⟩ ⟨c, j⟩) hexp.symm
  let _ (b : σ) : NormedAlgebra ℚ (Matrix {i // f i = b} {i // f i = b} ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  simpa [sectorBlock, e] using hij

omit [Fintype σ] in
/-- A scalar diagonal endpoint restricts to a scalar exponential on its phase fiber. -/
theorem exp_smul_sectorBlock_eq_scalar [Finite σ] (f : ι → σ) (A : Matrix ι ι ℂ) (z : ℂ)
    (hA : ∀ i j, f i ≠ f j → A i j = 0) (g : σ → ℂ)
    (he : exp (z • A) = diagonal (g ∘ f)) (c : σ) :
    exp (z • sectorBlock f A c) = g c • (1 : Matrix {i // f i = c} {i // f i = c} ℂ) := by
  let := Fintype.ofFinite σ
  change exp (sectorBlock f (z • A) c) = _
  rw [exp_sectorBlock, he]
  · unfold sectorBlock
    rw [Matrix.submatrix_diagonal _ Subtype.val Subtype.val_injective]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [i.property]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · intro i j hij
    simp [hA i j hij]

omit [DecidableEq ι] in
/-- Taking the trace commutes with square coordinate relabeling. -/
private theorem trace_submatrix_equiv {κ : Type*} [Fintype κ] (A : Matrix ι ι ℂ) (e : κ ≃ ι) :
    (A.submatrix e e).trace = A.trace := by
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply] using
    Fintype.sum_equiv e (fun i => A (e i) (e i)) (fun i => A i i) (fun _ => rfl)

omit [DecidableEq ι] in
/-- Squared spectral traces add across phase sectors. -/
theorem trace_mul_self_eq_sum_sectors (f : ι → σ) (A : Matrix ι ι ℂ)
    (hA : ∀ i j, f i ≠ f j → A i j = 0) :
    (A * A).trace = ∑ c, (sectorBlock f A c * sectorBlock f A c).trace := by
  rw [← trace_submatrix_equiv (A * A) (Equiv.sigmaFiberEquiv f),
    ← Matrix.submatrix_mul_equiv A A (Equiv.sigmaFiberEquiv f) (Equiv.sigmaFiberEquiv f)
      (Equiv.sigmaFiberEquiv f),
    submatrix_sigmaFiberEquiv_eq_blockDiagonal f A hA, ← blockDiagonal'_mul,
    Matrix.trace_blockDiagonal']

section Normal

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

omit [Fintype σ] [DecidableEq σ] in
/-- Separate the computational and normal coordinates inside a sector. -/
def sectorSumEquiv (a : n → σ) (b : d → σ) (c : σ) :
    ({i // a i = c} ⊕ {j // b j = c}) ≃ {k // Sum.elim a b k = c} :=
  (Equiv.subtypeSum (p := fun k : n ⊕ d => Sum.elim a b k = c)).symm

omit [Fintype σ] [DecidableEq σ] [Fintype n] [Fintype d] [DecidableEq d] in
/-- The normal generator restricted to a phase sector, with its zero normal block retained. -/
def normalSector (a : n → σ) (b : d → σ) (x : n → ℝ) (B : Matrix n d ℂ) (c : σ) :
    Matrix ({i // a i = c} ⊕ {j // b j = c}) ({i // a i = c} ⊕ {j // b j = c}) ℂ :=
  let Bc := B.submatrix (Subtype.val : {i // a i = c} → n)
    (Subtype.val : {j // b j = c} → d)
  fromBlocks (diagonal fun i => (x i.val : ℂ)) Bc Bcᴴ 0

omit [Fintype σ] [DecidableEq σ] [Fintype n] [Fintype d] [DecidableEq d] in
/-- The restricted generator is Hermitian, including repeated labels and empty blocks. -/
theorem normalSector_isHermitian (a : n → σ) (b : d → σ) (x : n → ℝ) (B : Matrix n d ℂ)
    (c : σ) : (normalSector a b x B c).IsHermitian := by
  unfold normalSector
  apply Matrix.IsHermitian.fromBlocks _ rfl (by simp [Matrix.IsHermitian])
  exact Matrix.isHermitian_diagonal_iff.mpr fun _ => by
    simp [IsSelfAdjoint]

omit [Fintype σ] [DecidableEq σ] [Fintype n] [Fintype d] [DecidableEq d] in
/-- The coordinate-fiber restriction and the normal block matrix are the same operator. -/
theorem sectorBlock_normal_eq (a : n → σ) (b : d → σ) (x : n → ℝ) (B : Matrix n d ℂ)
    (c : σ) :
    (sectorBlock (Sum.elim a b) (fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0) c).submatrix
      (sectorSumEquiv a b c) (sectorSumEquiv a b c) = normalSector a b x B c := by
  ext (i | i) (j | j) <;>
    simp [sectorBlock, sectorSumEquiv, normalSector, Equiv.subtypeSum, Matrix.diagonal_apply,
      Subtype.ext_iff, Matrix.conjTranspose_apply]

omit [Fintype σ] [DecidableEq σ] [Fintype n] [Fintype d] [DecidableEq d] in
private theorem normal_off_sector (a : n → σ) (b : d → σ) (x : n → ℝ) (B : Matrix n d ℂ)
    (hB : ∀ i j, a i ≠ b j → B i j = 0) (i j : n ⊕ d)
    (hij : Sum.elim a b i ≠ Sum.elim a b j) :
    fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0 i j = 0 := by
  rcases i with i | i <;> rcases j with j | j
  · change (Matrix.diagonal (fun r : n => (x r : ℂ))) i j = 0
    exact Matrix.diagonal_apply_ne _ (fun h => hij (congrArg a h))
  · exact hB i j hij
  · change star (B j i) = 0
    rw [hB j i (Ne.symm hij), star_zero]
  · rfl

omit [Fintype σ] in
/-- A block with a fixed endpoint phase retains that scalar exponential in explicit normal
coordinates and a zero normal compression. -/
theorem normalSector_exp_eq_scalar [Finite σ] (a : n → σ) (b : d → σ) (x : n → ℝ)
    (B : Matrix n d ℂ) (hB : ∀ i j, a i ≠ b j → B i j = 0)
    (z : ℂ) (g : σ → ℂ)
    (he : exp (z • fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0) =
      diagonal (g ∘ Sum.elim a b)) (c : σ) :
    exp (z • normalSector a b x B c) =
      g c • (1 : Matrix ({i // a i = c} ⊕ {j // b j = c})
        ({i // a i = c} ⊕ {j // b j = c}) ℂ) := by
  let := Fintype.ofFinite σ
  let H := fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0
  let e := sectorSumEquiv a b c
  have hS := exp_smul_sectorBlock_eq_scalar (Sum.elim a b) H z (normal_off_sector a b x B hB) g he c
  let T := sectorBlock (Sum.elim a b) H c
  calc
    exp (z • normalSector a b x B c) = exp ((z • T).submatrix e e) := by
      rw [← sectorBlock_normal_eq]
      rfl
    _ = (exp (z • T)).submatrix e e := (exp_submatrix_equiv (z • T) e).symm
    _ = _ := by
      change (exp (z • sectorBlock (Sum.elim a b) H c)).submatrix e e = _
      rw [hS]
      change (g c) • ((1 : Matrix _ _ ℂ).submatrix e e) = _
      rw [Matrix.submatrix_one_equiv]

omit [DecidableEq d] in
/-- The squared traces in the explicit normal coordinates add to the full generator trace. -/
theorem normalSector_trace_mul_self (a : n → σ) (b : d → σ) (x : n → ℝ)
    (B : Matrix n d ℂ) (hB : ∀ i j, a i ≠ b j → B i j = 0) :
    let H := fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0
    (H * H).trace = ∑ c, (normalSector a b x B c * normalSector a b x B c).trace := by
  intro H
  rw [trace_mul_self_eq_sum_sectors (Sum.elim a b) H (normal_off_sector a b x B hB)]
  apply Finset.sum_congr rfl
  intro c _
  rw [← sectorBlock_normal_eq, Matrix.submatrix_mul_equiv, trace_submatrix_equiv]

end Normal

#print axioms exp_smul_sectorBlock_eq_scalar
#print axioms trace_mul_self_eq_sum_sectors
#print axioms normalSector_exp_eq_scalar
#print axioms normalSector_trace_mul_self

end

end Isoholonomic.SectorBlocks
