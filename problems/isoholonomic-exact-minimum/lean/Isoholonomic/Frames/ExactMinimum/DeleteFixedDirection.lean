import Isoholonomic.Frames.ExactMinimum.AbnormalReduction
import Isoholonomic.Frames.ExactMinimum.ExactLengthStatement

namespace Isoholonomic.DeleteFixedDirection

open Matrix Set Filter MeasureTheory
open Isoholonomic.ControlModel
open scoped Matrix.Norms.Frobenius BigOperators

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

abbrev Before (κ ν : Type*) := Matrix ((Unit ⊕ κ) ⊕ ν) ((Unit ⊕ κ) ⊕ ν) ℂ
abbrev After (κ ν : Type*) := Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ

/-- Move the fixed top coordinate to its own ambient block. -/
def regroup (M : Before κ ν) : Matrix (Unit ⊕ (κ ⊕ ν)) (Unit ⊕ (κ ⊕ ν)) ℂ :=
  Matrix.reindex (Equiv.sumAssoc Unit κ ν) (Equiv.sumAssoc Unit κ ν) M

/-- The ambient compression after removing the fixed top coordinate. -/
def compress (M : Before κ ν) : After κ ν := (regroup M).toBlocks₂₂

/-- Delete the first row of the coupling, retaining the same normal dimension. -/
noncomputable def compressControl (x : Coupling (Unit ⊕ κ) ν) : Coupling κ ν :=
  couplingCoordinates ((couplingMatrix x).submatrix Sum.inr id)

omit [Fintype κ] [Fintype ν] in
@[simp] theorem couplingMatrix_compressControl (x : Coupling (Unit ⊕ κ) ν) :
    couplingMatrix (compressControl x) = (couplingMatrix x).submatrix Sum.inr id :=
  couplingMatrix_coordinates _

/-- Deleting a zero row preserves the coupling energy. -/
theorem compressControl_norm_sq (x : Coupling (Unit ⊕ κ) ν)
    (hx : ∀ j : ν, couplingMatrix x (Sum.inl ()) j = 0) :
    ‖compressControl x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [coupling_norm_sq, coupling_norm_sq, couplingMatrix_compressControl, Fintype.sum_sum_type]
  simp [Matrix.submatrix_apply, hx]

omit [Fintype κ] [Fintype ν] in
theorem regroup_body (x : Coupling (Unit ⊕ κ) ν)
    (hx : ∀ j : ν, couplingMatrix x (Sum.inl ()) j = 0) :
    regroup (body x) = Matrix.fromBlocks 0 0 0 (body (compressControl x)) := by
  ext i j
  rcases i with ⟨⟨⟩⟩ | (i | i) <;> rcases j with ⟨⟨⟩⟩ | (j | j) <;>
    simp [regroup, Equiv.sumAssoc, body, Matrix.conjTranspose_apply, Matrix.submatrix_apply, hx]

private theorem block_form_of_fixed_unit {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ) (hU : Mᴴ * M = 1)
    (hf : M *ᵥ Pi.single (Sum.inl ()) 1 = Pi.single (Sum.inl ()) 1) :
    M = Matrix.fromBlocks 1 0 0 M.toBlocks₂₂ := by
  let e : Unit ⊕ J → ℂ := Pi.single (Sum.inl ()) 1
  have hs : Mᴴ *ᵥ e = e := by
    calc
      _ = Mᴴ *ᵥ (M *ᵥ e) := by rw [show M *ᵥ e = e from hf]
      _ = _ := by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hc (i : Unit ⊕ J) : M i (Sum.inl ()) = e i := by
    simpa only [e, Matrix.mulVec_single_one, Matrix.col_apply] using congr_fun hf i
  have hr (j : J) : M (Sum.inl ()) (Sum.inr j) = 0 := by
    apply star_eq_zero.mp
    simpa [e, Matrix.mulVec_single_one, Matrix.conjTranspose_apply] using congr_fun hs (Sum.inr j)
  ext i j
  rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j
  · simp [hc, e]
  · simp [hr]
  · simp [hc, e]
  · rfl

section Decidable

variable [DecidableEq κ] [DecidableEq ν]

omit [DecidableEq κ] [DecidableEq ν] in
private theorem regroup_mul (X Y : Before κ ν) :
    regroup (X * Y) = regroup X * regroup Y := by
  classical
  exact (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumAssoc Unit κ ν)).map_mul X Y

omit [Fintype κ] [Fintype ν] in
private theorem regroup_one : regroup (1 : Before κ ν) = 1 :=
  Matrix.submatrix_one_equiv (Equiv.sumAssoc Unit κ ν).symm

omit [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
private theorem regroup_star (M : Before κ ν) : regroup Mᴴ = (regroup M)ᴴ := rfl

/-- A unitary matrix that fixes the selected coordinate has an identity direct summand. -/
theorem regroup_eq_of_fixes (M : Before κ ν) (hU : Mᴴ * M = 1)
    (hf : M *ᵥ Pi.single (Sum.inl (Sum.inl ())) 1 = Pi.single (Sum.inl (Sum.inl ())) 1) :
    regroup M = Matrix.fromBlocks 1 0 0 (compress M) := by
  apply block_form_of_fixed_unit
  · rw [← regroup_star, ← regroup_mul, hU, regroup_one]
  · rw [Matrix.mulVec_single_one]
    ext i
    have hc := congr_fun hf ((Equiv.sumAssoc Unit κ ν).symm i)
    rcases i with ⟨⟨⟩⟩ | (i | i) <;>
      simpa [regroup, Equiv.sumAssoc, Matrix.mulVec_single_one] using hc

/-- The compressed matrix is unitary whenever the original matrix fixes the selected coordinate. -/
theorem compress_unitary (M : Before κ ν) (hU : Mᴴ * M = 1)
    (hf : M *ᵥ Pi.single (Sum.inl (Sum.inl ())) 1 = Pi.single (Sum.inl (Sum.inl ())) 1) :
    (compress M)ᴴ * compress M = 1 := by
  have h := congrArg (fun N : Before κ ν => compress N) hU
  change (regroup (Mᴴ * M)).toBlocks₂₂ = (regroup (1 : Before κ ν)).toBlocks₂₂ at h
  rw [regroup_mul, regroup_star, regroup_one, regroup_eq_of_fixes M hU hf] at h
  have h1 : (1 : Matrix (Unit ⊕ (κ ⊕ ν)) (Unit ⊕ (κ ⊕ ν)) ℂ).toBlocks₂₂ = 1 := by
    rw [← Matrix.fromBlocks_one (l := Unit) (m := κ ⊕ ν)]
    rfl
  simpa [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, h1] using h

/-- The horizontal equation projects to the compressed horizontal equation. -/
theorem compress_mul_body (M : Before κ ν) (x : Coupling (Unit ⊕ κ) ν)
    (hU : Mᴴ * M = 1)
    (hf : M *ᵥ Pi.single (Sum.inl (Sum.inl ())) 1 = Pi.single (Sum.inl (Sum.inl ())) 1)
    (hx : ∀ j : ν, couplingMatrix x (Sum.inl ()) j = 0) :
    compress (M * body x) = compress M * body (compressControl x) := by
  unfold compress at *
  rw [regroup_mul, regroup_eq_of_fixes M hU hf, regroup_body x hx, Matrix.fromBlocks_multiply]
  simp [compress]

omit [Fintype κ] [Fintype ν] in
/-- The initial identity survives compression. -/
@[simp] theorem compress_one : compress (1 : Before κ ν) = 1 := by
  rw [compress, regroup_one, ← Matrix.fromBlocks_one (l := Unit) (m := κ ⊕ ν)]
  rfl

end Decidable

omit [Fintype κ] [Fintype ν] in
/-- The original terminal block and the compressed terminal block retain the same normal factor. -/
theorem compress_endpoint (Γ : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ) (D : Matrix ν ν ℂ) :
    compress (Matrix.fromBlocks Γ 0 0 D) = Matrix.fromBlocks Γ.toBlocks₂₂ 0 0 D := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

/-- Compression is a continuous real-linear map on ambient matrices. -/
noncomputable def compressCLM : Before κ ν →L[ℝ] After κ ν :=
  (show Before κ ν →ₗ[ℝ] After κ ν from
    { toFun := compress
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

theorem compress_path_ac (Q : ℝ → Before κ ν)
    (hQ : AbsolutelyContinuousOnInterval Q 0 1) :
    AbsolutelyContinuousOnInterval (fun t => compress (Q t)) 0 1 := by
  let L : Before κ ν →L[ℝ] After κ ν := compressCLM
  obtain ⟨C, hC, hbound⟩ := L.bound
  apply Isoholonomic.ControlPath.ac_of_dist_le (hQ.const_smul C)
  intro a _ b _
  change dist (L (Q a)) (L (Q b)) ≤ dist (C • Q a) (C • Q b)
  rw [dist_smul₀, Real.norm_of_nonneg hC.le, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hbound _

theorem compress_path_deriv [DecidableEq κ] [DecidableEq ν]
    {Q : ℝ → Before κ ν} {x : ℝ → Coupling (Unit ⊕ κ) ν}
    (hU : ∀ t ∈ uIcc 0 1, (Q t)ᴴ * Q t = 1)
    (hf : ∀ t ∈ uIcc 0 1,
      Q t *ᵥ Pi.single (Sum.inl (Sum.inl ())) 1 = Pi.single (Sum.inl (Sum.inl ())) 1)
    (hx : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → ∀ j : ν, couplingMatrix (x t) (Sum.inl ()) j = 0)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt Q (Q t * body (x t)) t) :
    ∀ᵐ t : ℝ, t ∈ uIcc 0 1 →
      HasDerivAt (fun s => compress (Q s)) (compress (Q t) * body (compressControl (x t))) t := by
  filter_upwards [hx, hD] with t htX htD ht
  have hd := (compressCLM (κ := κ) (ν := ν)).hasFDerivAt.comp_hasDerivAt t (htD ht)
  exact hd.congr_deriv (compress_mul_body (Q t) (x t) (hU t ht) (hf t ht) (htX ht))

/-- Deleting a fixed top coordinate removes exactly one eigenvalue equal to one. -/
theorem roots_compress_gate [DecidableEq κ]
    (Γ : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ) (hΓ : Γᴴ * Γ = 1)
    (hf : Γ *ᵥ Pi.single (Sum.inl ()) 1 = Pi.single (Sum.inl ()) 1) :
    Γ.charpoly.roots = {1} + Γ.toBlocks₂₂.charpoly.roots := by
  have hc : Γ.charpoly = (Polynomial.X - Polynomial.C 1) * Γ.toBlocks₂₂.charpoly := by
    conv_lhs => rw [block_form_of_fixed_unit Γ hΓ hf]
    simp [Matrix.charpoly_one]
  rw [hc, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    Γ.toBlocks₂₂.charpoly_monic.ne_zero), Polynomial.roots_X_sub_C]

/-- The full sorted list of nonunit phases, with multiplicity, is preserved. -/
theorem nonunitPhases_compress_gate [DecidableEq κ]
    (Γ : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ) (hΓ : Γᴴ * Γ = 1)
    (hf : Γ *ᵥ Pi.single (Sum.inl ()) 1 = Pi.single (Sum.inl ()) 1) :
    Isoholonomic.ExactLength.nonunitPhases Γ =
      Isoholonomic.ExactLength.nonunitPhases Γ.toBlocks₂₂ := by
  unfold Isoholonomic.ExactLength.nonunitPhases
  rw [roots_compress_gate Γ hΓ hf]
  simp [Isoholonomic.ExactLength.phaseParameter]

private def extendCouplingMatrix (B : Matrix κ ν ℂ) : Matrix (Unit ⊕ κ) ν ℂ :=
  Matrix.of fun i j => Sum.elim (fun _ => 0) (fun k => B k j) i

/-- Add a zero coupling row in the deleted direction. -/
noncomputable def extendControl (x : Coupling κ ν) : Coupling (Unit ⊕ κ) ν :=
  couplingCoordinates (extendCouplingMatrix (couplingMatrix x))

omit [Fintype κ] [Fintype ν] in
private theorem couplingMatrix_extendControl (x : Coupling κ ν) :
    couplingMatrix (extendControl x) = extendCouplingMatrix (couplingMatrix x) :=
  couplingMatrix_coordinates _

omit [Fintype κ] [Fintype ν] in
@[simp] theorem extendControl_zero_row (x : Coupling κ ν) (j : ν) :
    couplingMatrix (extendControl x) (Sum.inl ()) j = 0 := by
  rw [couplingMatrix_extendControl]
  rfl

omit [Fintype κ] [Fintype ν] in
@[simp] theorem compressControl_extendControl (x : Coupling κ ν) :
    compressControl (extendControl x) = x := by
  unfold compressControl
  rw [couplingMatrix_extendControl]
  exact couplingCoordinates_matrix x

theorem extendControl_norm_sq (x : Coupling κ ν) : ‖extendControl x‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [compressControl_extendControl] using
    (compressControl_norm_sq (extendControl x) (extendControl_zero_row x)).symm

private def unregroup (M : Matrix (Unit ⊕ (κ ⊕ ν)) (Unit ⊕ (κ ⊕ ν)) ℂ) : Before κ ν :=
  Matrix.reindex (Equiv.sumAssoc Unit κ ν).symm (Equiv.sumAssoc Unit κ ν).symm M

omit [Fintype κ] [Fintype ν] in
private theorem regroup_unregroup (M : Matrix (Unit ⊕ (κ ⊕ ν)) (Unit ⊕ (κ ⊕ ν)) ℂ) :
    regroup (unregroup M) = M := by
  ext i j
  simp [regroup, unregroup, Matrix.reindex_apply]

omit [Fintype κ] [Fintype ν] in
private theorem regroup_injective : Function.Injective (regroup (κ := κ) (ν := ν)) :=
  (Matrix.reindex (Equiv.sumAssoc Unit κ ν) (Equiv.sumAssoc Unit κ ν)).injective

/-- Restore the deleted coordinate as a constant identity summand. -/
def extend (M : After κ ν) : Before κ ν :=
  unregroup (Matrix.fromBlocks 1 0 0 M)

/-- Restore the deleted coordinate of a tangent matrix as zero. -/
noncomputable def extendLinear : After κ ν →L[ℝ] Before κ ν :=
  (show After κ ν →ₗ[ℝ] Before κ ν from
    { toFun := fun M => unregroup (Matrix.fromBlocks 0 0 0 M)
      map_add' := fun X Y => by
        apply regroup_injective
        rw [regroup_unregroup]
        ext i j
        rcases i with ⟨⟨⟩⟩ | (i | i) <;> rcases j with ⟨⟨⟩⟩ | (j | j) <;>
          simp [regroup, unregroup, Matrix.reindex_apply]
      map_smul' := fun c X => by
        apply regroup_injective
        rw [regroup_unregroup]
        ext i j
        rcases i with ⟨⟨⟩⟩ | (i | i) <;> rcases j with ⟨⟨⟩⟩ | (j | j) <;>
          simp [regroup, unregroup, Matrix.reindex_apply] }).toContinuousLinearMap

omit [Fintype κ] [Fintype ν] in
theorem regroup_extend (M : After κ ν) :
    regroup (extend M) = Matrix.fromBlocks 1 0 0 M :=
  regroup_unregroup _

private theorem extend_eq_add (M : After κ ν) :
    extend M = extend 0 + extendLinear M := by
  apply regroup_injective
  ext i j
  rcases i with ⟨⟨⟩⟩ | (i | i) <;> rcases j with ⟨⟨⟩⟩ | (j | j) <;>
    simp [extend, extendLinear, regroup, unregroup, Matrix.reindex_apply]

section Decidable
variable [DecidableEq κ] [DecidableEq ν]

/-- Extending a unitary matrix adds a unitary identity block. -/
theorem extend_unitary (M : After κ ν) (hU : Mᴴ * M = 1) :
    (extend M)ᴴ * extend M = 1 := by
  apply regroup_injective
  rw [regroup_mul, regroup_star, regroup_extend, regroup_one]
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hU, Matrix.fromBlocks_one]

omit [Fintype κ] [Fintype ν] in
@[simp] theorem extend_one : extend (1 : After κ ν) = 1 := by
  apply regroup_injective
  rw [regroup_extend, regroup_one, Matrix.fromBlocks_one]

omit [DecidableEq κ] [DecidableEq ν] in
theorem extendLinear_mul_body (M : After κ ν) (x : Coupling κ ν) :
    extendLinear (M * body x) = extend M * body (extendControl x) := by
  classical
  apply regroup_injective
  change regroup (unregroup (Matrix.fromBlocks 0 0 0 (M * body x))) = _
  rw [regroup_unregroup, regroup_mul, regroup_extend,
    regroup_body (extendControl x) (extendControl_zero_row x), compressControl_extendControl]
  simp [Matrix.fromBlocks_multiply]

omit [DecidableEq κ] [DecidableEq ν] in
theorem extend_path_deriv {Q : ℝ → After κ ν} {x : ℝ → Coupling κ ν}
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt Q (Q t * body (x t)) t) :
    ∀ᵐ t : ℝ, t ∈ uIcc 0 1 →
      HasDerivAt (fun s => extend (Q s)) (extend (Q t) * body (extendControl (x t))) t := by
  classical
  filter_upwards [hD] with t htD ht
  have hd := (extendLinear (κ := κ) (ν := ν)).hasFDerivAt.comp_hasDerivAt t (htD ht)
  have hfun : (fun s => extend (Q s)) = (fun s => extend 0 + extendLinear (Q s)) :=
    funext fun s => extend_eq_add (Q s)
  rw [hfun, ← extendLinear_mul_body]
  exact hd.const_add (extend (0 : After κ ν))

end Decidable

/-- The extension is absolutely continuous with the original path. -/
theorem extend_path_ac (Q : ℝ → After κ ν)
    (hQ : AbsolutelyContinuousOnInterval Q 0 1) :
    AbsolutelyContinuousOnInterval (fun t => extend (Q t)) 0 1 := by
  let L : After κ ν →L[ℝ] Before κ ν := extendLinear
  obtain ⟨C, hC, hbound⟩ := L.bound
  apply Isoholonomic.ControlPath.ac_of_dist_le (hQ.const_smul C)
  intro a _ b _
  rw [dist_smul₀, Real.norm_of_nonneg hC.le, dist_eq_norm, dist_eq_norm]
  have hdiff : extend (Q a) - extend (Q b) = L (Q a - Q b) := by
    rw [map_sub, extend_eq_add (Q a), extend_eq_add (Q b)]
    dsimp [L]
    abel
  rw [hdiff]
  exact hbound _

omit [Fintype ν] in
/-- Extending a competitor recovers the original endpoint when the gate fixes
the deleted coordinate. -/
theorem extend_endpoint [DecidableEq κ]
    (Γ : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ) (D : Matrix ν ν ℂ)
    (hΓ : Γᴴ * Γ = 1)
    (hf : Γ *ᵥ Pi.single (Sum.inl ()) 1 = Pi.single (Sum.inl ()) 1) :
    extend (Matrix.fromBlocks Γ.toBlocks₂₂ 0 0 D) = Matrix.fromBlocks Γ 0 0 D := by
  apply regroup_injective
  rw [regroup_extend]
  conv_rhs => rw [block_form_of_fixed_unit Γ hΓ hf]
  ext i j
  rcases i with ⟨⟨⟩⟩ | (i | i) <;> rcases j with ⟨⟨⟩⟩ | (j | j) <;> rfl

/-- Coupling compression as a bounded real-linear operator. -/
noncomputable def compressControlCLM : Coupling (Unit ⊕ κ) ν →L[ℝ] Coupling κ ν :=
  (show Coupling (Unit ⊕ κ) ν →ₗ[ℝ] Coupling κ ν from
    { toFun := compressControl
      map_add' := fun x y => by
        ext a
        rcases a with ⟨i, j, k⟩
        fin_cases k <;> simp [compressControl, couplingCoordinates, couplingMatrix]
      map_smul' := fun c x => by
        ext a
        rcases a with ⟨i, j, k⟩
        fin_cases k <;> simp [compressControl, couplingCoordinates, couplingMatrix]
    }).toContinuousLinearMap

@[simp] theorem compressControlCLM_apply (x : Coupling (Unit ⊕ κ) ν) :
    compressControlCLM x = compressControl x := rfl

/-- Zero-row extension as a bounded real-linear operator. -/
noncomputable def extendControlCLM : Coupling κ ν →L[ℝ] Coupling (Unit ⊕ κ) ν :=
  (show Coupling κ ν →ₗ[ℝ] Coupling (Unit ⊕ κ) ν from
    { toFun := extendControl
      map_add' := fun x y => by
        ext a
        rcases a with ⟨i | i, j, k⟩
        all_goals fin_cases k <;>
          simp [extendControl, extendCouplingMatrix, couplingCoordinates, couplingMatrix]
      map_smul' := fun c x => by
        ext a
        rcases a with ⟨i | i, j, k⟩
        all_goals fin_cases k <;>
          simp [extendControl, extendCouplingMatrix, couplingCoordinates, couplingMatrix]
    }).toContinuousLinearMap

@[simp] theorem extendControlCLM_apply (x : Coupling κ ν) :
    extendControlCLM x = extendControl x := rfl

end Isoholonomic.DeleteFixedDirection

#print axioms Isoholonomic.DeleteFixedDirection.compress_path_deriv
#print axioms Isoholonomic.DeleteFixedDirection.compressControl_norm_sq

#print axioms Isoholonomic.DeleteFixedDirection.nonunitPhases_compress_gate

#print axioms Isoholonomic.DeleteFixedDirection.extend_path_deriv
#print axioms Isoholonomic.DeleteFixedDirection.extend_endpoint
