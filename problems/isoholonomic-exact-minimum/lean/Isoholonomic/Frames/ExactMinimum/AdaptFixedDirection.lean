import Isoholonomic.Frames.ExactMinimum.DeleteFixedDirection
import Isoholonomic.Frames.ExactMinimum.Completion

namespace Isoholonomic.AdaptFixedDirection

open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius BigOperators
open Isoholonomic.ControlModel

variable {κ κ' ν : Type*} [Fintype κ] [Fintype κ'] [Fintype ν]

/-- Complete a normalized fixed top direction to a unitary basis. -/
theorem exists_adapted_top_basis [DecidableEq κ] (w : κ → ℂ) (hw : w ≠ 0) :
    ∃ (U : Matrix κ (Unit ⊕ Fin (Fintype.card κ - 1)) ℂ) (c : ℝ),
      0 < c ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        U *ᵥ Pi.single (Sum.inl ()) 1 = (c : ℂ) • w := by
  have hw' : ∃ i, w i ≠ 0 := by
    by_contra! h
    apply hw
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hw'
  let s : ℝ := ∑ j, Complex.normSq (w j)
  have hs : 0 < s := Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (w j))
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  let c := (Real.sqrt s)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  have hcs : c * c * s = 1 := by
    have hroot : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    dsimp [c]
    field_simp
    nlinarith only [Real.sq_sqrt hs.le]
  have hcsC : (c : ℂ) * (c : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hcs
  let F : Matrix κ Unit ℂ := Matrix.of fun j _ => (c : ℂ) * w j
  have hF : Fᴴ * F = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    have hterm (j : κ) : (Fᴴ) () j * F j () =
        ((c : ℂ) * (c : ℂ)) * (Complex.normSq (w j) : ℂ) := by
      change star ((c : ℂ) * w j) * ((c : ℂ) * w j) =
        ((c : ℂ) * (c : ℂ)) * (Complex.normSq (w j) : ℂ)
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      calc
        _ = ((c : ℂ) * (c : ℂ)) * (w j * (starRingEnd ℂ) (w j)) := by ring
        _ = _ := by rw [Complex.mul_conj]
    simp only [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
    exact hcsC
  have hcard : Fintype.card Unit ≤ Fintype.card κ := by
    change 0 < Fintype.card κ
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨C, hright, hleft⟩ := Isoholonomic.Completion.exists_unitary_completion F hF hcard
  let U : Matrix κ (Unit ⊕ Fin (Fintype.card κ - 1)) ℂ := Matrix.fromCols F C
  refine ⟨U, c, hc, hleft, hright, ?_⟩
  rw [Matrix.mulVec_single_one]
  ext j
  rfl

/-- A version of adapted basis completion with an arbitrary index type for
the remaining top coordinates, allowing a fixed universe in induction. -/
theorem exists_adapted_top_basis_of_card [DecidableEq κ] [DecidableEq κ']
    (w : κ → ℂ) (hw : w ≠ 0) (hcard : Fintype.card κ = 1 + Fintype.card κ') :
    ∃ (U : Matrix κ (Unit ⊕ κ') ℂ) (c : ℝ),
      0 < c ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        U *ᵥ Pi.single (Sum.inl ()) 1 = (c : ℂ) • w := by
  obtain ⟨V, c, hc, hVL, hVR, hcol⟩ := exists_adapted_top_basis w hw
  have hcard' : Fintype.card κ' = Fintype.card (Fin (Fintype.card κ - 1)) := by
    rw [Fintype.card_fin, hcard]
    omega
  let e : Unit ⊕ κ' ≃ Unit ⊕ Fin (Fintype.card κ - 1) :=
    Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivOfCardEq hcard')
  let U := V.submatrix id e
  refine ⟨U, c, hc, ?_, ?_, ?_⟩
  · have he : Uᴴ * U = (Vᴴ * V).submatrix e e := by
      ext i j
      simp [U, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.submatrix_apply]
    rw [he, hVL, Matrix.submatrix_one_equiv]
  · have he : U * Uᴴ = V * Vᴴ := by
      ext i j
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
      exact e.sum_comp (fun k => V i k * star (V j k))
    rw [he, hVR]
  · rw [Matrix.mulVec_single_one] at hcol ⊢
    exact hcol

/-- Change the top frame while keeping each normal coordinate unchanged. -/
def frameChange [DecidableEq ν] (U : Matrix κ κ' ℂ) : Matrix (κ ⊕ ν) (κ' ⊕ ν) ℂ :=
  Matrix.fromBlocks U 0 0 1

/-- Transfer the control to the new top frame. -/
noncomputable def changeControl (U : Matrix κ κ' ℂ) (x : Coupling κ ν) : Coupling κ' ν :=
  couplingCoordinates (Uᴴ * couplingMatrix x)

omit [Fintype κ'] [Fintype ν] in
@[simp] theorem couplingMatrix_changeControl (U : Matrix κ κ' ℂ) (x : Coupling κ ν) :
    couplingMatrix (changeControl U x) = Uᴴ * couplingMatrix x := couplingMatrix_coordinates _

/-- Change of coupling frame as a bounded real-linear operator. -/
noncomputable def changeControlCLM (U : Matrix κ κ' ℂ) : Coupling κ ν →L[ℝ] Coupling κ' ν :=
  (show Coupling κ ν →ₗ[ℝ] Coupling κ' ν from
    { toFun := changeControl U
      map_add' := fun x y => by
        apply (Function.LeftInverse.injective couplingCoordinates_matrix)
        rw [couplingMatrix_changeControl]
        have h : couplingMatrix (x + y) = couplingMatrix x + couplingMatrix y := by
          ext i j
          apply Complex.ext <;> simp [couplingMatrix]
        rw [h, Matrix.mul_add]
        ext i j
        apply Complex.ext <;> simp [changeControl, couplingMatrix, couplingCoordinates]
      map_smul' := fun c x => by
        apply (Function.LeftInverse.injective couplingCoordinates_matrix)
        rw [couplingMatrix_changeControl]
        have h : couplingMatrix (c • x) = c • couplingMatrix x := by
          ext i j
          apply Complex.ext <;> simp [couplingMatrix]
        rw [h, Matrix.mul_smul]
        ext i j
        apply Complex.ext <;> simp [changeControl, couplingMatrix, couplingCoordinates]
    }).toContinuousLinearMap

@[simp] theorem changeControlCLM_apply (U : Matrix κ κ' ℂ) (x : Coupling κ ν) :
    changeControlCLM U x = changeControl U x := rfl

section Decidable
variable [DecidableEq κ] [DecidableEq κ'] [DecidableEq ν]

omit [Fintype κ] [DecidableEq κ'] in
theorem frameChange_right (U : Matrix κ κ' ℂ) (hU : U * Uᴴ = 1) :
    frameChange (ν := ν) U * (frameChange (ν := ν) U)ᴴ = 1 := by
  simp [frameChange, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hU,
    Matrix.fromBlocks_one]

omit [Fintype κ'] [DecidableEq κ] in
theorem frameChange_left (U : Matrix κ κ' ℂ) (hU : Uᴴ * U = 1) :
    (frameChange (ν := ν) U)ᴴ * frameChange (ν := ν) U = 1 := by
  simp [frameChange, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hU,
    Matrix.fromBlocks_one]

omit [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] in
/-- Ambient variation under the same frame change as the coupling. -/
theorem body_changeControl (U : Matrix κ κ' ℂ) (x : Coupling κ ν) :
    body (changeControl U x) = (frameChange U)ᴴ * body x * frameChange U := by
  simp [frameChange, body, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul]

omit [DecidableEq κ'] [DecidableEq ν] in
/-- A unitary frame change preserves the coupling energy. -/
theorem changeControl_norm_sq (U : Matrix κ κ' ℂ) (hU : U * Uᴴ = 1) (x : Coupling κ ν) :
    ‖changeControl U x‖ ^ 2 = ‖x‖ ^ 2 := by
  classical
  let V := frameChange (ν := ν) U
  have hV : V * Vᴴ = 1 := frameChange_right U hU
  have hx := body_energy x
  have hy := body_energy (changeControl U x)
  rw [body_changeControl] at hy
  change (((Vᴴ * body x * V)ᴴ * (Vᴴ * body x * V)).trace).re =
    2 * ‖changeControl U x‖ ^ 2 at hy
  have hgram : (Vᴴ * body x * V)ᴴ * (Vᴴ * body x * V) =
      Vᴴ * ((body x)ᴴ * body x) * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Vᴴ * (body x)ᴴ * (V * Vᴴ) * body x * V := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hV, Matrix.mul_assoc]
  have htr : (Vᴴ * ((body x)ᴴ * body x) * V).trace = ((body x)ᴴ * body x).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [hgram, htr, hx] at hy
  linarith

/-- Frame change preserves the gate's characteristic polynomial in equal dimensions. -/
theorem charpoly_changeGate (U : Matrix κ κ' ℂ) (hU : U * Uᴴ = 1)
    (hcard : Fintype.card κ' = Fintype.card κ) (Γ : Matrix κ κ ℂ) :
    (Uᴴ * Γ * U).charpoly = Γ.charpoly := by
  rw [Matrix.charpoly_mul_comm_of_le _ _ hcard.ge, hcard, Nat.sub_self, pow_zero,
    one_mul, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- The ambient frame change on a path and its tangent matrices. -/
noncomputable def changeCLM (U : Matrix κ κ' ℂ) :
    Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ →L[ℝ] Matrix (κ' ⊕ ν) (κ' ⊕ ν) ℂ :=
  let V := frameChange (ν := ν) U
  (show Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ →ₗ[ℝ] Matrix (κ' ⊕ ν) (κ' ⊕ ν) ℂ from
    { toFun := fun M => Vᴴ * M * V
      map_add' := fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp [Matrix.mul_smul, Matrix.smul_mul] }).toContinuousLinearMap

omit [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] in
@[simp] theorem changeCLM_apply (U : Matrix κ κ' ℂ) (M : Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ) :
    changeCLM U M = (frameChange U)ᴴ * M * frameChange U := rfl

theorem change_path_ac (U : Matrix κ κ' ℂ) (Q : ℝ → Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ)
    (hQ : AbsolutelyContinuousOnInterval Q 0 1) :
    AbsolutelyContinuousOnInterval (fun t => changeCLM (ν := ν) U (Q t)) 0 1 := by
  let L := changeCLM (ν := ν) U
  obtain ⟨C, hC, hbound⟩ := L.bound
  apply Isoholonomic.ControlPath.ac_of_dist_le (hQ.const_smul C)
  intro a _ b _
  change dist (L (Q a)) (L (Q b)) ≤ dist (C • Q a) (C • Q b)
  rw [dist_smul₀, Real.norm_of_nonneg hC.le, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hbound _

omit [DecidableEq κ'] in
theorem change_path_deriv (U : Matrix κ κ' ℂ) (hU : U * Uᴴ = 1)
    {Q : ℝ → Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ} {x : ℝ → Coupling κ ν}
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc 0 1 → HasDerivAt Q (Q t * body (x t)) t) :
    ∀ᵐ t : ℝ, t ∈ uIcc 0 1 →
      HasDerivAt (fun s => changeCLM U (Q s)) (changeCLM U (Q t) * body (changeControl U (x t))) t
        := by
  filter_upwards [hD] with t htD ht
  let V := frameChange (ν := ν) U
  have hV : V * Vᴴ = 1 := frameChange_right U hU
  apply ((changeCLM (ν := ν) U).hasFDerivAt.comp_hasDerivAt t (htD ht)).congr_deriv
  rw [changeCLM_apply, body_changeControl]
  change Vᴴ * (Q t * body (x t)) * V = (Vᴴ * Q t * V) * (Vᴴ * body (x t) * V)
  symm
  calc
    _ = Vᴴ * Q t * (V * Vᴴ) * body (x t) * V := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [hV, Matrix.mul_assoc]

theorem change_unitary (U : Matrix κ κ' ℂ) (hUL : Uᴴ * U = 1) (hUR : U * Uᴴ = 1)
    (M : Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ) (hM : Mᴴ * M = 1) :
    (changeCLM (ν := ν) U M)ᴴ * changeCLM U M = 1 := by
  let V := frameChange (ν := ν) U
  have hVL : Vᴴ * V = 1 := frameChange_left U hUL
  have hVR : V * Vᴴ = 1 := frameChange_right U hUR
  rw [changeCLM_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  change (Vᴴ * (Mᴴ * V)) * (Vᴴ * M * V) = 1
  calc
    _ = Vᴴ * Mᴴ * (V * Vᴴ) * M * V := by simp only [Matrix.mul_assoc]
    _ = Vᴴ * (Mᴴ * M) * V := by simp [hVR, Matrix.mul_assoc]
    _ = 1 := by simp [hM, hVL]

omit [Fintype κ'] in
@[simp] theorem change_one (U : Matrix κ κ' ℂ) (hU : Uᴴ * U = 1) :
    changeCLM (ν := ν) U (1 : Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ) = 1 := by
  rw [changeCLM_apply, Matrix.mul_one]
  exact frameChange_left U hU

omit [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] in
theorem change_endpoint (U : Matrix κ κ' ℂ) (Γ : Matrix κ κ ℂ) (D : Matrix ν ν ℂ) :
    changeCLM U (Matrix.fromBlocks Γ 0 0 D) = Matrix.fromBlocks (Uᴴ * Γ * U) 0 0 D := by
  simp [changeCLM_apply, frameChange, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

omit [DecidableEq κ] [DecidableEq κ'] [Fintype ν] [DecidableEq ν] in
private theorem conjugate_fixes_vector {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (V : Matrix I J ℂ) (hV : Vᴴ * V = 1) (A : Matrix I I ℂ) (e : J → ℂ)
    (hfixed : A *ᵥ (V *ᵥ e) = V *ᵥ e) : (Vᴴ * A * V) *ᵥ e = e := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfixed, Matrix.mulVec_mulVec, hV,
    Matrix.one_mulVec]

omit [DecidableEq κ] in
/-- The chosen first coordinate is fixed after changing to an adapted frame. -/
theorem change_fixes_first {τ : Type*} [Fintype τ] [DecidableEq τ]
    (U : Matrix κ (Unit ⊕ τ) ℂ) (hU : Uᴴ * U = 1)
    (w : κ → ℂ) (c : ℝ) (hw : U *ᵥ Pi.single (Sum.inl ()) 1 = (c : ℂ) • w)
    (M : Matrix (κ ⊕ ν) (κ ⊕ ν) ℂ)
    (hM : M *ᵥ Sum.elim w (0 : ν → ℂ) = Sum.elim w (0 : ν → ℂ)) :
    (changeCLM U M) *ᵥ Pi.single (Sum.inl (Sum.inl ())) 1 =
      Pi.single (Sum.inl (Sum.inl ())) 1 := by
  let V := frameChange (ν := ν) U
  let e : (Unit ⊕ τ) ⊕ ν → ℂ := Pi.single (Sum.inl (Sum.inl ())) 1
  have hv : V *ᵥ e = (c : ℂ) • Sum.elim w (0 : ν → ℂ) := by
    rw [show V *ᵥ e = V.col (Sum.inl (Sum.inl ())) from Matrix.mulVec_single_one _ _]
    rw [Matrix.mulVec_single_one] at hw
    ext i
    rcases i with i | i
    · exact congr_fun hw i
    · simp [V, frameChange]
  change (Vᴴ * M * V) *ᵥ e = e
  apply conjugate_fixes_vector V (frameChange_left U hU) M e
  rw [hv, Matrix.mulVec_smul, hM]

omit [Fintype ν] [DecidableEq κ] [DecidableEq ν] in
/-- The first coupling row vanishes when the original adjoint coupling
annihilates the fixed direction. -/
theorem change_control_zero_row {τ : Type*} [Fintype τ] [DecidableEq τ]
    (U : Matrix κ (Unit ⊕ τ) ℂ) (w : κ → ℂ) (c : ℝ)
    (hw : U *ᵥ Pi.single (Sum.inl ()) 1 = (c : ℂ) • w)
    (x : Coupling κ ν) (hx : (couplingMatrix x)ᴴ *ᵥ w = 0) (j : ν) :
    couplingMatrix (changeControl U x) (Sum.inl ()) j = 0 := by
  rw [couplingMatrix_changeControl]
  apply star_eq_zero.mp
  change ((Uᴴ * couplingMatrix x)ᴴ) j (Sum.inl ()) = 0
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h : ((couplingMatrix x)ᴴ * U) *ᵥ Pi.single (Sum.inl ()) 1 = 0 := by
    rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul, hx, smul_zero]
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using congr_fun h j

omit [DecidableEq κ] in
/-- The transformed gate fixes the first top coordinate. -/
theorem change_gate_fixes_first {τ : Type*} [Fintype τ] [DecidableEq τ]
    (U : Matrix κ (Unit ⊕ τ) ℂ) (hU : Uᴴ * U = 1)
    (w : κ → ℂ) (c : ℝ) (hw : U *ᵥ Pi.single (Sum.inl ()) 1 = (c : ℂ) • w)
    (Γ : Matrix κ κ ℂ) (hΓ : Γ *ᵥ w = w) :
    (Uᴴ * Γ * U) *ᵥ Pi.single (Sum.inl ()) 1 = Pi.single (Sum.inl ()) 1 := by
  apply conjugate_fixes_vector U hU
  rw [hw, Matrix.mulVec_smul, hΓ]

end Decidable
end Isoholonomic.AdaptFixedDirection

#print axioms Isoholonomic.AdaptFixedDirection.exists_adapted_top_basis
#print axioms Isoholonomic.AdaptFixedDirection.changeControl_norm_sq
#print axioms Isoholonomic.AdaptFixedDirection.charpoly_changeGate

#print axioms Isoholonomic.AdaptFixedDirection.change_path_deriv
#print axioms Isoholonomic.AdaptFixedDirection.change_fixes_first
#print axioms Isoholonomic.AdaptFixedDirection.change_control_zero_row

#print axioms Isoholonomic.AdaptFixedDirection.exists_adapted_top_basis_of_card
