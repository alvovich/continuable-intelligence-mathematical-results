import WignerDilation.OperatorProofs.DilationEquivalence
import Mathlib.Analysis.InnerProductSpace.l2Space

open WignerDilation.OperatorProofs.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators InnerProductSpace
open ContinuousLinearMap

/-- Full Fock space on an alphabet, realized as square-summable complex word coordinates. -/
noncomputable abbrev WordFock (ι : Type*) := lp (fun _ : List ι => ℂ) 2

noncomputable abbrev FockOperator (ι : Type*) := WordFock ι →L[ℂ] WordFock ι

variable {ι : Type*} [DecidableEq ι]

private def prependVector (i : ι) (x : WordFock ι) : List ι → ℂ
  | [] => 0
  | j :: w => if j = i then x w else 0

omit [DecidableEq ι] in
private theorem cons_injective (i : ι) : Function.Injective (List.cons i) := by
  intro x y h
  exact (List.cons.inj h).2

private theorem prependVector_outside (i : ι) (x : WordFock ι) {w : List ι}
    (h : w ∉ Set.range (List.cons i)) : prependVector i x w = 0 := by
  cases w with
  | nil => rfl
  | cons j w =>
    have hji : j ≠ i := fun hji ↦ h ⟨w, by simp [hji]⟩
    simp [prependVector, hji]

private theorem prependVector_in (i : ι) (x : WordFock ι) (w : List ι) :
    prependVector i x (i :: w) = x w := by simp [prependVector]

private theorem twoToReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

private noncomputable def prependLp (i : ι) (x : WordFock ι) : WordFock ι :=
  ⟨prependVector i x, by
    apply memℓp_gen
    have h := (cons_injective i).summable_iff
      (f := fun w ↦ ‖prependVector i x w‖ ^ (2 : ENNReal).toReal)
      (fun w hw ↦ by simp [prependVector_outside i x hw])
    apply h.mp
    have he : (fun w ↦ ‖prependVector i x w‖ ^ (2 : ENNReal).toReal) ∘ List.cons i =
        fun w ↦ ‖x w‖ ^ (2 : ENNReal).toReal := by
      funext w
      simp only [Function.comp_apply, prependVector_in]
    rw [he]
    exact (lp.memℓp x).summable twoToReal_pos⟩

private theorem prependLp_norm (i : ι) (x : WordFock ι) : ‖prependLp i x‖ = ‖x‖ := by
  have he : ‖prependLp i x‖ ^ (2 : ENNReal).toReal = ‖x‖ ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum twoToReal_pos, lp.norm_rpow_eq_tsum twoToReal_pos]
    exact ((cons_injective i).tsum_eq
      (f := fun w ↦ ‖prependVector i x w‖ ^ (2 : ENNReal).toReal)
      (by
        intro w hw
        by_contra h
        apply hw
        simp [prependVector_outside i x h])).symm.trans
        (tsum_congr fun w ↦ by rw [prependVector_in])
  exact Real.rpow_left_injOn twoToReal_pos.ne' (norm_nonneg _) (norm_nonneg _) he

/-- Left creation by a letter on the full Hilbert space of words. -/
noncomputable def creationIsometry (i : ι) : WordFock ι →ₗᵢ[ℂ] WordFock ι where
  toFun := prependLp i
  map_add' x y := by
    apply lp.ext
    funext w
    change prependVector i (x + y) w = prependVector i x w + prependVector i y w
    cases w with
    | nil => simp [prependVector]
    | cons j w =>
      by_cases h : j = i <;> simp [prependVector, h]
  map_smul' r x := by
    apply lp.ext
    funext w
    cases w with
    | nil => simp [prependLp, prependVector]
    | cons j w =>
      by_cases h : j = i <;> simp [prependLp, prependVector, h]
  norm_map' := prependLp_norm i

/-- The bounded operator underlying left creation. -/
noncomputable def creation (i : ι) : FockOperator ι :=
  (creationIsometry i).toContinuousLinearMap

theorem creation_apply (i : ι) (x : WordFock ι) (w : List ι) :
    creation i x w = prependVector i x w := rfl

theorem creation_adjoint_apply (i : ι) (x : WordFock ι) (w : List ι) :
    (creation i).adjoint x w = x (i :: w) := by
  have hs : creation i (lp.single 2 w (1 : ℂ)) = lp.single 2 (i :: w) (1 : ℂ) := by
    apply lp.ext
    funext v
    cases v with
    | nil => simp [creation_apply, prependVector, lp.single_apply]
    | cons j v =>
      by_cases h : j = i
      · subst j
        simp [creation_apply, prependVector, lp.single_apply, Pi.single_apply]
      · simp [creation_apply, prependVector, lp.single_apply, h]
  have hi := (creation i).adjoint_inner_right (lp.single 2 w (1 : ℂ)) x
  rw [hs, lp.inner_single_left, lp.inner_single_left] at hi
  simpa using hi

/-- The multiplication table of the creation operators and their adjoints. -/
theorem creation_adjoint_mul (i j : ι) :
    star (creation i) * creation j = if i = j then 1 else 0 := by
  ext x w
  rw [show (star (creation i) * creation j) x w = (creation i).adjoint (creation j x) w by rfl]
  rw [creation_adjoint_apply, creation_apply]
  by_cases h : i = j <;> simp [prependVector, h]

/-- Projection onto the vacuum given by the empty word. -/
noncomputable def vacuumProjection : FockOperator ι :=
  (lp.singleContinuousLinearMap ℂ (fun _ : List ι => ℂ) 2 []).comp
    (lp.evalCLM ℂ (fun _ : List ι => ℂ) 2 [])

theorem vacuumProjection_apply (x : WordFock ι) (w : List ι) :
    vacuumProjection x w = if w = [] then x [] else 0 := by
  simp [vacuumProjection, lp.evalCLM, lp.single_apply, Pi.single_apply]

theorem vacuumProjection_positive : (0 : FockOperator ι) ≤ vacuumProjection := by
  have h := ContinuousLinearMap.isPositive_adjoint_comp_self
    (lp.evalCLM ℂ (fun _ : List ι => ℂ) 2 [])
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
  convert h using 1
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  simp only [comp_apply, adjoint_inner_right, lp.evalCLM]
  change ⟪y, lp.single 2 [] (x [])⟫_ℂ = ⟪y [], x []⟫_ℂ
  rw [lp.inner_single_right]

variable [Fintype ι]

/-- The mutually orthogonal creation ranges exhaust the complement of the vacuum. -/
theorem creation_sum_range :
    ∑ i : ι, creation i * star (creation i) = 1 - vacuumProjection := by
  ext x w
  have h (i : ι) :
      (creation i * star (creation i)) x w = prependVector i ((creation i).adjoint x) w := rfl
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply, h, sub_apply, lp.coeFn_sub,
    Pi.sub_apply, vacuumProjection_apply]
  cases w with
  | nil => simp [prependVector]
  | cons j v =>
    simp only [List.cons_ne_nil, if_false, sub_zero, prependVector, creation_adjoint_apply]
    simp [Finset.sum_ite_eq]

end WignerDilation.OperatorProofs
