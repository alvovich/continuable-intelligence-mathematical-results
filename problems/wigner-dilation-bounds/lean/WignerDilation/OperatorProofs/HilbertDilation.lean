import WignerDilation.OperatorProofs.OperatorEffects
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

open WignerDilation.OperatorProofs.Support

namespace WignerDilation.OperatorProofs

open scoped BigOperators InnerProductSpace
open ContinuousLinearMap

universe u v

variable {ι : Type u} {H : Type v} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The finite Hilbert direct sum indexed by all sign vertices. -/
abbrev SignHilbert (ι : Type u) (H : Type v) := PiLp 2 (fun _ : Signs ι => H)

private noncomputable def stack (V : Signs ι → H →L[ℂ] H) : H →L[ℂ] SignHilbert ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi V)

omit [Fintype ι] [DecidableEq ι] [CompleteSpace H] in
private theorem stack_apply (V : Signs ι → H →L[ℂ] H) (x : H) (ε : Signs ι) :
    stack V x ε = V ε x := rfl

/-- The diagonal operator on the sign-indexed Hilbert direct sum. -/
noncomputable def signDiagonal (w : Signs ι → ℝ) :
    SignHilbert ι H →L[ℂ] SignHilbert ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun ε => w ε •
      (ContinuousLinearMap.proj ε).comp (PiLp.continuousLinearEquiv 2 ℂ _).toContinuousLinearMap)

omit [Fintype ι] [DecidableEq ι] [CompleteSpace H] in
theorem signDiagonal_apply (w : Signs ι → ℝ) (x : SignHilbert ι H) (ε : Signs ι) :
    signDiagonal w x ε = w ε • x ε := rfl

private noncomputable def squareRootStack (E : Signs ι → H →L[ℂ] H) :
    H →L[ℂ] SignHilbert ι H :=
  stack (fun ε => CFC.sqrt (E ε))

private theorem sqrt_inner {E : H →L[ℂ] H} (hE : 0 ≤ E) (x y : H) :
    ⟪CFC.sqrt E x, CFC.sqrt E y⟫_ℂ = ⟪x, E y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  have hs : (CFC.sqrt E).adjoint = CFC.sqrt E := (CFC.sqrt_nonneg E).star_eq
  rw [hs]
  change ⟪x, (CFC.sqrt E * CFC.sqrt E) y⟫_ℂ = ⟪x, E y⟫_ℂ
  rw [CFC.sqrt_mul_sqrt_self E hE]

/-- Compressing the direct-sum diagonal through the column of square roots computes the
weighted operator sum, including normalization and sign moments. -/
theorem squareRootStack_compression {E : Signs ι → H →L[ℂ] H} (hE : ∀ ε, 0 ≤ E ε)
    (w : Signs ι → ℝ) :
    (squareRootStack E).adjoint ∘L signDiagonal w ∘L squareRootStack E =
      ∑ ε, w ε • E ε := by
  ext x
  apply ext_inner_left ℂ
  intro y
  simp only [comp_apply, adjoint_inner_right, PiLp.inner_apply, signDiagonal_apply,
    squareRootStack, stack_apply, sum_apply, inner_sum, smul_apply,
    inner_smul_right_eq_smul, sqrt_inner (hE _) y x]

omit [Fintype ι] [DecidableEq ι] [CompleteSpace H] in
private theorem diagonal_one :
    signDiagonal (H := H) (1 : Signs ι → ℝ) = 1 := by
  ext x ε
  simp [signDiagonal_apply]

private theorem signDiagonal_sa (w : Signs ι → ℝ) :
    IsSelfAdjoint (signDiagonal (H := H) w) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  simp [PiLp.inner_apply, signDiagonal_apply, inner_smul_left_eq_smul, inner_smul_right_eq_smul]

omit [Fintype ι] [DecidableEq ι] [CompleteSpace H] in
private theorem signDiagonal_mul (w z : Signs ι → ℝ) :
    signDiagonal (H := H) w * signDiagonal z = signDiagonal (w * z) := by
  ext x ε
  simp [signDiagonal_apply, smul_smul]

/-- A Hilbert-space dilation uses an isometry and pairwise commuting normal contractions. -/
def HasNormalDilation (Y : ι → H →L[ℂ] H) : Prop :=
  ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K)
    (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (V : H →L[ℂ] K) (T : ι → K →L[ℂ] K),
      Isometry V ∧ (∀ i, IsStarNormal (T i)) ∧ (∀ i j, Commute (T i) (T j)) ∧
        (∀ i, ‖T i‖ ≤ 1) ∧ ∀ i, V.adjoint ∘L T i ∘L V = Y i

/-- A joint family of positive sign effects realizes an actual dilation on a finite
direct sum of copies of the original Hilbert space. -/
theorem OperatorJoint.hasNormalDilation {Y : ι → H →L[ℂ] H} {E : Signs ι → H →L[ℂ] H}
    (h : OperatorJoint Y E) : HasNormalDilation Y := by
  let V := squareRootStack E
  let T (i : ι) := signDiagonal (H := H) (fun ε => sign ε i)
  have hsa i : IsSelfAdjoint (T i) := signDiagonal_sa _
  refine ⟨SignHilbert ι H, inferInstance, inferInstance, inferInstance, V, T, ?_,
    fun i => (hsa i).isStarNormal, ?_, ?_,
      fun i => (squareRootStack_compression h.positive _).trans (h.moment i)⟩
  · apply V.isometry_iff_adjoint_comp_self.mpr
    have h₀ := squareRootStack_compression h.positive (1 : Signs ι → ℝ)
    rw [diagonal_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h₀
    simpa using h₀.trans (by simpa using h.total)
  · intro i j
    change T i * T j = T j * T i
    dsimp [T]
    rw [signDiagonal_mul, signDiagonal_mul, mul_comm]
  · intro i
    have hs : T i * T i = 1 := by
      dsimp [T]
      rw [signDiagonal_mul, ← diagonal_one]
      congr 1
      funext ε
      exact sign_sq ε i
    have hn := CStarRing.norm_star_mul_self (x := T i)
    rw [(hsa i).star_eq, hs] at hn
    have h₁ : ‖(1 : SignHilbert ι H →L[ℂ] SignHilbert ι H)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (T i)]

end WignerDilation.OperatorProofs
