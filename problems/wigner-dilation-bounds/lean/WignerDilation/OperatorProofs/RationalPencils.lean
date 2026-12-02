import WignerDilation.OperatorProofs.PencilFunctionalExtension
import Mathlib.Topology.Instances.Rat
import Mathlib.Analysis.Complex.Basic

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Countably many dense Hermitian affine matrix pencils -/

open Function
open scoped Matrix Matrix.Norms.L2Operator

namespace WignerDilation.OperatorProofs

/-- Rational real and imaginary coordinates before Hermitian projection. -/
abbrev RationalPencilData (d n : ℕ) :=
  Option (Fin d) → Fin n → Fin n → ℚ × ℚ

private noncomputable def complexOfRationalPair (p : ℚ × ℚ) : ℂ :=
  Complex.equivRealProdCLM.symm (((p.1 : ℚ) : ℝ), ((p.2 : ℚ) : ℝ))

private theorem complexOfRationalPair_dense : DenseRange complexOfRationalPair := by
  have dense := (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp dense
    Complex.equivRealProdCLM.symm.continuous

private noncomputable def complexCoefficients {d n : ℕ} (q : RationalPencilData d n) :
    Option (Fin d) → Matrix (Fin n) (Fin n) ℂ :=
  fun i a b => complexOfRationalPair (q i a b)

private theorem complexCoefficients_dense (d n : ℕ) :
    DenseRange (complexCoefficients (d := d) (n := n)) :=
  DenseRange.piMap fun _ => DenseRange.piMap fun _ => DenseRange.piMap
    fun _ => complexOfRationalPair_dense

private noncomputable def hermitianize {d n : ℕ}
    (C : Option (Fin d) → Matrix (Fin n) (Fin n) ℂ) : HermitianPencilCoefficients (Fin d) (Fin n) :=
  ⟨(2 : ℝ)⁻¹ • (C + star C), by
    change IsSelfAdjoint ((2 : ℝ)⁻¹ • (C + star C))
    rw [IsSelfAdjoint, star_smul, star_add, star_star, star_trivial, add_comm]⟩

private theorem hermitianize_surjective (d n : ℕ) :
    Surjective (hermitianize (d := d) (n := n)) := by
  intro C
  refine ⟨C.val, Subtype.ext ?_⟩
  change (2 : ℝ)⁻¹ • (C.val + star C.val) = C.val
  rw [(show IsSelfAdjoint C.val from C.property).star_eq, ← two_smul ℝ C.val, smul_smul]
  norm_num

private theorem hermitianize_continuous (d n : ℕ) :
    Continuous (hermitianize (d := d) (n := n)) := by
  apply Continuous.subtype_mk
  have h : Continuous (fun C : Option (Fin d) → Matrix (Fin n) (Fin n) ℂ => star C) :=
    continuous_star
  have hconst : Continuous (fun _ : Option (Fin d) → Matrix (Fin n) (Fin n) ℂ =>
      (2 : ℝ)⁻¹) := continuous_const
  exact hconst.smul (continuous_id.add h)

/-- Hermitian pencils whose real and imaginary coefficient entries are rational. -/
noncomputable def rationalHermitianPencil {d n : ℕ} (q : RationalPencilData d n) :
    HermitianPencilCoefficients (Fin d) (Fin n) :=
  hermitianize (complexCoefficients q)

theorem rationalHermitianPencil_dense (d n : ℕ) :
    DenseRange (rationalHermitianPencil (d := d) (n := n)) :=
  (hermitianize_surjective d n).denseRange.comp (complexCoefficients_dense d n)
    (hermitianize_continuous d n)

end WignerDilation.OperatorProofs
