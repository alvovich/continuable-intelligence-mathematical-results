import WignerDilation.OperatorProofs.Support.HermitianTraceDuality
import WignerDilation.OperatorProofs.Support.PositiveMatrixGeometry
import Mathlib.Geometry.Convex.Cone.Basic

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # The actual Hermitian positive cone and its interior -/

namespace WignerDilation.OperatorProofs.Support.HermitianPositiveCone

open Matrix HermitianTraceDuality
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The real convex cone of positive semidefinite Hermitian matrices. -/
def cone : ConvexCone ℝ (Herm Q) where
  carrier := {A | (A : Matrix Q Q ℂ).PosSemidef}
  smul_mem' := by intro r hr A hA; exact hA.smul hr.le
  add_mem' := by intro A hA B hB; exact hA.add hB

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem mem_cone (A : Herm Q) : A ∈ cone ↔ (A : Matrix Q Q ℂ).PosSemidef := Iff.rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem zero_mem_cone : (0 : Herm Q) ∈ cone := Matrix.PosSemidef.zero

/-- Every Hermitian matrix lies between the scalar bounds of its spectral norm. -/
theorem norm_order_bounds (A : Herm Q) :
    -‖A‖ • (1 : Matrix Q Q ℂ) ≤ (A : Matrix Q Q ℂ) ∧
      (A : Matrix Q Q ℂ) ≤ ‖A‖ • (1 : Matrix Q Q ℂ) := by
  cases isEmpty_or_nonempty Q with
  | inl h => exact ⟨le_of_eq (Subsingleton.elim _ _), le_of_eq (Subsingleton.elim _ _)⟩
  | inr h =>
    have hA := (hermitian A).isSelfAdjoint
    constructor
    · rw [← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum hA]
      intro x hx
      have hn := spectrum.norm_le_norm_of_mem hx
      exact (neg_le_of_abs_le hn).trans_eq rfl
    · rw [← Algebra.algebraMap_eq_smul_one, le_algebraMap_iff_spectrum_le hA]
      intro x hx
      exact (le_abs_self x).trans (spectrum.norm_le_norm_of_mem hx)

omit [Fintype Q] in
/-- A positive scalar margin is a genuine open-neighborhood certificate for the PSD cone. -/
theorem mem_interior_of_margin [Finite Q] (A : Herm Q) (ε : ℝ) (hε : 0 < ε)
    (hA : ε • (1 : Matrix Q Q ℂ) ≤ (A : Matrix Q Q ℂ)) :
    A ∈ interior (cone (Q := Q) : Set (Herm Q)) := by
  let _ := Fintype.ofFinite Q
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Metric.ball_mem_nhds A hε)
  intro B hB
  have hn : ‖B - A‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hB
  have hlo := (norm_order_bounds (B - A)).1
  have hs : -ε • (1 : Matrix Q Q ℂ) ≤ -‖B - A‖ • (1 : Matrix Q Q ℂ) := by
    exact smul_le_smul_of_nonneg_right (by linarith) (Matrix.PosSemidef.one.nonneg)
  have he : -(A : Matrix Q Q ℂ) ≤ -ε • (1 : Matrix Q Q ℂ) := by
    simpa only [neg_smul] using neg_le_neg hA
  have hh : -(A : Matrix Q Q ℂ) ≤ (B : Matrix Q Q ℂ) - (A : Matrix Q Q ℂ) :=
    he.trans (hs.trans hlo)
  have hb : (0 : Matrix Q Q ℂ) ≤ (B : Matrix Q Q ℂ) := by
    simpa only [neg_add_cancel] using (le_sub_iff_add_le).mp hh
  exact Matrix.nonneg_iff_posSemidef.mp hb

/-- Products of these cones use actual coordinate positivity. -/
def productCone (ι : Type*) : ConvexCone ℝ (ι → Herm Q) where
  carrier := {W | ∀ i, W i ∈ cone}
  smul_mem' := by intro r hr W hW i; exact cone.smul_mem hr (hW i)
  add_mem' := by intro W hW V hV i; exact cone.add_mem (hW i) (hV i)

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem mem_productCone {ι : Type*} (W : ι → Herm Q) :
    W ∈ productCone ι ↔ ∀ i, (W i : Matrix Q Q ℂ).PosSemidef := Iff.rfl

omit [Fintype Q] in
/-- Finite coordinate margins give a true Slater point in the product cone. -/
theorem product_mem_interior [Finite Q] {ι : Type*} [Finite ι] (W : ι → Herm Q)
    (ε : ℝ) (hε : 0 < ε)
    (hW : ∀ i, ε • (1 : Matrix Q Q ℂ) ≤ (W i : Matrix Q Q ℂ)) :
    W ∈ interior (productCone (Q := Q) ι : Set (ι → Herm Q)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have hm : ∀ i, ∀ᶠ A in 𝓝 (W i), A ∈ cone (Q := Q) :=
    fun i => mem_interior_iff_mem_nhds.mp (mem_interior_of_margin (W i) ε hε (hW i))
  have he : ∀ i, ∀ᶠ V in 𝓝 W, V i ∈ cone (Q := Q) :=
    fun i => (continuous_apply i).continuousAt.eventually (hm i)
  exact Filter.eventually_all.mpr he

end

end WignerDilation.OperatorProofs.Support.HermitianPositiveCone
