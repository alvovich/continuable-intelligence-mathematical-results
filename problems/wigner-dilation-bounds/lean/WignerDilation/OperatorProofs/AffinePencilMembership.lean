import WignerDilation.OperatorProofs.PencilFunctionalExtension

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

/-! # Exact single-level matrix-range membership by affine positive pencils -/

namespace WignerDilation.OperatorProofs

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A ι Q : Type*} [CStarAlgebra A] [Fintype ι] [DecidableEq Q]

local notation "Coefficient" => Option ι → Matrix Q Q ℂ

private noncomputable def coefficientSlot (o : Option ι) (i j : Q) : Coefficient := by
  classical
  exact fun u => if u = o then Matrix.single i j 1 else 0

private theorem pencil_constant_slot (Y : ι → A) (i j : Q) :
    affineMatrixPencil Y (coefficientSlot none i j) = matrixEntryTensor i j (1 : A) := by
  classical
  apply CStarMatrix.ext
  intro u v
  change affineMatrixPencil Y (coefficientSlot none i j) u v = Matrix.single i j 1 u v
  rw [affineMatrixPencil_apply]
  by_cases h : i = u ∧ j = v
  · obtain ⟨rfl, rfl⟩ := h
    simp [coefficientSlot]
  · simp [coefficientSlot, h]

private theorem pencil_coordinate_slot (Y : ι → A) (k : ι) (i j : Q) :
    affineMatrixPencil Y (coefficientSlot (some k) i j) = matrixEntryTensor i j (Y k) := by
  classical
  apply CStarMatrix.ext
  intro u v
  change affineMatrixPencil Y (coefficientSlot (some k) i j) u v =
    Matrix.single i j (Y k) u v
  rw [affineMatrixPencil_apply, Finset.sum_eq_single k]
  · by_cases h : i = u ∧ j = v
    · obtain ⟨rfl, rfl⟩ := h
      simp [coefficientSlot]
    · simp [coefficientSlot, h]
  · intro l _ h
    simp [coefficientSlot, h]
  · simp

private theorem diagonalPairing_matrixEntryTensor [Fintype Q]
    (i j : Q) (a : Matrix Q Q ℂ) :
    diagonalPairing (matrixEntryTensor i j a) = a i j := by
  classical
  rw [diagonalPairing_apply]
  change (∑ u, ∑ v, (Matrix.single i j a u v) u v) = a i j
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

variable [PartialOrder A] [StarOrderedRing A]

/-- At a positive level, testing every Hermitian affine pencil against the diagonal vector
is equivalent to belonging to the matrix range of the actual generated C-star algebra. -/
theorem generatedMatrixRange_iff_pencilTest
    (Y : ι → A) (hY : ∀ i, IsSelfAdjoint (Y i)) (n : ℕ) (hn : 0 < n)
    (X : ι → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ i, IsSelfAdjoint (X i)) :
    X ∈ generatedMatrixRange Y n ↔
      ∀ C : ↥(selfAdjoint.submodule ℝ (Option ι → Matrix (Fin n) (Fin n) ℂ)),
        0 ≤ affineMatrixPencil Y C.val →
        0 ≤ (diagonalPairing (affineMatrixPencil X C.val)).re := by
  constructor
  · rintro ⟨φ, hφ⟩ C hpos
    let P : CStarMatrix (Fin n) (Fin n) (generatedCStar Y) :=
      CStarMatrix.ofMatrix fun i j => C.val none i j • 1 +
        ∑ k, C.val (some k) i j • generatedCoordinate Y k
    have hP : P.map (fun z => (z : A)) = affineMatrixPencil Y C.val := by
      apply CStarMatrix.ext
      intro i j
      let α := (generatedCStar Y).subtype.toAlgHom.toLinearMap
      change α (C.val none i j • 1 + ∑ k, C.val (some k) i j • generatedCoordinate Y k) =
        C.val none i j • (1 : A) + ∑ k, C.val (some k) i j • Y k
      simp [α, generatedCoordinate]
    have heval : P.map φ.toLinearMap = affineMatrixPencil X C.val := by
      apply CStarMatrix.ext
      intro i j
      change φ.toLinearMap (C.val none i j • 1 +
          ∑ k, C.val (some k) i j • generatedCoordinate Y k) =
        C.val none i j • (1 : Matrix (Fin n) (Fin n) ℂ) + ∑ k, C.val (some k) i j • X k
      simp [φ.unital, hφ]
    have h := φ.map_matrix_nonneg n P (hP.symm ▸ hpos)
    rw [heval] at h
    exact (Complex.nonneg_iff.mp (diagonalPairing_nonneg _ h)).1
  · intro test
    obtain ⟨f, hs, hp, hall⟩ := exists_pencil_functional Y hY X hX test
    have hu : matrixFromFunctional f 1 = 1 := by
      ext i j
      have h := hall (coefficientSlot none i j)
      rw [pencil_constant_slot Y, pencil_constant_slot X, diagonalPairing_matrixEntryTensor] at h
      exact h
    refine ⟨generatedUCPOfFunctional Y n hn f hs hp hu, fun k => ?_⟩
    rw [generatedUCPOfFunctional_coordinate]
    ext i j
    have h := hall (coefficientSlot (some k) i j)
    rw [pencil_coordinate_slot Y, pencil_coordinate_slot X, diagonalPairing_matrixEntryTensor] at h
    exact h

end WignerDilation.OperatorProofs
