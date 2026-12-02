import AdiabaticPositivity.Coordinates
import AdiabaticPositivity.CoefficientQE
import AdiabaticPositivity.SemigroupSufficiency

/-! # Choi and trace constraints expressed on literal linear-map coordinates -/

namespace AdiabaticPositivity.QE

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open LeanEval.ProgramVerification.RealClosedFieldQE
open RealAlgebraicEffective
open CompiledSyntax AlgebraicCodeSyntax

abbrev Shape (b : ℕ) := Fin b → ℕ

abbrev MatrixShape {b : ℕ} (s : Shape b) := fun i : Fin b => Fin (s i)

def size {b : ℕ} (s : Shape b) : ℕ := ∑ i, s i * s i

def slot {b : ℕ} (s : Shape b) : BlockEntry (MatrixShape s) ≃ Fin (size s) :=
  (Equiv.sigmaCongrRight fun i : Fin b => finProdFinEquiv (m := s i) (n := s i)).trans
    finSigmaFinEquiv

noncomputable def coordinates {a b : ℕ} (s : Shape a) (t : Shape b) :
    (BlockAlg (MatrixShape s) →ₗ[ℂ] BlockAlg (MatrixShape t)) ≃ₗ[ℂ]
      Matrix (Fin (size t)) (Fin (size s)) ℂ :=
  blockCoordinates.trans (Matrix.reindexLinearEquiv ℂ ℂ (slot t) (slot s))

theorem coordinates_apply {a b : ℕ} (s : Shape a) (t : Shape b)
    (U : BlockAlg (MatrixShape s) →ₗ[ℂ] BlockAlg (MatrixShape t))
    (i : Fin (size t)) (j : Fin (size s)) :
    coordinates s t U i j = blockCoordinates U ((slot t).symm i) ((slot s).symm j) := rfl

theorem coordinates_id {a : ℕ} (s : Shape a) :
    coordinates s s (LinearMap.id : BlockAlg (MatrixShape s) →ₗ[ℂ] BlockAlg (MatrixShape s)) =
      1 := by
  change (blockCoordinates LinearMap.id).submatrix (slot s).symm (slot s).symm = _
  rw [blockCoordinates_id, Matrix.submatrix_one_equiv]

theorem coordinates_comp {a b c : ℕ} (s : Shape a) (t : Shape b) (u : Shape c)
    (U : BlockAlg (MatrixShape t) →ₗ[ℂ] BlockAlg (MatrixShape u))
    (V : BlockAlg (MatrixShape s) →ₗ[ℂ] BlockAlg (MatrixShape t)) :
    coordinates s u (U.comp V) = coordinates t u U * coordinates s t V := by
  change (blockCoordinates (U.comp V)).submatrix (slot u).symm (slot s).symm =
    (blockCoordinates U).submatrix (slot u).symm (slot t).symm *
      (blockCoordinates V).submatrix (slot t).symm (slot s).symm
  rw [blockCoordinates_comp, Matrix.submatrix_mul_equiv]

theorem coordinates_convolution {a b c : ℕ} (s : Shape a) (t : Shape b) (u : Shape c)
    (U : ℕ → (BlockAlg (MatrixShape t) →ₗ[ℂ] BlockAlg (MatrixShape u)))
    (V : ℕ → (BlockAlg (MatrixShape s) →ₗ[ℂ] BlockAlg (MatrixShape t))) (k : ℕ) :
    coordinates s u (convolution LinearMap.comp U V k) =
      convolution (· * ·) (coordinates t u ∘ U) (coordinates s t ∘ V) k := by
  simp only [convolution, map_sum, coordinates_comp, Function.comp_apply]

def traceBit {a : ℕ} (s : Shape a) (i : Fin (size s)) : ℤ :=
  let k := (slot s).symm i
  if k.2.1 = k.2.2 then 1 else 0

theorem traceBit_eval {a : ℕ} (s : Shape a) (i : Fin (size s)) :
    (traceBit s i : ℂ) = traceCoordinate ((slot s).symm i) := by
  unfold traceBit traceCoordinate
  split <;> simp_all

theorem trace_finCoordinates {a b : ℕ} (s : Shape a) (t : Shape b)
    (U : BlockAlg (MatrixShape s) →ₗ[ℂ] BlockAlg (MatrixShape t)) (scale : ℂ) :
    (∀ X, totalTrace (U X) = scale * totalTrace X) ↔
      ∀ k, (∑ l : Fin (size t), (traceBit t l : ℂ) * coordinates s t U l k) =
        scale * (traceBit s k : ℂ) := by
  rw [trace_map_iff_coordinates]
  have hsum (k : Fin (size s)) :
      (∑ l : Fin (size t), (traceBit t l : ℂ) * coordinates s t U l k) =
      ∑ b : BlockEntry (MatrixShape t),
        traceCoordinate b * blockCoordinates U b ((slot s).symm k) := by
    simp only [coordinates_apply, traceBit_eval]
    exact Equiv.sum_comp (slot t).symm (fun b : BlockEntry (MatrixShape t) =>
      traceCoordinate b * blockCoordinates U b ((slot s).symm k))
  simp_rw [hsum, traceBit_eval]
  constructor
  · intro h k
    exact h _
  · intro h k
    simpa only [Equiv.symm_apply_apply] using h (slot s k)

def traceFormula {a b : ℕ} (s : Shape a) (t : Shape b) (M : Rect (size t) (size s))
    (scale : ℤ) : FormulaData :=
  allFinite (size s) fun k =>
    ComplexTerm.eqFormula (ComplexTerm.sum (size t) fun l =>
      (ComplexTerm.constant (traceBit t l)).mul (M l k))
      (ComplexTerm.constant (scale * traceBit s k))

theorem traceFormula_holds {a b : ℕ} (s : Shape a) (t : Shape b)
    (M : Rect (size t) (size s)) (scale : ℤ) (env : ℕ → ℝ)
    (U : BlockAlg (MatrixShape s) →ₗ[ℂ] BlockAlg (MatrixShape t))
    (hU : coordinates s t U = evalRect M env) :
    (traceFormula s t M scale).raw.Holds env ↔
      ∀ X, totalTrace (U X) = (scale : ℂ) * totalTrace X := by
  rw [traceFormula, allFinite_holds, trace_finCoordinates s t U, hU]
  simp only [ComplexTerm.eqFormula_holds, ComplexTerm.eval_sum, ComplexTerm.eval_mul,
    ComplexTerm.eval_constant, Int.cast_mul, evalRect_apply]

def channelChoi {a b : ℕ} (s : Shape a) (t : Shape b) (M : Rect (size t) (size s))
    (i : Fin a) (j : Fin b) : Rect (s i * t j) (s i * t j) :=
  fun k l =>
    let u := (finProdFinEquiv (m := s i) (n := t j)).symm k
    let v := (finProdFinEquiv (m := s i) (n := t j)).symm l
    M (slot t ⟨j,u.2,v.2⟩) (slot s ⟨i,u.1,v.1⟩)

theorem choiFormula_coordinates {a b : ℕ} (s : Shape a) (t : Shape b)
    (M : Rect (size t) (size s)) (env : ℕ → ℝ)
    (U : BlockAlg (MatrixShape s) →ₗ[ℂ] BlockAlg (MatrixShape t))
    (hU : coordinates s t U = evalRect M env) (i : Fin a) (j : Fin b) :
    evalRect (channelChoi s t M i j) env =
      (choi (component U i j)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext k l
  simp only [evalRect_apply, channelChoi]
  rw [← evalRect_apply M, ← hU, coordinates_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact (choi_component_coordinate U i j _ _ _ _).symm

def channelFormula {a b : ℕ} (s : Shape a) (t : Shape b) (M : Rect (size t) (size s)) :
    FormulaData :=
  conjunctionData (traceFormula s t M 1) (allFinite a fun i => allFinite b fun j =>
    psdFormula (s i * t j) (channelChoi s t M i j))

theorem channelFormula_holds {a b : ℕ} (s : Shape a) (t : Shape b)
    (M : Rect (size t) (size s)) (env : ℕ → ℝ)
    (U : BlockAlg (MatrixShape s) →ₗ[ℂ] BlockAlg (MatrixShape t))
    (hU : coordinates s t U = evalRect M env) :
    (channelFormula s t M).raw.Holds env ↔
      BlockCP U ∧ ∀ X, totalTrace (U X) = totalTrace X := by
  rw [channelFormula, AlgebraicCode.conjunction_holds, traceFormula_holds s t M 1 env U hU,
    allFinite_holds, blockCP_iff_choi]
  simp only [Int.cast_one, one_mul, allFinite_holds, psdFormula_holds]
  change _ ∧ (∀ i j, (evalRect (channelChoi s t M i j) env).PosSemidef) ↔ _
  simp only [choiFormula_coordinates s t M env U hU, Matrix.posSemidef_submatrix_equiv]
  exact and_comm

private def diagonalVectorBit {n : ℕ} (k : Fin (n * n)) : ℤ :=
  let a := (finProdFinEquiv (m := n) (n := n)).symm k
  if a.1 = a.2 then 1 else 0

/-- Integer coefficients for n times the projection perpendicular to vectorized identity. -/
def compressionNumerator (n : ℕ) : Rect (n * n) (n * n) :=
  fun i j => ComplexTerm.constant ((if i = j then n else 0 : ℤ) -
    diagonalVectorBit i * diagonalVectorBit j)

theorem compressionNumerator_eval (n : ℕ) (env : ℕ → ℝ) :
    evalRect (compressionNumerator n) env =
      ((n : ℝ) • (identityComplement (n := Fin n))).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  let eqv := finProdFinEquiv (m := n) (n := n)
  have he : (n : ℝ) • identityComplement (n := Fin n) =
      (n : ℝ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
        choi (LinearMap.id : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) := by
    have hP : (n : ℝ) • identityProjection (n := Fin n) =
        choi (LinearMap.id : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) := by
      simpa only [Fintype.card_fin] using card_smul_identityProjection (n := Fin n)
    rw [identityComplement, smul_sub, hP]
  rw [he, choi_id]
  ext i j
  simp only [evalRect_apply, compressionNumerator, ComplexTerm.eval_constant, Int.cast_sub,
    Int.cast_mul, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply]
  have hbit (k : Fin (n * n)) : (diagonalVectorBit k : ℂ) = omega (eqv.symm k) := by
    simp only [diagonalVectorBit, omega, Matrix.one_apply]
    split <;> norm_num
  rw [hbit i, hbit j]
  congr 1
  by_cases hij : i = j
  · subst j
    simp
  · have hne : eqv.symm i ≠ eqv.symm j := fun h => hij (eqv.symm.injective h)
    change ((if i = j then n else 0 : ℤ) : ℂ) =
      (n : ℝ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (eqv.symm i) (eqv.symm j)
    rw [Matrix.one_apply_ne hne]
    simp [hij]

theorem compressed_psd_scaled_iff (n : ℕ)
    (H : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    (((n : ℝ) * (n : ℝ)) • H).PosSemidef ↔ H.PosSemidef := by
  by_cases h : n = 0
  · subst n
    rw [show H = 0 from Subsingleton.elim _ _, smul_zero]
  constructor
  · intro hp
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    have hnn := mul_pos hn hn
    have ha := hp.smul (inv_nonneg.mpr hnn.le)
    rwa [smul_smul, inv_mul_cancel₀ hnn.ne', one_smul] at ha
  · intro hp
    exact hp.smul (by positivity)

theorem compressedFormula_coordinates {a : ℕ} (s : Shape a) (M : Rect (size s) (size s))
    (env : ℕ → ℝ) (G : BlockEnd (MatrixShape s))
    (hG : coordinates s s G.toLinearMap = evalRect M env) (i : Fin a) :
    (psdFormula (s i * s i) (rectMul (rectMul (compressionNumerator (s i))
      (channelChoi s s M i i)) (compressionNumerator (s i)))).raw.Holds env ↔
      (compressedComponent i G).PosSemidef := by
  rw [psdFormula_holds]
  change (evalRect _ env).PosSemidef ↔ _
  rw [evalRect_mul, evalRect_mul, compressionNumerator_eval,
    choiFormula_coordinates s s M env G.toLinearMap hG i i, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.posSemidef_submatrix_equiv, compressedComponent_eq,
    choiComponent_eq]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  exact compressed_psd_scaled_iff (s i) _

private theorem isHermitian_submatrix_equiv {m n : Type*} (e : m ≃ n) (A : Matrix n n ℂ) :
    (A.submatrix e e).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h
    simpa using h.submatrix e.symm
  · intro h
    exact h.submatrix e

def generatorFormula {a : ℕ} (s : Shape a) (M : Rect (size s) (size s)) : FormulaData :=
  conjunctionData (traceFormula s s M 0) (conjunctionData
    (allFinite a fun i => allFinite a fun j =>
      hermitianFormula (s i * s j) (channelChoi s s M i j))
    (conjunctionData
      (allFinite a fun i => allFinite a fun j => if j = i then .imp .fals .fals else
        psdFormula (s i * s j) (channelChoi s s M i j))
      (allFinite a fun i => psdFormula (s i * s i)
        (rectMul (rectMul (compressionNumerator (s i)) (channelChoi s s M i i))
          (compressionNumerator (s i))))))

theorem generatorFormula_holds {a : ℕ} (s : Shape a) (M : Rect (size s) (size s))
    (env : ℕ → ℝ) (G : BlockEnd (MatrixShape s))
    (hG : coordinates s s G.toLinearMap = evalRect M env) :
    (generatorFormula s M).raw.Holds env ↔ IsCPTPSemigroupGenerator G := by
  rw [← generatorTests_iff_cptpSemigroup, generatorFormula]
  simp only [AlgebraicCode.conjunction_holds, traceFormula_holds s s M 0 env G.toLinearMap hG,
    Int.cast_zero, zero_mul, allFinite_holds,
    compressedFormula_coordinates s M env G hG, hermitianFormula_holds]
  have hHerm (i j : Fin a) :
      (evalMatrix (channelChoi s s M i j) env).IsHermitian ↔
        (choiComponent i j G).IsHermitian := by
    change (evalRect _ env).IsHermitian ↔ _
    rw [choiFormula_coordinates s s M env G.toLinearMap hG i j,
      isHermitian_submatrix_equiv, choiComponent_eq]
  have hp (i j : Fin a) :
      ((if j = i then .imp .fals .fals else
        psdFormula (s i * s j) (channelChoi s s M i j)) : FormulaData).raw.Holds env ↔
      (j ≠ i → (choiComponent i j G).PosSemidef) := by
    by_cases h : j = i
    · rw [if_pos h]
      change (False → False) ↔ _
      simp [h]
    · rw [if_neg h, psdFormula_holds]
      change (evalRect (channelChoi s s M i j) env).PosSemidef ↔ _
      rw [choiFormula_coordinates s s M env G.toLinearMap hG i j,
        Matrix.posSemidef_submatrix_equiv, choiComponent_eq]
      simp [h]
  simp only [hHerm, hp]
  rfl

end AdiabaticPositivity.QE
