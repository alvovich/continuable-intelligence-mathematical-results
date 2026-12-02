import MetzlerReachableReduction.Example
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Matrix

namespace MetzlerReachableReduction

/-- A nonnegative left inverse exhibits a pure positive row for each input coordinate. -/
theorem positive_diagonal_rows_of_retraction {n q : Type*}
    [Fintype n] [DecidableEq q] (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hE : Nonnegative E) (hJ : Nonnegative J) (hEJ : E * J = 1) :
    ∃ s : q → n, Function.Injective s ∧ (∀ i, 0 < J (s i) i) ∧
      J.submatrix s id = diagonal (fun i => J (s i) i) := by
  classical
  have hpick (i : q) : ∃ k : n, 0 < E i k * J k i := by
    by_contra! h
    have hz : (E * J) i i = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      exact le_antisymm (h k) (mul_nonneg (hE i k) (hJ k i))
    simp [hEJ] at hz
  choose s hs using hpick
  have hEpos (i : q) : 0 < E i (s i) :=
    lt_of_le_of_ne (hE i (s i)) (fun hz => (hs i).ne' (by simp [← hz]))
  have hJpos (i : q) : 0 < J (s i) i :=
    lt_of_le_of_ne (hJ (s i) i) (fun hz => (hs i).ne' (by simp [← hz]))
  have ho (i j : q) (hij : i ≠ j) : J (s i) j = 0 := by
    have hsij : ∑ k : n, E i k * J k j = 0 := by
      change (E * J) i j = 0
      rw [hEJ, Matrix.one_apply_ne hij]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hE i k) (hJ k j))).mp hsij (s i) (Finset.mem_univ _)
    exact (mul_eq_zero.mp hterm).resolve_left (hEpos i).ne'
  refine ⟨s, fun i j h => ?_, hJpos, ?_⟩
  · by_contra hij
    exact (hJpos j).ne' (h ▸ ho i j hij)
  · ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simpa only [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply_ne _ hij] using ho i j hij

/-- The nonnegative range retraction forces the row test for every basis of that range. -/
theorem rows_of_retraction {n q : Type*} [Fintype n] [Fintype q] [DecidableEq q]
    (V : Matrix n q ℝ) (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hE : Nonnegative E) (hJ : Nonnegative J) (hEJ : E * J = 1)
    (hVJ : LinearMap.range J.mulVecLin ≤ LinearMap.range V.mulVecLin) :
    ∃ s : q → n, Function.Injective s ∧ IsUnit (V.submatrix s id).det ∧
      Nonnegative (V * (V.submatrix s id)⁻¹) := by
  classical
  obtain ⟨s, hs, hdpos, hd⟩ := positive_diagonal_rows_of_retraction E J hE hJ hEJ
  have hcol (j : q) : ∃ v : q → ℝ, V *ᵥ v = J.col j := by
    apply hVJ
    exact ⟨Pi.single j 1, Matrix.mulVec_single_one J j⟩
  choose v hv using hcol
  let T : Matrix q q ℝ := Matrix.of fun i j => v j i
  have hVT : V * T = J := by
    ext i j
    exact congrFun (hv j) i
  let W := V.submatrix s id
  let Di := diagonal (fun i => (J (s i) i)⁻¹)
  have hWT : W * T = diagonal (fun i => J (s i) i) := by
    rw [← hd, ← hVT]
    rfl
  have hWD : W * (T * Di) = 1 := by
    rw [← Matrix.mul_assoc, hWT, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [(hdpos i).ne']
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hunit := Matrix.isUnit_det_of_right_inverse hWD
  have hi : W⁻¹ = T * Di := by
    calc
      W⁻¹ = W⁻¹ * (W * (T * Di)) := by rw [hWD, Matrix.mul_one]
      _ = T * Di := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hDi : Nonnegative Di := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa [Di] using (inv_nonneg.mpr (hdpos i).le)
    · simp [Di, Matrix.diagonal_apply_ne _ hij]
  refine ⟨s, hs, hunit, ?_⟩
  change Nonnegative (V * W⁻¹)
  rw [hi, ← Matrix.mul_assoc, hVT]
  exact nonnegative_mul hJ hDi

/-- The selected-row criterion is exactly nonnegative retractability of the prescribed range. -/
theorem row_test_iff_nonnegative_retraction {n q : Type*}
    [Fintype n] [Fintype q] [DecidableEq q] (V : Matrix n q ℝ) :
    (∃ s : q → n, Function.Injective s ∧ IsUnit (V.submatrix s id).det ∧
      Nonnegative (V * (V.submatrix s id)⁻¹)) ↔
    ∃ (E : Matrix q n ℝ) (J : Matrix n q ℝ),
      Nonnegative E ∧ Nonnegative J ∧ E * J = 1 ∧
        LinearMap.range J.mulVecLin = LinearMap.range V.mulVecLin := by
  constructor
  · rintro ⟨s, _, hs, hJ⟩
    exact retraction_of_rows V s hs hJ
  · rintro ⟨E, J, hE, hJ, hEJ, hVJ⟩
    exact rows_of_retraction V E J hE hJ hEJ hVJ.le

/-- Replacing the basis by any matrix with the same range preserves the row test. -/
theorem row_test_basis_independent {n q : Type*}
    [Finite n] [Fintype q] [DecidableEq q] (V W : Matrix n q ℝ)
    (hVW : LinearMap.range V.mulVecLin = LinearMap.range W.mulVecLin) :
    (∃ s : q → n, Function.Injective s ∧ IsUnit (V.submatrix s id).det ∧
      Nonnegative (V * (V.submatrix s id)⁻¹)) ↔
    (∃ s : q → n, Function.Injective s ∧ IsUnit (W.submatrix s id).det ∧
      Nonnegative (W * (W.submatrix s id)⁻¹)) := by
  let _ := Fintype.ofFinite n
  rw [row_test_iff_nonnegative_retraction, row_test_iff_nonnegative_retraction, hVW]

/-- The reachable row criterion, exact state and output transfer, and robust sign preservation. -/
theorem positive_reachable_reduction_criterion {n m p q : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype q] [DecidableEq q]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (V : Matrix n q ℝ)
    (hA : Metzler A) (hB : Nonnegative B) (hC : Nonnegative C)
    (hV : LinearMap.range V.mulVecLin = reachable A B) :
    ((∃ s : q → n, Function.Injective s ∧ IsUnit (V.submatrix s id).det ∧
      Nonnegative (V * (V.submatrix s id)⁻¹)) ↔
      ∃ (E : Matrix q n ℝ) (J : Matrix n q ℝ),
        Nonnegative E ∧ Nonnegative J ∧ E * J = 1 ∧
          LinearMap.range J.mulVecLin = reachable A B) ∧
    ∀ (E : Matrix q n ℝ) (J : Matrix n q ℝ), Nonnegative E → Nonnegative J → E * J = 1 →
      LinearMap.range J.mulVecLin = reachable A B →
      Metzler (E * A * J) ∧ Nonnegative (E * B) ∧ Nonnegative (C * J) ∧
      (∀ t : ℝ,
        NormedSpace.exp (t • A) * J = J * NormedSpace.exp (t • (E * A * J)) ∧
        NormedSpace.exp (t • A) * B = J * NormedSpace.exp (t • (E * A * J)) * (E * B) ∧
        C * NormedSpace.exp (t • A) * B =
          (C * J) * NormedSpace.exp (t • (E * A * J)) * (E * B)) ∧
      ∀ (A' : Matrix n n ℝ) (B' : Matrix n m ℝ) (C' : Matrix p n ℝ),
        Metzler A' → Nonnegative B' → Nonnegative C' →
          Metzler (E * A' * J) ∧ Nonnegative (E * B') ∧ Nonnegative (C' * J) := by
  refine ⟨hV ▸ row_test_iff_nonnegative_retraction V, ?_⟩
  intro E J hE hJ hEJ hR
  obtain ⟨hD, hF, hG⟩ := perturbed_signs A B C E J hA hB hC hE hJ hEJ
  obtain ⟨hAJ, hBE⟩ := state_restriction A B E J hEJ
    (by rintro _ ⟨u, rfl⟩; rw [hR]; exact reachSpan_input _ _ _)
    (by rw [hR]; exact fun _ hx => reachSpan_invariant _ _ hx)
  exact ⟨hD, hF, hG, exact_state_and_output A B C E J hAJ hBE,
    fun A' B' C' hA' hB' hC' => perturbed_signs A' B' C' E J hA' hB' hC' hE hJ hEJ⟩

open scoped Matrix.Norms.Operator in
/-- Every nonnegative-time exponential of a Metzler matrix is entrywise nonnegative. -/
theorem exp_nonnegative_of_metzler {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : Metzler A) {t : ℝ} (ht : 0 ≤ t) :
    Nonnegative (NormedSpace.exp (t • A)) := by
  obtain ⟨c, _, hc⟩ := exists_nonnegative_shift A hA
  let M := t • (A + c • (1 : Matrix n n ℝ))
  have hM : Nonnegative M := fun i j => mul_nonneg ht (hc i j)
  have hp (k : ℕ) : Nonnegative (M ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero]
      intro i j
      rw [Matrix.one_apply]
      split <;> positivity
    | succ k hk =>
      rw [pow_succ]
      exact nonnegative_mul hk hM
  have hexp : Nonnegative (NormedSpace.exp M) := by
    intro i j
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).summable
    have hi := (Pi.summable.mp hs) i
    rw [NormedSpace.exp_eq_tsum ℝ]
    have hsum :
        ((∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • M ^ k) : Matrix n n ℝ) i j =
          ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * (M ^ k) i j :=
      (congrArg (fun row : n → ℝ => row j) (tsum_apply (x := i) hs)).trans (tsum_apply hi)
    change 0 ≤ ((∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • M ^ k) : Matrix n n ℝ) i j
    rw [hsum]
    exact tsum_nonneg (fun k => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hp k i j))
  let c' := -(t * c)
  have hsum : t • A = c' • (1 : Matrix n n ℝ) + M := by
    simp [M, c', smul_add, smul_smul]
  have hsc : NormedSpace.exp (c' • (1 : Matrix n n ℝ)) =
      Real.exp c' • (1 : Matrix n n ℝ) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  rw [hsum, Matrix.exp_add_of_commute _ _ ((Commute.one_left M).smul_left c'), hsc,
    Matrix.smul_mul, Matrix.one_mul]
  exact fun i j => mul_nonneg (Real.exp_pos c').le (hexp i j)

/-- The exact reachable restriction occupies every reduced coordinate. -/
theorem compressed_reachable_eq_top {n m q : Type*}
    [Fintype n] [Fintype m] [Fintype q] [DecidableEq q]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hEJ : E * J = 1) (hR : LinearMap.range J.mulVecLin = reachable A B) :
    reachable (E * A * J) (E * B) = ⊤ := by
  let U := reachable (E * A * J) (E * B)
  obtain ⟨hi, hb⟩ := state_restriction A B E J hEJ
    (by rintro _ ⟨u, rfl⟩; rw [hR]; exact reachSpan_input _ _ _)
    (by rw [hR]; exact fun _ hx => reachSpan_invariant _ _ hx)
  have hLU : reachable A B ≤ U.map J.mulVecLin := by
    refine reachSpan_le_of_invariant _ _ _ ?_ ?_
    · intro x
      exact Submodule.mem_map.mpr ⟨(E * B) *ᵥ x, reachSpan_input _ _ _, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hb, Matrix.mulVecLin_apply]⟩
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr
        ⟨(E * A * J) *ᵥ z, reachSpan_invariant _ _ hz, by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hi]⟩
  apply top_unique
  intro x _
  have hx : J.mulVecLin x ∈ reachable A B := hR ▸ LinearMap.mem_range_self J.mulVecLin x
  obtain ⟨z, hz, heq⟩ := Submodule.mem_map.mp (hLU hx)
  have hg (y : q → ℝ) : E *ᵥ J.mulVecLin y = y := by
    simp [Matrix.mulVec_mulVec, hEJ]
  have hxz : z = x :=
    (hg z).symm.trans ((congrArg (fun y => E *ᵥ y) heq).trans (hg x))
  exact hxz ▸ hz

/-- Invariant restriction transfers each complex spectral value to the original generator. -/
theorem compressed_spectrum_subset {n q : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    (A : Matrix n n ℝ) (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hEJ : E * J = 1) (hAJ : A * J = J * (E * A * J)) :
    spectrum ℂ ((E * A * J).map Complex.ofRealHom) ⊆ spectrum ℂ (A.map Complex.ofRealHom) := by
  let D := (E * A * J).map Complex.ofRealHom
  let A' := A.map Complex.ofRealHom
  let J' := J.map Complex.ofRealHom
  let E' := E.map Complex.ofRealHom
  have heq : E' * J' = 1 := by
    simpa [E', J', Matrix.map_one] using
      congrArg (fun M : Matrix q q ℝ => M.map Complex.ofRealHom) hEJ
  have hinv : A' * J' = J' * D := by
    simpa [A', J', D] using
      congrArg (fun M : Matrix n q ℝ => M.map Complex.ofRealHom) hAJ
  intro z hz
  have hDz : Module.End.HasEigenvalue D.toLin' z :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr (by rw [Matrix.spectrum_toLin']; exact hz)
  obtain ⟨v, hv⟩ := hDz.exists_hasEigenvector
  have hdv : D *ᵥ v = z • v := hv.apply_eq_smul
  have hv0 := (Module.End.hasEigenvector_iff.mp hv).2
  have hjv0 : J' *ᵥ v ≠ 0 := by
    intro hzero
    have heact := congrArg (fun y => E' *ᵥ y) hzero
    exact hv0 (by simpa [Matrix.mulVec_mulVec, heq] using heact)
  have hAv : A'.toLin' (J' *ᵥ v) = z • (J' *ᵥ v) := by
    change A' *ᵥ (J' *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, hinv, ← Matrix.mulVec_mulVec, hdv, Matrix.mulVec_smul]
  have hAz : Module.End.HasEigenvalue A'.toLin' z :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hAv, hjv0⟩)
  simpa [A'] using Module.End.hasEigenvalue_iff_mem_spectrum.mp hAz

/-- An initial state in the reachable range is propagated exactly by the compressed state. -/
theorem exact_initial_response {n m p q : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype q] [DecidableEq q]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hEJ : E * J = 1) (hR : LinearMap.range J.mulVecLin = reachable A B)
    (x : n → ℝ) (hx : x ∈ reachable A B) (t : ℝ) :
    (C * NormedSpace.exp (t • A)) *ᵥ x =
      (C * J * NormedSpace.exp (t • (E * A * J))) *ᵥ (E *ᵥ x) := by
  obtain ⟨hAJ, hBE⟩ := state_restriction A B E J hEJ
    (by rintro _ ⟨u, rfl⟩; rw [hR]; exact reachSpan_input _ _ _)
    (by rw [hR]; exact fun _ hx => reachSpan_invariant _ _ hx)
  obtain ⟨u, rfl⟩ := (hR ▸ hx : x ∈ LinearMap.range J.mulVecLin)
  have h := (exact_state_and_output A B C E J hAJ hBE t).1
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hEJ, Matrix.one_mulVec]
  rw [Matrix.mul_assoc C, h, ← Matrix.mul_assoc]

/-- Equality of the zero-state responses obtained by integrating the exact impulse identity. -/
theorem exact_forced_response {n m p q : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype q] [DecidableEq q]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hEJ : E * J = 1) (hR : LinearMap.range J.mulVecLin = reachable A B)
    (u : ℝ → m → ℝ) (t : ℝ) :
    (∫ r in 0..t, (C * NormedSpace.exp ((t - r) • A) * B) *ᵥ u r) =
      ∫ r in 0..t, ((C * J) * NormedSpace.exp ((t - r) • (E * A * J)) * (E * B)) *ᵥ u r := by
  apply intervalIntegral.integral_congr
  intro r _
  exact congrArg (fun M => M *ᵥ u r) (exact_reachable_reduction A B C E J hEJ hR (t - r))

/-- A zero-dimensional reachable space forces the input matrix to vanish. -/
theorem input_eq_zero_of_reachable_eq_bot {n m : Type*}
    [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hR : reachable A B = ⊥) :
    B = 0 := by
  apply Matrix.mulVec_injective
  funext u
  have h := reachSpan_input A.mulVecLin B.mulVecLin u
  rw [show B.mulVecLin u ∈ reachSpan A.mulVecLin B.mulVecLin ↔
    B.mulVecLin u ∈ reachable A B from Iff.rfl, hR, Submodule.mem_bot] at h
  simpa using h

/-- The invariance and input-containment conditions restore exact perturbed transfer. -/
theorem exact_perturbed_reduction {n m p q : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype q] [DecidableEq q]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (E : Matrix q n ℝ) (J : Matrix n q ℝ) (hEJ : E * J = 1)
    (hB : LinearMap.range B.mulVecLin ≤ LinearMap.range J.mulVecLin)
    (hA : ∀ x ∈ LinearMap.range J.mulVecLin, A.mulVecLin x ∈ LinearMap.range J.mulVecLin)
    (t : ℝ) :
    NormedSpace.exp (t • A) * J = J * NormedSpace.exp (t • (E * A * J)) ∧
      NormedSpace.exp (t • A) * B = J * NormedSpace.exp (t • (E * A * J)) * (E * B) ∧
      C * NormedSpace.exp (t • A) * B =
        (C * J) * NormedSpace.exp (t • (E * A * J)) * (E * B) := by
  obtain ⟨hAJ, hBE⟩ := state_restriction A B E J hEJ hB hA
  exact exact_state_and_output A B C E J hAJ hBE t

/-- The reachable restriction of a Hurwitz generator is Hurwitz. -/
theorem compressed_hurwitz {n m q : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype q] [DecidableEq q]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hEJ : E * J = 1) (hR : LinearMap.range J.mulVecLin = reachable A B)
    (h : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), z.re < 0) :
    ∀ z ∈ spectrum ℂ ((E * A * J).map Complex.ofRealHom), z.re < 0 := by
  obtain ⟨hAJ, _⟩ := state_restriction A B E J hEJ
    (by rintro _ ⟨u, rfl⟩; rw [hR]; exact reachSpan_input _ _ _)
    (by rw [hR]; exact fun _ hx => reachSpan_invariant _ _ hx)
  exact fun z hz => h z (compressed_spectrum_subset A E J hEJ hAJ hz)

/-- In equal dimensions a retraction is a change of coordinates. -/
theorem full_dimension_retraction {n q : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] (E : Matrix q n ℝ) (J : Matrix n q ℝ)
    (hcard : Fintype.card q = Fintype.card n) (hEJ : E * J = 1) :
    J * E = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hcard).some).mp hEJ

/-- The published proper one-dimensional reduction satisfies all inputs of the criterion. -/
theorem reachable_criterion_nonvacuity :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B V : Matrix (Fin 2) Unit ℝ)
      (C : Matrix Unit (Fin 2) ℝ),
      Metzler A ∧ Nonnegative B ∧ Nonnegative C ∧
        LinearMap.range V.mulVecLin = reachable A B ∧
        ∃ s : Unit → Fin 2, Function.Injective s ∧ IsUnit (V.submatrix s id).det ∧
          Nonnegative (V * (V.submatrix s id)⁻¹) := by
  obtain ⟨hB, hC, hE, hEJ, hV⟩ := nominal_retraction
  exact ⟨generator 0, nominalInput, nominalInput, nominalReadout, generator_metzler le_rfl,
    hB, hC, hV, rows_of_retraction nominalInput nominalProjection nominalInput hE hB hEJ le_rfl⟩

end MetzlerReachableReduction
