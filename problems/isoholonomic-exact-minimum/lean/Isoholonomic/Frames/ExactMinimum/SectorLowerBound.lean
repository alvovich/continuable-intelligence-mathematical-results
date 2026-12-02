import Isoholonomic.Frames.ExactMinimum.IsoholonomicInterlacing
import Isoholonomic.Frames.ExactMinimum.SpectralPhaseGrouping
import Isoholonomic.Frames.ExactMinimum.ResidueChains
import Isoholonomic.Frames.ExactMinimum.BlockEnergy
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The lower bound for a single scalar exponential sector
-/

noncomputable section

namespace Isoholonomic.SectorLowerBound

open Matrix NormedSpace
open SpectralPhaseGrouping ResidueChains SpectralChain BlockEnergy
open scoped BigOperators Matrix.Norms.L2Operator

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ascending spectrum on an explicitly sized finite index type. -/
def ascending {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {n : ℕ}
    (hcard : Fintype.card ι = n) (i : Fin n) : ℝ :=
  hA.eigenvalues₀ (i.rev.cast hcard.symm)

theorem sum_ascending {M : Type*} [AddCommMonoid M] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {n : ℕ} (hcard : Fintype.card ι = n) (f : ℝ → M) :
    (∑ i : Fin n, f (ascending hA hcard i)) = ∑ i : ι, f (hA.eigenvalues i) := by
  let e : Fin n ≃ ι := Fin.revPerm.trans
    ((finCongr hcard.symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _)))
  simpa [e, ascending, Matrix.IsHermitian.eigenvalues, Fin.revPerm, Function.comp_def]
    using e.sum_comp (fun i => f (hA.eigenvalues i))

theorem sum_ascending_eq_trace {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {n : ℕ} (hcard : Fintype.card ι = n) :
    (∑ i : Fin n, ascending hA hcard i) = A.trace.re := by
  have h := sum_ascending hA hcard id
  simp only [id_eq] at h
  rw [h, hA.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

theorem sum_ascending_sq_eq_trace {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {n : ℕ} (hcard : Fintype.card ι = n) :
    (∑ i : Fin n, ascending hA hcard i ^ 2) = (A ^ 2).trace.re := by
  rw [sum_ascending hA hcard (fun a => a ^ 2)]
  let D := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hp : A ^ 2 = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (D ^ 2) := by
    rw [map_pow]
    congr 1
    exact hA.spectral_theorem
  rw [hp, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [D, pow_two, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum,
    ← Complex.ofReal_mul]

theorem map_ascending {M : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {n : ℕ} (hcard : Fintype.card ι = n) (f : ℝ → M) :
    Multiset.map (fun i : Fin n => f (ascending hA hcard i)) Finset.univ.val =
      Multiset.map (fun i : ι => f (hA.eigenvalues i)) Finset.univ.val := by
  let e : Fin n ≃ ι := Fin.revPerm.trans
    ((finCongr hcard.symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _)))
  have h := congrArg (Multiset.map (fun i : ι => f (hA.eigenvalues i)))
    (Multiset.map_univ_val_equiv e)
  simpa [Multiset.map_map, Function.comp_def, e, ascending,
    Matrix.IsHermitian.eigenvalues, Fin.revPerm] using h

theorem ascending_integral_shift {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {n : ℕ} (hcard : Fintype.card ι = n) (β : ℝ)
    (hExp : exp ((2 * Real.pi * Complex.I : ℂ) • A) = phase β • 1) (i : Fin n) :
    ∃ z : ℤ, ascending hA hcard i - β = (z : ℝ) := by
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))
    (i.rev.cast hcard.symm)
  simpa [j, ascending, Matrix.IsHermitian.eigenvalues]
    using full_eigenvalue_congruence hA β hExp j

end Spectrum

section Compression

variable {m s : ℕ}

def topEmbedding : Matrix (Fin m ⊕ Fin s) (Fin m) ℂ :=
  Matrix.fromRows 1 0

theorem topEmbedding_isometry :
    (topEmbedding (m := m) (s := s))ᴴ * topEmbedding (m := m) (s := s) =
      (1 : Matrix (Fin m) (Fin m) ℂ) := by
  simp [topEmbedding, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]

theorem topEmbedding_compression (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin s) ℂ) (D : Matrix (Fin s) (Fin s) ℂ) :
    (topEmbedding (m := m) (s := s))ᴴ * fromBlocks A B Bᴴ D * topEmbedding = A := by
  rw [topEmbedding, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp

theorem ascending_compression_interlaces
    {H : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℂ} (hH : H.IsHermitian)
    (j : Fin m) :
    let hC := Isoholonomic.Foundation.isHermitian_matrixCompression hH (topEmbedding (s := s))
    let x := ascending hH (by simp : Fintype.card (Fin m ⊕ Fin s) = m + s)
    let y := ascending hC (Fintype.card_fin m)
    x (leftIndex (s := s) j) ≤ y j ∧ y j ≤ x (rightIndex (s := s) j) := by
  dsimp only
  let k : Fin (Fintype.card (Fin m)) := j.rev.cast (Fintype.card_fin m).symm
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin m ⊕ Fin s) := by simp
  have h := Isoholonomic.Foundation.matrixCompression_interlacing hH topEmbedding
    topEmbedding_isometry k hcard
  have hleft :
      ((leftIndex (s := s) j).rev.cast
        (by simp : m + s = Fintype.card (Fin m ⊕ Fin s))) =
        ⟨k.val + (Fintype.card (Fin m ⊕ Fin s) - Fintype.card (Fin m)), by omega⟩ := by
    apply Fin.ext
    simp [leftIndex, Fin.rev, k]
    omega
  have hright :
      ((rightIndex (s := s) j).rev.cast
        (by simp : m + s = Fintype.card (Fin m ⊕ Fin s))) =
        ⟨k.val, k.isLt.trans_le hcard⟩ := by
    apply Fin.ext
    simp [rightIndex, Fin.rev, k]
    omega
  unfold ascending
  rw [hleft, hright]
  exact h

/-- A real diagonal compression and its ordered spectrum have identical multisets. -/
theorem ascending_eq_diag_multiset {C : Matrix (Fin m) (Fin m) ℂ}
    (hC : C.IsHermitian) (a : Fin m → ℝ)
    (hdiag : C = diagonal (fun i => (a i : ℂ))) :
    Multiset.map (ascending hC (Fintype.card_fin m)) Finset.univ.val =
      Multiset.map a Finset.univ.val := by
  have hroot : C.charpoly.roots = Multiset.map (fun i => (a i : ℂ)) Finset.univ.val := by
    rw [hdiag, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h := congrArg (Multiset.map Complex.re)
    (hC.roots_charpoly_eq_eigenvalues.symm.trans hroot)
  have hm := map_ascending hC (Fintype.card_fin m) id
  simp only [id_eq] at hm
  exact hm.trans (by simpa [Multiset.map_map, Function.comp_def] using h)

end Compression

section ScalarSector

variable {m s : ℕ}

/-- A normal generator restricted to one scalar exponential sector. -/
def normalMatrix (a : Fin m → ℝ) (B : Matrix (Fin m) (Fin s) ℂ) :
    Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) ℂ :=
  fromBlocks (diagonal (fun i => (a i : ℂ))) B Bᴴ 0

theorem normalMatrix_isHermitian (a : Fin m → ℝ) (B : Matrix (Fin m) (Fin s) ℂ) :
    (normalMatrix a B).IsHermitian := by
  change (normalMatrix a B)ᴴ = normalMatrix a B
  simp [normalMatrix, fromBlocks_conjTranspose]

private theorem sum_shift {n : ℕ} (x : Fin n → ℝ) (β : ℝ) :
    (∑ i, (x i - β)) = (∑ i, x i) - (n : ℝ) * β := by
  simp [Finset.sum_sub_distrib, nsmul_eq_mul]

private theorem sum_sq_shift {n : ℕ} (x : Fin n → ℝ) (β : ℝ) :
    (∑ i, (x i - β) ^ 2) =
      (∑ i, x i ^ 2) - 2 * β * (∑ i, x i) + (n : ℝ) * β ^ 2 := by
  simp_rw [show ∀ y : ℝ, (y - β) ^ 2 = y ^ 2 - (2 * β) * y + β ^ 2 from
    fun y => by ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem fract_eq_phase_fraction {a q β : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (h : phase (-q) * phase a = phase β) :
    Int.fract (a - β) = q := by
  obtain ⟨k, hk⟩ := compression_eigenvalue_congruence a q β h
  rw [hk, Int.fract_intCast_add, (Int.fract_eq_self).2 ⟨hq₀, hq₁⟩]

/-- In a scalar sector the ordered compression phases form the prescribed multiset.
Their residue chain cost lower bounds the squared Hilbert–Schmidt norm of the coupling. -/
theorem scalar_sector_lower_bound (hs : 0 < s)
    (a q : Fin m → ℝ) (B : Matrix (Fin m) (Fin s) ℂ) (β : ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j < 1)
    (hphase : ∀ j, phase (-q j) * phase (a j) = phase β)
    (hExp : exp ((2 * Real.pi * Complex.I : ℂ) • normalMatrix a B) = phase β • 1) :
    ∃ p : Fin m → ℝ,
      Multiset.map p Finset.univ.val = Multiset.map q Finset.univ.val ∧
      (∀ j, 0 ≤ p j ∧ p j < 1) ∧
      (∑ r : Fin s, symmetricPhaseCost (chainPhases p r)) ≤ hilbertSchmidtSq B := by
  classical
  let H := normalMatrix a B
  let hH := normalMatrix_isHermitian a B
  let C := (topEmbedding (m := m) (s := s))ᴴ * H * topEmbedding (m := m) (s := s)
  let hC : C.IsHermitian := Isoholonomic.Foundation.isHermitian_matrixCompression
    hH (topEmbedding (m := m) (s := s))
  have hdiag : C = diagonal (fun i => (a i : ℂ)) := topEmbedding_compression _ B 0
  let x := ascending hH (by simp : Fintype.card (Fin m ⊕ Fin s) = m + s)
  let y := ascending hC (Fintype.card_fin m)
  let p (j : Fin m) := Int.fract (y j - β)
  have hp : ∀ j, 0 ≤ p j ∧ p j < 1 :=
    fun j => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hperm : Multiset.map p Finset.univ.val = Multiset.map q Finset.univ.val := by
    have h := congrArg (Multiset.map (fun z : ℝ => Int.fract (z - β)))
      (ascending_eq_diag_multiset hC a hdiag)
    have hfr (j : Fin m) : Int.fract (a j - β) = q j :=
      fract_eq_phase_fraction (hq j).1 (hq j).2 (hphase j)
    simpa only [Multiset.map_map, Function.comp_apply, p, y, hfr] using h
  refine ⟨p, hperm, hp, ?_⟩
  have hInt (i : Fin (m + s)) : ∃ k : ℤ, x i - β = (k : ℝ) :=
    ascending_integral_shift hH (by simp) β hExp i
  choose z hz using hInt
  have hint (j : Fin m) : 0 ≤ p j ∧ p j < 1 ∧
      ∃ k : ℤ, y j - β = (k : ℝ) + p j :=
    ⟨(hp j).1, (hp j).2, ⌊y j - β⌋, (Int.floor_add_fract _).symm⟩
  have hleft (j : Fin m) : (z (leftIndex (s := s) j) : ℝ) ≤ y j - β := by
    rw [← hz]
    exact sub_le_sub_right (ascending_compression_interlaces hH j).1 β
  have hright (j : Fin m) : y j - β ≤ (z (rightIndex (s := s) j) : ℝ) := by
    rw [← hz]
    exact sub_le_sub_right (ascending_compression_interlaces hH j).2 β
  have htrace : (∑ i, x i) = ∑ j, y j := by
    change (∑ i, ascending hH _ i) = ∑ j, ascending hC _ j
    rw [sum_ascending_eq_trace, sum_ascending_eq_trace, hdiag]
    simp [normalMatrix, Matrix.trace, Fintype.sum_sum_type]
  have htraceShift : (∑ i, (z i : ℝ)) - (∑ j, (y j - β)) = (s : ℝ) * -β := by
    simp_rw [← hz]
    rw [sum_shift, sum_shift, htrace, Nat.cast_add]
    ring
  have h := trace_cost_bound_of_interlacing hs z (fun j => y j - β) p (-β)
    hleft hright hint htraceShift
  have hdiff :
      (∑ i, (z i : ℝ) ^ 2) - (∑ j, (y j - β) ^ 2) - (s : ℝ) * (-β) ^ 2 =
        (∑ i, x i ^ 2) - (∑ j, y j ^ 2) := by
    simp_rw [← hz]
    rw [sum_sq_shift, sum_sq_shift, htrace, Nat.cast_add]
    ring
  rw [hdiff] at h
  have hE : (∑ i, x i ^ 2) - (∑ j, y j ^ 2) = 2 * hilbertSchmidtSq B := by
    change (∑ i, (ascending hH _ i) ^ 2) - (∑ j, (ascending hC _ j) ^ 2) = _
    rw [sum_ascending_sq_eq_trace, sum_ascending_sq_eq_trace, hdiag]
    exact trace_square_zero_compression _ B
  rw [hE] at h
  linarith only [h]

/-- A scalar sector with no complementary coordinates has only trivial gate phases. -/
theorem scalar_sector_zero_complement (a q : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin 0) ℂ) (β : ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j < 1)
    (hphase : ∀ j, phase (-q j) * phase (a j) = phase β)
    (hExp : exp ((2 * Real.pi * Complex.I : ℂ) • normalMatrix a B) = phase β • 1)
    (j : Fin m) : q j = 0 := by
  let d : Fin m ⊕ Fin 0 → ℂ := Sum.elim (fun i => (a i : ℂ)) Fin.elim0
  have hdiag : normalMatrix a B = diagonal d := by
    ext i k
    cases i with
    | inl i =>
        cases k with
        | inl k => simp [normalMatrix, d, diagonal_apply]
        | inr k => exact k.elim0
    | inr i => exact i.elim0
  rw [hdiag, ← Matrix.diagonal_smul, Matrix.exp_diagonal] at hExp
  have hentry := congrArg (fun M : Matrix (Fin m ⊕ Fin 0) (Fin m ⊕ Fin 0) ℂ =>
    M (Sum.inl j) (Sum.inl j)) hExp
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Pi.coe_exp, Pi.smul_apply, d, Sum.elim_inl, ← Complex.exp_eq_exp_ℂ] at hentry
  have hj : phase (a j) = phase β := by
    unfold phase
    rw [mul_comm (a j : ℂ)]
    exact hentry
  obtain ⟨k, hk⟩ := (phase_eq_iff_exists_int _ _).mp hj
  have hfrac := fract_eq_phase_fraction (hq j).1 (hq j).2 (hphase j)
  rw [show a j - β = (k : ℝ) by linarith, Int.fract_intCast] at hfrac
  exact hfrac.symm

end ScalarSector

#print axioms sum_ascending_eq_trace
#print axioms sum_ascending_sq_eq_trace
#print axioms ascending_compression_interlaces
#print axioms ascending_eq_diag_multiset
#print axioms ascending_integral_shift
#print axioms scalar_sector_lower_bound
#print axioms scalar_sector_zero_complement

end Isoholonomic.SectorLowerBound
