import Isoholonomic.Frames.ExactMinimum.ExactThreshold
import Isoholonomic.Frames.ExactMinimum.ExactLengthLower

/-! # The two worked examples of the note

* Section 3: for `N = 3`, `n = 2` and `Γ = -I₂`, Theorem 1 gives the minimum `3π²`.
* Section 4.1: for `Γ = diag(1, ω, ω²)`, `ω = e^{2πi/3}`, `N = 4`, `n = 3`, every candidate cut
  `λ⁻¹ Γ`, `λ ∈ spec Γ`, has nonzero normalized phases `1/3, 2/3`, the single terms sum to `4/9`,
  the codimension-one pair term is `1/9`, and the minimum over the cuts is `20π²/9`.
* Section 4.1: the projective lower bound of Sönnerborn's projective paper, Eq. (30), has square
  `16π²/9` in this example. -/

namespace Isoholonomic.ExactLength

open Matrix Polynomial Isoholonomic.Frames
open scoped BigOperators

/-- The eigenvalues of a diagonal matrix, with multiplicity. -/
theorem roots_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℂ) :
    (diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
    show Multiset.map (fun i => X - C (d i)) Finset.univ.val =
      (Finset.univ.val.map d).map (fun a => X - C a) by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]

/-- A diagonal matrix with entries on the unit circle is unitary. -/
theorem diagonal_mem_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℂ)
    (hd : ∀ i, ‖d i‖ = 1) : diagonal d ∈ unitary (Matrix κ κ ℂ) := by
  rw [← Matrix.unitaryGroup, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  have h := Complex.mul_conj' (d i)
  rw [hd i] at h
  simpa using h

/-- The canonical phase list depends only on the eigenvalues. -/
theorem nonunitPhases_congr {κ : Type*} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℂ}
    (h : A.charpoly.roots = B.charpoly.roots) : nonunitPhases A = nonunitPhases B := by
  unfold nonunitPhases
  rw [h]

/-! ### Section 3: the gate `-I₂` in dimension three -/

theorem E_neg_pi : IsoholonomicWitness.E (-(2 * Real.pi * (1 / 2))) 1 = -1 := by
  rw [IsoholonomicWitness.E]
  have h : (((-(2 * Real.pi * (1 / 2)) * 1 : ℝ)) : ℂ) * Complex.I =
      -((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- The nonidentity phases of `-I₂` are `1/2, 1/2`. -/
theorem nonunitPhases_neg_one : nonunitPhases (-1 : Matrix (Fin 2) (Fin 2) ℂ) = [1 / 2, 1 / 2] := by
  have h := nonunitPhases_of_roots (-1 : Matrix (Fin 2) (Fin 2) ℂ) (m := 2)
    (fun _ => (1 / 2 : ℝ)) monotone_const (fun _ => by norm_num) (by
      rw [show (-1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal (fun _ => -1) by
        rw [← Matrix.diagonal_one, Matrix.diagonal_neg], roots_diagonal]
      simp only [Fintype.card_fin, Nat.sub_self, Multiset.replicate_zero, zero_add, E_neg_pi])
  rw [h]
  rfl

/-- The single terms of a two-phase list. -/
theorem singleSum_pair (a b : ℝ) : singleSum [a, b] = a * (1 - a) + b * (1 - b) := by
  unfold singleSum
  erw [Fin.sum_univ_two]
  rfl

/-- The codimension-one pair term of a two-phase list. -/
theorem pairSum_one_pair (a b : ℝ) : pairSum 1 [a, b] = a * (1 - b) := by
  unfold pairSum
  erw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp

/-- The exact formula at `d = 1` and phases `1/2, 1/2` equals `3π²`. -/
theorem candidateSq_half_half : candidateSq 1 [1 / 2, 1 / 2] = 3 * Real.pi ^ 2 := by
  rw [candidateSq_eq_single_add_pair, singleSum_pair, pairSum_one_pair]
  ring

/-- **Section 3.** For `N = 3`, `n = 2` and `Γ = -I₂`, the least squared length among horizontal
lifts from any orthonormal initial frame is `3π²`. -/
theorem minimum_neg_one_three_two (E : Matrix (Fin 3) (Fin 2) ℂ) (hE : Eᴴ * E = 1) :
    IsLeast (lengthSqSet E (-1)) (3 * Real.pi ^ 2) := by
  have hU : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show (-1 : Matrix (Fin 2) (Fin 2) ℂ) = diagonal (fun _ => -1) by
      rw [← Matrix.diagonal_one, Matrix.diagonal_neg]]
    exact diagonal_mem_unitary _ fun _ => by simp
  have h := exactMinimumStatement (κ := Fin 2) (ι := Fin 3) E (-1) hE hU (by simp)
  rw [nonunitPhases_neg_one, Fintype.card_fin, Fintype.card_fin,
    show 3 - 2 = 1 from rfl, candidateSq_half_half] at h
  exact h

/-! ### Section 4.1: the gate `diag(1, ω, ω²)` -/

/-- The primitive cube root of unity `ω = e^{2πi/3}`. -/
noncomputable def cubeRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- The gate `diag(1, ω, ω²)`. -/
noncomputable def cubeGate : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun l => cubeRoot ^ (l : ℕ)

theorem cubeRoot_pow_three : cubeRoot ^ 3 = 1 := by
  rw [cubeRoot, ← Complex.exp_nat_mul]
  rw [show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_two_pi_mul_I

theorem cubeRoot_ne_zero : cubeRoot ≠ 0 := Complex.exp_ne_zero _

theorem norm_cubeRoot : ‖cubeRoot‖ = 1 := by
  rw [cubeRoot, show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem roots_cubeGate : cubeGate.charpoly.roots = ↑[1, cubeRoot, cubeRoot ^ 2] := by
  rw [cubeGate, roots_diagonal, Fin.univ_val_map]
  show (↑[cubeRoot ^ 0, cubeRoot ^ 1, cubeRoot ^ 2] : Multiset ℂ) = _
  rw [pow_zero, pow_one]

theorem E_neg_third : IsoholonomicWitness.E (-(2 * Real.pi * (1 / 3))) 1 = cubeRoot ^ 2 := by
  rw [IsoholonomicWitness.E, cubeRoot, ← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) =
      (((-(2 * Real.pi * (1 / 3)) * 1 : ℝ)) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I]
  simp

theorem E_neg_two_thirds : IsoholonomicWitness.E (-(2 * Real.pi * (2 / 3))) 1 = cubeRoot := by
  rw [IsoholonomicWitness.E, cubeRoot]
  have h : 2 * (Real.pi : ℂ) * Complex.I / 3 =
      (((-(2 * Real.pi * (2 / 3)) * 1 : ℝ)) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I]
  simp

/-- The nonidentity phases of `diag(1, ω, ω²)` are `1/3, 2/3`. -/
theorem nonunitPhases_cubeGate : nonunitPhases cubeGate = [1 / 3, 2 / 3] := by
  have h := nonunitPhases_of_roots cubeGate (m := 2) ![1 / 3, 2 / 3]
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
      all_goals norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (by
      rw [roots_cubeGate, Fin.univ_val_map, Fintype.card_fin]
      show (↑[1, cubeRoot, cubeRoot ^ 2] : Multiset ℂ) =
        Multiset.replicate (3 - 2) (1 : ℂ) +
          (↑[IsoholonomicWitness.E (-(2 * Real.pi * (1 / 3))) 1,
            IsoholonomicWitness.E (-(2 * Real.pi * (2 / 3))) 1] : Multiset ℂ)
      rw [E_neg_third, E_neg_two_thirds, show 3 - 2 = 1 from rfl, Multiset.replicate_one,
        Multiset.singleton_add, Multiset.cons_coe]
      exact Multiset.coe_eq_coe.mpr (List.Perm.cons _ (List.Perm.swap _ _ _)))
  rw [h]
  simp [List.ofFn_succ]

/-- Every candidate cut `λ⁻¹ Γ`, `λ ∈ spec Γ`, has the same eigenvalues `1, ω, ω²`. -/
theorem roots_cut_cubeGate {lam : ℂ} (hlam : lam ∈ cubeGate.charpoly.roots) :
    (lam⁻¹ • cubeGate).charpoly.roots = cubeGate.charpoly.roots := by
  have hω := cubeRoot_pow_three
  rw [roots_cubeGate] at hlam ⊢
  rw [cubeGate, ← Matrix.diagonal_smul, roots_diagonal, Fin.univ_val_map]
  show (↑[lam⁻¹ * cubeRoot ^ 0, lam⁻¹ * cubeRoot ^ 1, lam⁻¹ * cubeRoot ^ 2] : Multiset ℂ) = _
  rw [pow_zero, pow_one, mul_one]
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hlam
  rcases hlam with rfl | rfl | rfl
  · rw [inv_one, one_mul, one_mul]
  · have h21 : cubeRoot ^ 2 * cubeRoot = 1 := by rw [← pow_succ]; exact hω
    have e1 : cubeRoot⁻¹ = cubeRoot ^ 2 := (eq_inv_of_mul_eq_one_left h21).symm
    have h4 : cubeRoot ^ 2 * cubeRoot ^ 2 = cubeRoot := by linear_combination cubeRoot * hω
    rw [e1, h21, h4]
    exact Multiset.coe_eq_coe.mpr (List.rotate_perm [cubeRoot ^ 2, 1, cubeRoot] 1).symm
  · have h12 : cubeRoot * cubeRoot ^ 2 = 1 := by rw [← pow_succ']; exact hω
    have e1 : (cubeRoot ^ 2)⁻¹ = cubeRoot := (eq_inv_of_mul_eq_one_left h12).symm
    rw [e1, h12, ← pow_two]
    exact Multiset.coe_eq_coe.mpr (List.rotate_perm [cubeRoot, cubeRoot ^ 2, 1] 2).symm

/-- **Section 4.1, example.** At each candidate cut the nonzero normalized phases are `1/3, 2/3`. -/
theorem nonunitPhases_cut_cubeGate {lam : ℂ} (hlam : lam ∈ cubeGate.charpoly.roots) :
    nonunitPhases (lam⁻¹ • cubeGate) = [1 / 3, 2 / 3] := by
  rw [nonunitPhases_congr (roots_cut_cubeGate hlam), nonunitPhases_cubeGate]

/-- The single terms sum to `4/9` and the codimension-one pair term is `1/9`. -/
theorem single_and_pair_third :
    singleSum [1 / 3, 2 / 3] = 4 / 9 ∧ pairSum 1 [1 / 3, 2 / 3] = 1 / 9 := by
  rw [singleSum_pair, pairSum_one_pair]
  constructor <;> norm_num

theorem candidateSq_third : candidateSq 1 [1 / 3, 2 / 3] = 20 * Real.pi ^ 2 / 9 := by
  rw [candidateSq_eq_single_add_pair, single_and_pair_third.1, single_and_pair_third.2]
  ring

theorem cut_mem_unitary {lam : ℂ} (hlam : lam ∈ cubeGate.charpoly.roots) :
    lam⁻¹ • cubeGate ∈ unitary (Matrix (Fin 3) (Fin 3) ℂ) := by
  have hnorm : ‖lam‖ = 1 := by
    rw [roots_cubeGate] at hlam
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hlam
    rcases hlam with rfl | rfl | rfl
    · exact norm_one
    · exact norm_cubeRoot
    · rw [norm_pow, norm_cubeRoot, one_pow]
  rw [cubeGate, ← Matrix.diagonal_smul]
  refine diagonal_mem_unitary _ fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, hnorm, inv_one, one_mul, norm_pow,
    norm_cubeRoot, one_pow]

/-- **Section 4.1, example.** For `N = 4`, `n = 3` and every orthonormal initial frame, each
candidate cut `λ⁻¹ Γ`, `λ ∈ spec Γ`, of `Γ = diag(1, ω, ω²)` has attained squared minimum
`20π²/9`; hence the minimum over the cuts, `min_λ M_{4,3}(λ⁻¹ Γ)`, is `20π²/9`. -/
theorem minimum_cuts_cubeGate (E : Matrix (Fin 4) (Fin 3) ℂ) (hE : Eᴴ * E = 1) :
    (∀ lam ∈ cubeGate.charpoly.roots,
      IsLeast (lengthSqSet E (lam⁻¹ • cubeGate)) (20 * Real.pi ^ 2 / 9)) ∧
    IsLeast (⋃ lam ∈ cubeGate.charpoly.roots, lengthSqSet E (lam⁻¹ • cubeGate))
      (20 * Real.pi ^ 2 / 9) := by
  have hcut : ∀ lam ∈ cubeGate.charpoly.roots,
      IsLeast (lengthSqSet E (lam⁻¹ • cubeGate)) (20 * Real.pi ^ 2 / 9) := by
    intro lam hlam
    have h := exactMinimumStatement (κ := Fin 3) (ι := Fin 4) E (lam⁻¹ • cubeGate) hE
      (cut_mem_unitary hlam) (by simp)
    rw [nonunitPhases_cut_cubeGate hlam, Fintype.card_fin, Fintype.card_fin,
      show 4 - 3 = 1 from rfl, candidateSq_third] at h
    exact h
  refine ⟨hcut, ?_, ?_⟩
  · have h1 : (1 : ℂ) ∈ cubeGate.charpoly.roots := by
      rw [roots_cubeGate]
      exact Multiset.mem_coe.mpr List.mem_cons_self
    exact Set.mem_biUnion h1 (hcut 1 h1).1
  · intro x hx
    obtain ⟨lam, hlam, hx⟩ := Set.mem_iUnion₂.mp hx
    exact (hcut lam hlam).2 hx

/-! ### Section 4.1: the projective bound of Sönnerborn's Eq. (30) -/

/-- The cost `|x| (2π - |x|)` of one eigenphase difference in Sönnerborn's Eq. (30). -/
noncomputable def arcCost (x : ℝ) : ℝ := |x| * (2 * Real.pi - |x|)

/-- The quantity under the square root in Sönnerborn's projective bound (Phys. Rev. A 111,
052429, Eq. (30)) for the index `k ∈ {0, …, n}`: with eigenphases `θ_1, …, θ_n ∈ [0, 2π)` of a
representative and `θ_0 = 0`, the sum `Σ_l |θ_l - θ_k| (2π - |θ_l - θ_k|)`. -/
noncomputable def projectiveBoundTerm {n : ℕ} (θ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ l : Fin n, arcCost (θ l - (Fin.cons 0 θ : Fin (n + 1) → ℝ) k)

/-- The eigenphases `0, 2π/3, 4π/3` of `diag(1, ω, ω²)`. -/
noncomputable def cubePhases (l : Fin 3) : ℝ := 2 * Real.pi / 3 * (l : ℕ)

/-- The eigenvalues of `diag(1, ω, ω²)` are `e^{iθ_l}` with `θ_l ∈ [0, 2π)`. -/
theorem cubePhases_spec (l : Fin 3) :
    Complex.exp ((cubePhases l : ℂ) * Complex.I) = cubeGate l l ∧
      0 ≤ cubePhases l ∧ cubePhases l < 2 * Real.pi := by
  have hpi := Real.pi_pos
  have hl : ((l : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ l.isLt
  refine ⟨?_, by unfold cubePhases; positivity, by unfold cubePhases; nlinarith⟩
  rw [cubeGate, Matrix.diagonal_apply_eq, cubeRoot, ← Complex.exp_nat_mul, cubePhases]
  congr 1
  push_cast
  ring

theorem arcCost_cube (l i : Fin 3) :
    arcCost (cubePhases l - cubePhases i) =
      4 * Real.pi ^ 2 / 9 *
        (|((l : ℕ) : ℝ) - (i : ℕ)| * (3 - |((l : ℕ) : ℝ) - (i : ℕ)|)) := by
  have hpi := Real.pi_pos
  have h : cubePhases l - cubePhases i = 2 * Real.pi / 3 * (((l : ℕ) : ℝ) - (i : ℕ)) := by
    unfold cubePhases; ring
  rw [arcCost, h, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)]
  ring

theorem cube_term_sum (i : Fin 3) :
    ∑ l : Fin 3, arcCost (cubePhases l - cubePhases i) = 16 * Real.pi ^ 2 / 9 := by
  simp only [arcCost_cube, ← Finset.mul_sum, Fin.sum_univ_three]
  fin_cases i <;> norm_num <;> ring

theorem projectiveBoundTerm_cube (k : Fin 4) :
    projectiveBoundTerm cubePhases k = 16 * Real.pi ^ 2 / 9 := by
  unfold projectiveBoundTerm
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [Fin.cons_zero, show (0 : ℝ) = cubePhases 0 by simp [cubePhases]]
    exact cube_term_sum 0
  · rw [Fin.cons_succ]
    exact cube_term_sum i

/-- **Section 4.1, last sentence.** In the example `Γ = diag(1, ω, ω²)`, Sönnerborn's projective
lower bound `L(Γ̄) = min_{0 ≤ k ≤ n} √(Σ_l |θ_l - θ_k| (2π - |θ_l - θ_k|))` equals `4π/3`, so
its square is `16π²/9`. -/
theorem projectiveBound_cube :
    IsLeast (Set.range fun k : Fin 4 => Real.sqrt (projectiveBoundTerm cubePhases k))
        (4 * Real.pi / 3) ∧ (4 * Real.pi / 3) ^ 2 = 16 * Real.pi ^ 2 / 9 := by
  have hpi := Real.pi_pos
  have hsq : Real.sqrt (16 * Real.pi ^ 2 / 9) = 4 * Real.pi / 3 := by
    rw [show 16 * Real.pi ^ 2 / 9 = (4 * Real.pi / 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  refine ⟨⟨⟨0, by simp only [projectiveBoundTerm_cube, hsq]⟩, ?_⟩, by ring⟩
  rintro x ⟨k, rfl⟩
  simp only [projectiveBoundTerm_cube, hsq, le_refl]

end Isoholonomic.ExactLength
