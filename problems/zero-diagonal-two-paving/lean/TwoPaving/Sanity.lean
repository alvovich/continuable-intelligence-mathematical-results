import TwoPaving.Main

set_option autoImplicit false

/-!
# Checks of the definitions

Norms of compressions, the two trivial partitions, small orders, objects of the class, the role of
the hypotheses.
-/

namespace TwoPaving

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

section Compress

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The norm of the principal submatrix is the norm of `P_S A P_S`, where `P_S` is the diagonal
projection with range the coordinates in `S`. -/
theorem norm_compress (A : Matrix ι ι ℂ) (S : Finset ι) :
    ‖compress A S‖ = ‖diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) * A *
      diagonal (fun i => if i ∈ S then (1 : ℂ) else 0)‖ := by
  set D : Matrix ι ι ℂ := diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) with hD
  set V : Matrix ι S ℂ := (1 : Matrix ι ι ℂ).submatrix id (fun i : S => (i : ι)) with hV
  have hVV : Vᴴ * V = 1 := by
    have h1 : Vᴴ = (1 : Matrix ι ι ℂ).submatrix (fun i : S => (i : ι)) id := by
      rw [hV, conjTranspose_submatrix, conjTranspose_one]
    have h2 : Vᴴ * V = (1 * 1 : Matrix ι ι ℂ).submatrix (fun i : S => (i : ι))
        fun i : S => (i : ι) := by
      rw [h1]
      rfl
    rw [h2, mul_one, submatrix_one _ Subtype.val_injective]
  have hVD : V * Vᴴ = D := by
    ext i j
    rw [mul_apply, hD, diagonal_apply]
    simp only [hV, conjTranspose_apply, submatrix_apply, id, one_apply, RCLike.star_def]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : S)]
      · by_cases hij : i = j
        · simp [hij, hij ▸ hi]
        · simp [hij, Ne.symm hij]
      · intro b _ hb
        have : i ≠ b := fun h => hb (Subtype.ext h.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro b _
        have : i ≠ b := fun h => hi (h ▸ b.2)
        simp [this]
  have hc : compress A S = Vᴴ * A * V := by
    ext i j
    simp [hV, compress, mul_apply, one_apply]
  have hV1 : ‖V‖ ≤ 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self V
    rw [hVV] at h1
    have h2 : ‖(1 : Matrix S S ℂ)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp
    nlinarith [norm_nonneg V]
  have hV1' : ‖Vᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hbound : ∀ {κ μ : Type _} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      (X : Matrix κ μ ℂ) (Y : Matrix μ μ ℂ) (Z : Matrix μ κ ℂ), ‖X‖ ≤ 1 → ‖Z‖ ≤ 1 →
      ‖X * Y * Z‖ ≤ ‖Y‖ := by
    intro κ μ _ _ _ _ X Y Z hX hZ
    calc ‖X * Y * Z‖ ≤ ‖X * Y‖ * ‖Z‖ := l2_opNorm_mul _ _
      _ ≤ ‖X * Y‖ * 1 := by gcongr
      _ ≤ ‖X‖ * ‖Y‖ := by rw [mul_one]; exact l2_opNorm_mul _ _
      _ ≤ 1 * ‖Y‖ := by gcongr
      _ = ‖Y‖ := one_mul _
  apply le_antisymm
  · have h1 : compress A S = Vᴴ * (D * A * D) * V := by
      rw [hc, ← hVD]
      have : Vᴴ * (V * Vᴴ * A * (V * Vᴴ)) * V = (Vᴴ * V) * (Vᴴ * A * V) * (Vᴴ * V) := by
        simp only [Matrix.mul_assoc]
      rw [this, hVV, one_mul, mul_one]
    rw [h1]
    exact hbound _ _ _ hV1' hV1
  · have h1 : D * A * D = V * compress A S * Vᴴ := by
      rw [hc, ← hVD]
      simp only [Matrix.mul_assoc]
    rw [h1]
    exact hbound _ _ _ hV1 hV1'

/-- Compressions do not increase the norm. -/
theorem norm_compress_le (A : Matrix ι ι ℂ) (S : Finset ι) : ‖compress A S‖ ≤ ‖A‖ := by
  rw [norm_compress]
  set D : Matrix ι ι ℂ := diagonal (fun i => if i ∈ S then (1 : ℂ) else 0)
  have hD1 : ‖D‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    split_ifs <;> simp
  calc ‖D * A * D‖ ≤ ‖D * A‖ * ‖D‖ := l2_opNorm_mul _ _
    _ ≤ ‖D * A‖ * 1 := by gcongr
    _ ≤ ‖D‖ * ‖A‖ := by rw [mul_one]; exact l2_opNorm_mul _ _
    _ ≤ 1 * ‖A‖ := by gcongr
    _ = ‖A‖ := one_mul _

/-- The compression to all the coordinates has the norm of the matrix. -/
theorem norm_compress_univ (A : Matrix ι ι ℂ) : ‖compress A Finset.univ‖ = ‖A‖ := by
  rw [norm_compress]
  simp

end Compress

variable {n : ℕ}

/-- The minimum in the definition of `β₂` is attained. -/
theorem exists_beta₂_eq (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ S : Finset (Fin n), beta₂ A = max ‖compress A S‖ ‖compress A Sᶜ‖ / ‖A‖ := by
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun S : Finset (Fin n) => max ‖compress A S‖ ‖compress A Sᶜ‖)
  exact ⟨S, by rw [beta₂, hS]⟩

/-- `β₂` is a lower bound for all the partitions. -/
theorem beta₂_le (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) :
    beta₂ A ≤ max ‖compress A S‖ ‖compress A Sᶜ‖ / ‖A‖ := by
  unfold beta₂
  gcongr
  exact Finset.inf'_le _ (Finset.mem_univ S)

theorem beta₂_nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ beta₂ A := by
  obtain ⟨S, hS⟩ := exists_beta₂_eq A
  rw [hS]
  positivity

theorem beta₂_le_one (A : Matrix (Fin n) (Fin n) ℂ) : beta₂ A ≤ 1 := by
  refine (beta₂_le A Finset.univ).trans (div_le_one_of_le₀ ?_ (norm_nonneg A))
  exact max_le (norm_compress_le _ _) (norm_compress_le _ _)

/-- The trivial partitions, with an empty block, are never better than the others: whether they are
allowed does not matter for the class of the question. -/
theorem nontrivial_of_paving {A : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)}
    (h : ‖compress A S‖ < ‖A‖ ∧ ‖compress A Sᶜ‖ < ‖A‖) : S.Nonempty ∧ Sᶜ.Nonempty := by
  constructor
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have := h.2
    rw [Finset.compl_empty, norm_compress_univ] at this
    exact lt_irrefl _ this
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [Finset.compl_eq_empty_iff] at h0
    have := h.1
    rw [h0, norm_compress_univ] at this
    exact lt_irrefl _ this

/-- The supremum of `β₂` over the nonzero matrices of the class is below one. -/
theorem sSup_beta₂_lt_one (n : ℕ) :
    sSup {b : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℂ, IsZeroDiagHermitian A ∧ A ≠ 0 ∧ beta₂ A = b} <
      1 := by
  obtain ⟨c, hc, hmax⟩ := exists_bound n
  refine (Real.sSup_le (a := max c 0) ?_ (le_max_right _ _)).trans_lt (max_lt hc one_pos)
  rintro _ ⟨A, hA, h0, rfl⟩
  exact (hmax A hA h0).trans (le_max_left _ _)

/-! ## Objects and degenerate cases -/

/-- In the orders zero and one the only matrix of the class is zero. -/
theorem eq_zero_of_order_lt_two (hn : n < 2) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsZeroDiagHermitian A) : A = 0 := by
  ext i j
  have : i = j := Fin.ext (by omega)
  rw [this, hA.2, Matrix.zero_apply]

/-- All the off-diagonal entries are one: a nonzero matrix of the class for every order from two
on. -/
theorem exists_zeroDiagHermitian (n : ℕ) :
    ∃ A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ, IsZeroDiagHermitian A ∧ A ≠ 0 := by
  refine ⟨Matrix.of fun i j => if i = j then 0 else 1, ⟨?_, fun i => by simp⟩, fun h => ?_⟩
  · ext i j
    rw [conjTranspose_apply, of_apply, of_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  · have := congrFun (congrFun h 0) 1
    simp at this

/-- The hypotheses of the statement are satisfiable. -/
theorem statement_witness :
    (∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (_ : IsZeroDiagHermitian A) (_ : A ≠ 0), True) ∧
      ∃ _ : ℕ, True := by
  obtain ⟨A, hA, h0⟩ := exists_zeroDiagHermitian 0
  exact ⟨⟨_, A, hA, h0, trivial⟩, 0, trivial⟩

/-- The hypothesis on the diagonal cannot be dropped: `β₂` of the identity matrix is one. -/
theorem beta₂_one (n : ℕ) : beta₂ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := by
  have h1 : ∀ S : Finset (Fin (n + 1)), S.Nonempty →
      ‖compress (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) S‖ = 1 := by
    intro S hS
    have : Nonempty S := hS.to_subtype
    rw [compress, submatrix_one _ Subtype.val_injective]
    exact CStarRing.norm_one
  have h2 : ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ = 1 := CStarRing.norm_one
  refine le_antisymm (beta₂_le_one _) ?_
  obtain ⟨S, hS⟩ := exists_beta₂_eq (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  rw [hS, h2, div_one]
  rcases S.eq_empty_or_nonempty with rfl | h
  · rw [Finset.compl_empty, h1 _ Finset.univ_nonempty]
    exact le_max_right _ _
  · rw [h1 S h]
    exact le_max_left _ _

/-- The matrix `[[0, 1], [1, 0]]` has `β₂ = 0`. -/
theorem beta₂_swap : beta₂ !![0, 1; 1, 0] = 0 := by
  refine le_antisymm ((beta₂_le _ {0}).trans (le_of_eq ?_)) (beta₂_nonneg _)
  have h1 : compress !![0, 1; 1, 0] ({0} : Finset (Fin 2)) = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Finset.mem_singleton] at hi hj
    subst hi hj
    rfl
  have h2 : compress !![0, 1; 1, 0] ({0} : Finset (Fin 2))ᶜ = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = 1 := Fin.eq_one_of_ne_zero i (by simpa using hi)
    have hj' : j = 1 := Fin.eq_one_of_ne_zero j (by simpa using hj)
    subst hi' hj'
    rfl
  rw [h1, h2, norm_zero, norm_zero, max_self, zero_div]

/-! ## Positive contractions: the bound on the diagonal -/

/-- The projection `1 - J / 3` of order three; its diagonal entries are `2 / 3`. -/
noncomputable def simplexProjection : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = j then 2 / 3 else -1 / 3

theorem simplexProjection_isHermitian : simplexProjection.IsHermitian := by
  ext i j
  by_cases hij : i = j
  · simp [simplexProjection, hij]
  · simp [simplexProjection, hij, Ne.symm hij]

theorem simplexProjection_mul_self : simplexProjection * simplexProjection = simplexProjection := by
  ext i j
  have h : ∀ a b : Fin 3, simplexProjection a b = (if a = b then 1 else 0) - 1 / 3 := by
    intro a b
    by_cases hab : a = b
    · simp only [simplexProjection, of_apply, if_pos hab]
      norm_num
    · simp only [simplexProjection, of_apply, if_neg hab]
      norm_num
  rw [mul_apply, h i j]
  simp only [h, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, ite_mul, one_mul, zero_mul,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- In `exists_paving_of_diag_le_half` the bound `1 / 2` cannot be replaced by `2 / 3`: the
projection `1 - J / 3` of order three is a positive contraction, its diagonal entries are `2 / 3`,
and for every `S` one of the two compressions has norm at least one. -/
theorem simplexProjection_no_paving :
    simplexProjection.PosSemidef ∧ ‖simplexProjection‖ ≤ 1 ∧
      (∀ i, simplexProjection i i = 2 / 3) ∧
      ∀ S : Finset (Fin 3),
        1 ≤ ‖compress simplexProjection S‖ ∨ 1 ≤ ‖compress simplexProjection Sᶜ‖ := by
  have hH := simplexProjection_isHermitian
  have hP := simplexProjection_mul_self
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := posSemidef_conjTranspose_mul_self simplexProjection
    rwa [hH.eq, hP] at this
  · have := l2_opNorm_conjTranspose_mul_self simplexProjection
    rw [hH.eq, hP] at this
    nlinarith [norm_nonneg simplexProjection]
  · intro i
    simp [simplexProjection]
  · have hentry : ∀ i j, i ≠ j →
        simplexProjection i j = -1 / 3 ∧ simplexProjection i i = 2 / 3 := by
      intro i j hij
      simp [simplexProjection, hij]
    have key : ∀ (S : Finset (Fin 3)) (i j : Fin 3), i ∈ S → j ∈ S → i ≠ j →
        1 ≤ ‖compress simplexProjection S‖ := by
      intro S i j hi hj hij
      set x : S → ℂ := Pi.single ⟨i, hi⟩ 1 - Pi.single ⟨j, hj⟩ 1 with hx
      have hx0 : x ≠ 0 := by
        intro h
        have := congrFun h ⟨i, hi⟩
        simp [hx, hij] at this
      have hSx : compress simplexProjection S *ᵥ x = x := by
        rw [hx, mulVec_sub, mulVec_single_one, mulVec_single_one]
        funext k
        simp only [Pi.sub_apply, col_apply, compress, submatrix_apply]
        by_cases hki : (k : Fin 3) = i
        · have : k = ⟨i, hi⟩ := Subtype.ext hki
          subst this
          rw [(hentry i j hij).1, (hentry i j hij).2, Pi.single_eq_same,
            Pi.single_eq_of_ne fun h => hij (Subtype.mk.inj h)]
          norm_num
        · by_cases hkj : (k : Fin 3) = j
          · have : k = ⟨j, hj⟩ := Subtype.ext hkj
            subst this
            rw [(hentry j i (Ne.symm hij)).1, (hentry j i (Ne.symm hij)).2, Pi.single_eq_same,
              Pi.single_eq_of_ne fun h => hij (Subtype.mk.inj h).symm]
            norm_num
          · rw [(hentry k i hki).1, (hentry k j hkj).1,
              Pi.single_eq_of_ne fun h => hki (congrArg Subtype.val h),
              Pi.single_eq_of_ne fun h => hkj (congrArg Subtype.val h), sub_self, sub_self]
      have h1 := l2_opNorm_mulVec (compress simplexProjection S) (WithLp.toLp 2 x)
      have h2 : 0 < ‖WithLp.toLp 2 x‖ := by
        rw [norm_pos_iff]
        intro h
        exact hx0 (congrArg WithLp.ofLp h)
      change ‖WithLp.toLp 2 (compress simplexProjection S *ᵥ x)‖ ≤ _ at h1
      rw [hSx] at h1
      exact le_of_mul_le_mul_right (by rwa [one_mul]) h2
    intro S
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S
    · exact Or.inl (key S 0 1 h0 h1 (by decide))
    · by_cases h2 : (2 : Fin 3) ∈ S
      · exact Or.inl (key S 0 2 h0 h2 (by decide))
      · exact Or.inr (key Sᶜ 1 2 (Finset.mem_compl.mpr h1) (Finset.mem_compl.mpr h2) (by decide))
    · by_cases h2 : (2 : Fin 3) ∈ S
      · exact Or.inl (key S 1 2 h1 h2 (by decide))
      · exact Or.inr (key Sᶜ 0 2 (Finset.mem_compl.mpr h0) (Finset.mem_compl.mpr h2) (by decide))
    · exact Or.inr (key Sᶜ 0 1 (Finset.mem_compl.mpr h0) (Finset.mem_compl.mpr h1) (by decide))

end TwoPaving
