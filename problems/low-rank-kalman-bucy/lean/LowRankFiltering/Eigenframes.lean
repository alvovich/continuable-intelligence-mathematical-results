import LowRankFiltering.Dynamics

/-! # The right and left eigenframes of the witness

The right eigenframe `T(t) L` and the left eigenframe `T(t) L^{-T}` diagonalize `A(t)` and
`A(t)ᵀ`. Their Gram matrices are the constants `Lᵀ L` and `L^{-1} L^{-T}`, the frames and
their inverses have uniformly bounded derivatives, and the pulled-back leading unit frames
are `±e₁`.
-/

namespace LowRankFiltering

open Matrix

/-- The inverse of the fixed eigenbasis `L`. -/
noncomputable def eigenbasisInv : Mat3 := !![1, 0, 0; 0, 1, 4 / 3; 0, 0, 1 / 3]

theorem eigenbasis_mul_inv : eigenbasis * eigenbasisInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenbasis, eigenbasisInv, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]

theorem eigenbasisInv_mul : eigenbasisInv * eigenbasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenbasis, eigenbasisInv, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]

/-- The right eigenframe `T(t) L`. -/
noncomputable def rightEigenframe (t : ℝ) : Mat3 := rotation t * eigenbasis

/-- The left eigenframe `T(t) L^{-T}`. -/
noncomputable def leftEigenframe (t : ℝ) : Mat3 := rotation t * eigenbasisInvᵀ

/-- The inverse `L^{-1} T(t)ᵀ` of the right eigenframe. -/
noncomputable def rightEigenframeInv (t : ℝ) : Mat3 := eigenbasisInv * (rotation t)ᵀ

/-- The inverse `Lᵀ T(t)ᵀ` of the left eigenframe. -/
noncomputable def leftEigenframeInv (t : ℝ) : Mat3 := eigenbasisᵀ * (rotation t)ᵀ

theorem rightEigenframe_inverse (t : ℝ) :
    rightEigenframe t * rightEigenframeInv t = 1 ∧
      rightEigenframeInv t * rightEigenframe t = 1 := by
  constructor
  · rw [rightEigenframe, rightEigenframeInv, Matrix.mul_assoc, ← Matrix.mul_assoc eigenbasis,
      eigenbasis_mul_inv, Matrix.one_mul, rotation_mul_transpose]
  · rw [rightEigenframe, rightEigenframeInv, Matrix.mul_assoc, ← Matrix.mul_assoc (rotation t)ᵀ,
      rotation_transpose_mul, Matrix.one_mul, eigenbasisInv_mul]

theorem leftEigenframe_inverse (t : ℝ) :
    leftEigenframe t * leftEigenframeInv t = 1 ∧
      leftEigenframeInv t * leftEigenframe t = 1 := by
  constructor
  · rw [leftEigenframe, leftEigenframeInv, Matrix.mul_assoc, ← Matrix.mul_assoc eigenbasisInvᵀ,
      ← transpose_mul, eigenbasis_mul_inv, transpose_one, Matrix.one_mul, rotation_mul_transpose]
  · rw [leftEigenframe, leftEigenframeInv, Matrix.mul_assoc, ← Matrix.mul_assoc (rotation t)ᵀ,
      rotation_transpose_mul, Matrix.one_mul, ← transpose_mul, eigenbasisInv_mul, transpose_one]

theorem frozen_transpose_leftEigenbasis :
    frozenDriftᵀ * eigenbasisInvᵀ = eigenbasisInvᵀ * eigenvalues := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frozenDrift, eigenbasisInv, eigenvalues, Matrix.mul_apply, Fin.sum_univ_three,
      cons_val_two]

/-- The left eigenframe diagonalizes `A(t)ᵀ` with the same ordered eigenvalues. -/
theorem plant_transpose_leftEigenframe (t : ℝ) :
    (plant t)ᵀ * leftEigenframe t = leftEigenframe t * eigenvalues := by
  rw [plant, transpose_mul, transpose_mul, transpose_transpose, leftEigenframe]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rotation t)ᵀ (rotation t), rotation_transpose_mul, Matrix.one_mul,
    frozen_transpose_leftEigenbasis]

/-- The Gram matrix of the right eigenframe is the constant `Lᵀ L`. -/
theorem rightEigenframe_gram (t : ℝ) :
    (rightEigenframe t)ᵀ * rightEigenframe t = eigenbasisᵀ * eigenbasis := by
  rw [rightEigenframe, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotation t)ᵀ,
    rotation_transpose_mul, Matrix.one_mul]

/-- The Gram matrix of the left eigenframe is the constant `L^{-1} L^{-T}`. -/
theorem leftEigenframe_gram (t : ℝ) :
    (leftEigenframe t)ᵀ * leftEigenframe t = eigenbasisInv * eigenbasisInvᵀ := by
  rw [leftEigenframe, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rotation t)ᵀ, rotation_transpose_mul, Matrix.one_mul]

private theorem hasDerivAt_constMatrix (M : Mat3) (t : ℝ) :
    EntryDerivative (fun _ => M) 0 t :=
  fun i j => by simpa using hasDerivAt_const t (M i j)

theorem rightEigenframe_derivative (t : ℝ) :
    EntryDerivative rightEigenframe (rotation t * rotationGenerator * eigenbasis) t := by
  have h := (rotation_derivative t).mul (hasDerivAt_constMatrix eigenbasis t)
  simp only [Matrix.mul_zero, add_zero] at h
  exact h

theorem leftEigenframe_derivative (t : ℝ) :
    EntryDerivative leftEigenframe (rotation t * rotationGenerator * eigenbasisInvᵀ) t := by
  have h := (rotation_derivative t).mul (hasDerivAt_constMatrix eigenbasisInvᵀ t)
  simp only [Matrix.mul_zero, add_zero] at h
  exact h

theorem rightEigenframeInv_derivative (t : ℝ) :
    EntryDerivative rightEigenframeInv (eigenbasisInv * (rotation t * rotationGenerator)ᵀ) t := by
  have h := (hasDerivAt_constMatrix eigenbasisInv t).mul (rotation_derivative t).transpose
  simp only [Matrix.zero_mul, zero_add] at h
  exact h

theorem leftEigenframeInv_derivative (t : ℝ) :
    EntryDerivative leftEigenframeInv (eigenbasisᵀ * (rotation t * rotationGenerator)ᵀ) t := by
  have h := (hasDerivAt_constMatrix eigenbasisᵀ t).mul (rotation_derivative t).transpose
  simp only [Matrix.zero_mul, zero_add] at h
  exact h

theorem rotation_entry_abs_le (t : ℝ) (i j : Fin 3) : |rotation t i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Real.abs_cos_le_one, Real.abs_sin_le_one]

/-- An entry of `P R Q` with `|R k l| ≤ 1` is bounded by the absolute entries of `P` and `Q`. -/
theorem entry_abs_le_of_unit_entries (P R Q : Mat3) (hR : ∀ k l, |R k l| ≤ 1) (i j : Fin 3) :
    |(P * R * Q) i j| ≤ ∑ l, ∑ k, |P i k| * |Q l j| := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul, Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul, mul_assoc, mul_comm (|R k l|), ← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (hR k l)

/-- A uniform bound for all entries of `P R(t) Q` when every `R(t)` has entries in `[-1, 1]`. -/
theorem uniform_entry_bound (P Q : Mat3) (R : ℝ → Mat3) (hR : ∀ t k l, |R t k l| ≤ 1) :
    ∃ M, ∀ t i j, |(P * R t * Q) i j| ≤ M := by
  refine ⟨∑ i, ∑ j, ∑ l, ∑ k, |P i k| * |Q l j|, fun t i j => ?_⟩
  refine (entry_abs_le_of_unit_entries P (R t) Q (hR t) i j).trans ?_
  have hnn (i j : Fin 3) : 0 ≤ ∑ l, ∑ k, |P i k| * |Q l j| := by positivity
  exact (Finset.single_le_sum (fun j _ => hnn i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ∑ l, ∑ k, |P i k| * |Q l j|)
      (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) (Finset.mem_univ i))

/-- The two eigenframes and their inverses have uniformly bounded derivatives. -/
theorem eigenframes_bounded_derivatives :
    ∃ M, ∀ t i j,
      |(rotation t * rotationGenerator * eigenbasis) i j| ≤ M ∧
      |(rotation t * rotationGenerator * eigenbasisInvᵀ) i j| ≤ M ∧
      |(eigenbasisInv * (rotation t * rotationGenerator)ᵀ) i j| ≤ M ∧
      |(eigenbasisᵀ * (rotation t * rotationGenerator)ᵀ) i j| ≤ M := by
  have hR : ∀ t k l, |rotation t k l| ≤ 1 := rotation_entry_abs_le
  have hRt : ∀ t k l, |(rotation t)ᵀ k l| ≤ 1 := fun t k l => rotation_entry_abs_le t l k
  obtain ⟨M₁, h₁⟩ := uniform_entry_bound 1 (rotationGenerator * eigenbasis) rotation hR
  obtain ⟨M₂, h₂⟩ := uniform_entry_bound 1 (rotationGenerator * eigenbasisInvᵀ) rotation hR
  obtain ⟨M₃, h₃⟩ := uniform_entry_bound (eigenbasisInv * rotationGeneratorᵀ) 1
    (fun t => (rotation t)ᵀ) hRt
  obtain ⟨M₄, h₄⟩ := uniform_entry_bound (eigenbasisᵀ * rotationGeneratorᵀ) 1
    (fun t => (rotation t)ᵀ) hRt
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun t i j => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := h₁ t i j
    rw [Matrix.one_mul, ← Matrix.mul_assoc] at h
    exact h.trans (le_max_left _ _ |>.trans (le_max_left _ _))
  · have h := h₂ t i j
    rw [Matrix.one_mul, ← Matrix.mul_assoc] at h
    exact h.trans (le_max_right _ _ |>.trans (le_max_left _ _))
  · have h := h₃ t i j
    rw [Matrix.mul_one, Matrix.mul_assoc, ← transpose_mul] at h
    exact h.trans (le_max_left _ _ |>.trans (le_max_right _ _))
  · have h := h₄ t i j
    rw [Matrix.mul_one, Matrix.mul_assoc, ← transpose_mul] at h
    exact h.trans (le_max_right _ _ |>.trans (le_max_right _ _))

theorem rightEigenframe_leading (t : ℝ) : rightEigenframe t * dominant = dominant := by
  have h : eigenbasis * dominant = dominant := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [eigenbasis, dominant, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]
  rw [rightEigenframe, Matrix.mul_assoc, h, rotation_dominant]

theorem leftEigenframe_leading (t : ℝ) : leftEigenframe t * dominant = dominant := by
  have h : eigenbasisInvᵀ * dominant = dominant := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [eigenbasisInv, dominant, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two]
  rw [leftEigenframe, Matrix.mul_assoc, h, rotation_dominant]

private theorem unit_multiple {c : ℝ} (h : (c • dominant)ᵀ * (c • dominant) = 1) :
    c = 1 ∨ c = -1 := by
  have h00 : c * c = 1 := by
    simpa [dominant, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 0) 0
  rcases mul_self_eq_one_iff.mp h00 with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The pulled-back leading unit frames of the right eigenframe are `±e₁`: a unit vector on
the leading line `span(T(t) L e₁)` pulls back to `e₁` or `-e₁`. -/
theorem rightEigenframe_pulled_back_leading (t c : ℝ)
    (hunit : (c • (rightEigenframe t * dominant))ᵀ * (c • (rightEigenframe t * dominant)) = 1) :
    rightEigenframeInv t * (c • (rightEigenframe t * dominant)) = dominant ∨
      rightEigenframeInv t * (c • (rightEigenframe t * dominant)) = -dominant := by
  rw [rightEigenframe_leading] at hunit ⊢
  have hinv : rightEigenframeInv t * dominant = dominant := by
    rw [← rightEigenframe_leading t, ← Matrix.mul_assoc, (rightEigenframe_inverse t).2,
      Matrix.one_mul, rightEigenframe_leading]
  rw [Matrix.mul_smul, hinv]
  rcases unit_multiple hunit with rfl | rfl
  · exact Or.inl (one_smul _ _)
  · exact Or.inr (neg_one_smul _ _)

/-- The pulled-back leading unit frames of the left eigenframe are `±e₁`. -/
theorem leftEigenframe_pulled_back_leading (t c : ℝ)
    (hunit : (c • (leftEigenframe t * dominant))ᵀ * (c • (leftEigenframe t * dominant)) = 1) :
    leftEigenframeInv t * (c • (leftEigenframe t * dominant)) = dominant ∨
      leftEigenframeInv t * (c • (leftEigenframe t * dominant)) = -dominant := by
  rw [leftEigenframe_leading] at hunit ⊢
  have hinv : leftEigenframeInv t * dominant = dominant := by
    rw [← leftEigenframe_leading t, ← Matrix.mul_assoc, (leftEigenframe_inverse t).2,
      Matrix.one_mul, leftEigenframe_leading]
  rw [Matrix.mul_smul, hinv]
  rcases unit_multiple hunit with rfl | rfl
  · exact Or.inl (one_smul _ _)
  · exact Or.inr (neg_one_smul _ _)

end LowRankFiltering
