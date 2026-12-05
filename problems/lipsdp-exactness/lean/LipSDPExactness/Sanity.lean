import LipSDPExactness.Statement

set_option autoImplicit false

/-!
# Checks of the definitions

* `feasible_iff`: feasibility, stated with the block matrix of the source, is an inequality for a
  quadratic form of the layer vectors.
* `matM_one_hidden`: for one hidden layer `M(ρ, T)` is the matrix of Theorem 1, (10).
* `feasible_lipschitz`: a feasible pair certifies a Lipschitz bound (Theorem 2 of the source for
  ReLU).
* `width_one`: one hidden layer of width one.
* `not_attained`: nonnegative weights for which the infimum is not a minimum.
* `signPair_gap`: balanced weights and biases with Lipschitz constant below the optimal value.
* `exists_nonneg`, `exists_balanced`, `statement_witness`: objects of the classes of weights.
-/

namespace LipSDPExactness

open Matrix
open scoped NNReal Matrix.Norms.L2Operator

variable {ℓ : ℕ} {n : Fin (ℓ + 2) → ℕ}

/-! ## The quadratic form -/

/-- Layer vectors `(x 0, …, x ℓ)`. -/
abbrev Layers (n : Fin (ℓ + 2) → ℕ) : Type := ∀ k : Fin (ℓ + 1), Fin (n k.castSucc) → ℝ

/-- The quadratic form of `M(ρ, diag t)`, with slopes in `[0, 1]`, on layer vectors. -/
def quadForm (W : Weights n) (ρ : ℝ) (t : Neuron n → ℝ) (x : Layers n) : ℝ :=
  2 * ∑ k : Fin ℓ, ∑ i, t ⟨k, i⟩ * (x k.succ i * ((W k.castSucc *ᵥ x k.castSucc) i - x k.succ i)) -
    ρ * ∑ i, x 0 i ^ 2 + ∑ i, (W (Fin.last ℓ) *ᵥ x (Fin.last ℓ)) i ^ 2

/-- Concatenation of layer vectors. -/
def concat (x : Layers n) : Coord n → ℝ := fun p => x p.1 p.2

lemma blockRow_mulVec (k : Fin (ℓ + 1)) (x : Layers n) : blockRow n k *ᵥ concat x = x k := by
  ext i
  simp [blockRow, mulVec, dotProduct, concat, Matrix.one_apply]

lemma matB_mulVec (x : Layers n) : matB n *ᵥ concat x = fun p => x p.1.succ p.2 := by
  ext p
  simp [matB, mulVec, dotProduct, concat, Matrix.one_apply]

lemma matA_mulVec (W : Weights n) (x : Layers n) :
    matA W *ᵥ concat x = fun p => (W p.1.castSucc *ᵥ x p.1.castSucc) p.2 := by
  have h : (1 : Matrix (Coord n) (Coord n) ℝ).submatrix
      (fun p : Σ k : Fin ℓ, Fin (n k.castSucc.castSucc) => ⟨p.1.castSucc, p.2⟩) id *ᵥ concat x =
      fun p => x p.1.castSucc p.2 := by
    ext p
    simp [mulVec, dotProduct, concat, Matrix.one_apply]
  rw [matA, ← mulVec_mulVec, h]
  ext ⟨k, i⟩
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp [blockDiagonal'_apply]
  · intro j _ hj
    simp [blockDiagonal'_apply, hj.symm]
  · simp

lemma matC_mulVec (W : Weights n) (x : Layers n) :
    matC W *ᵥ concat x = W (Fin.last ℓ) *ᵥ x (Fin.last ℓ) := by
  rw [matC, ← mulVec_mulVec, blockRow_mulVec]

lemma dotProduct_gram {m k : Type*} [Fintype m] [Fintype k] (Q : Matrix m k ℝ) (v : k → ℝ) :
    v ⬝ᵥ (Qᵀ * Q) *ᵥ v = ∑ i, (Q *ᵥ v) i ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- The quadratic form of the block matrix of the source. -/
theorem dotProduct_matM (W : Weights n) (ρ : ℝ) (t : Neuron n → ℝ) (x : Layers n) :
    concat x ⬝ᵥ matM 0 1 W ρ t *ᵥ concat x = quadForm W ρ t x := by
  have h1 : concat x ⬝ᵥ ((fromRows (matA W) (matB n))ᵀ *
      fromBlocks (-(2 * 0 * 1 : ℝ) • diagonal t) ((0 + 1 : ℝ) • diagonal t)
        ((0 + 1 : ℝ) • diagonal t) (-(2 : ℝ) • diagonal t) *
      fromRows (matA W) (matB n)) *ᵥ concat x =
      2 * ∑ k : Fin ℓ, ∑ i,
        t ⟨k, i⟩ * (x k.succ i * ((W k.castSucc *ᵥ x k.castSucc) i - x k.succ i)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, fromRows_mulVec,
      fromBlocks_mulVec, matA_mulVec, matB_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      smul_mulVec, Pi.smul_apply, mulVec_diagonal, Sum.elim_comp_inl, Sum.elim_comp_inr,
      smul_eq_mul, Fintype.sum_sigma, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    change Fin (n k.castSucc.succ) at i
    ring
  rw [matM, add_mulVec, dotProduct_add, h1, add_mulVec, dotProduct_add, smul_mulVec,
    dotProduct_smul, dotProduct_gram, dotProduct_gram, blockRow_mulVec, matC_mulVec, quadForm]
  have e : ∀ a b c : ℝ, a + (-ρ * b + c) = a - ρ * b + c := fun a b c => by ring
  exact e _ _ _

lemma isHermitian_matM (W : Weights n) (ρ : ℝ) (t : Neuron n → ℝ) :
    (matM 0 1 W ρ t).IsHermitian := by
  have h : (fromBlocks (-(2 * 0 * 1 : ℝ) • diagonal t) ((0 + 1 : ℝ) • diagonal t)
      ((0 + 1 : ℝ) • diagonal t) (-(2 : ℝ) • diagonal t)).IsHermitian :=
    IsHermitian.fromBlocks (by simp [IsHermitian]) (by simp) (by simp [IsHermitian])
  simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h ⊢
  simp only [matM, transpose_add, transpose_mul, transpose_transpose, transpose_smul, h,
    Matrix.mul_assoc]

/-- Feasibility for LipSDP-Neuron as an inequality for a quadratic form of layer vectors. -/
theorem feasible_iff (W : Weights n) (ρ : ℝ) (t : Neuron n → ℝ) :
    Feasible W ρ t ↔ 0 ≤ ρ ∧ (∀ p, 0 ≤ t p) ∧ ∀ x : Layers n, quadForm W ρ t x ≤ 0 := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h x => ?_, fun h => ?_⟩
  · have := h.dotProduct_mulVec_nonneg (concat x)
    rw [neg_mulVec, dotProduct_neg, star_trivial, dotProduct_matM] at this
    linarith
  · refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_matM W ρ t).neg fun v => ?_
    have hv : v = concat fun k i => v ⟨k, i⟩ := rfl
    rw [neg_mulVec, dotProduct_neg, star_trivial, hv, dotProduct_matM]
    linarith [h fun k i => v ⟨k, i⟩]

/-! ## One hidden layer: the matrix of Theorem 1 -/

lemma matA_apply_same (W : Weights n) (k : Fin ℓ) (i : Fin (n k.castSucc.succ))
    (c : Fin (n k.castSucc.castSucc)) :
    matA W ⟨k, i⟩ ⟨k.castSucc, c⟩ = W k.castSucc i c := by
  have h := congrFun (matA_mulVec W fun j d =>
    (Pi.single (⟨k.castSucc, c⟩ : Coord n) (1 : ℝ) : Coord n → ℝ) ⟨j, d⟩) ⟨k, i⟩
  have h1 : (fun d => (Pi.single (⟨k.castSucc, c⟩ : Coord n) (1 : ℝ) : Coord n → ℝ)
      ⟨k.castSucc, d⟩) = Pi.single c 1 := by
    ext d
    simp [Pi.single_apply]
  change (matA W *ᵥ Pi.single (⟨k.castSucc, c⟩ : Coord n) (1 : ℝ)) ⟨k, i⟩ =
    (W k.castSucc *ᵥ fun d => (Pi.single (⟨k.castSucc, c⟩ : Coord n) (1 : ℝ) : Coord n → ℝ)
      ⟨k.castSucc, d⟩) i at h
  rw [h1, mulVec_single_one, mulVec_single_one] at h
  exact h

lemma matA_apply_ne (W : Weights n) (k : Fin ℓ) (i : Fin (n k.castSucc.succ)) (j : Fin (ℓ + 1))
    (c : Fin (n j.castSucc)) (hj : j ≠ k.castSucc) : matA W ⟨k, i⟩ ⟨j, c⟩ = 0 := by
  have h := congrFun (matA_mulVec W fun l d =>
    (Pi.single (⟨j, c⟩ : Coord n) (1 : ℝ) : Coord n → ℝ) ⟨l, d⟩) ⟨k, i⟩
  have h1 : (fun d => (Pi.single (⟨j, c⟩ : Coord n) (1 : ℝ) : Coord n → ℝ)
      ⟨k.castSucc, d⟩) = 0 := by
    ext d
    simp [hj.symm]
  change (matA W *ᵥ Pi.single (⟨j, c⟩ : Coord n) (1 : ℝ)) ⟨k, i⟩ =
    (W k.castSucc *ᵥ fun d => (Pi.single (⟨j, c⟩ : Coord n) (1 : ℝ) : Coord n → ℝ)
      ⟨k.castSucc, d⟩) i at h
  rw [h1, mulVec_single_one, mulVec_zero] at h
  exact h

section OneHiddenLayer

variable {n : Fin 3 → ℕ}

/-- The two blocks of coordinates `(x 0, x 1)`. -/
def oneHiddenCoord (n : Fin 3 → ℕ) : Fin (n 0) ⊕ Fin (n 1) → Coord (ℓ := 1) n :=
  Sum.elim (fun i => ⟨0, i⟩) (fun i => ⟨1, i⟩)

lemma oneHidden_matA (W : Weights (ℓ := 1) n) :
    (matA W).submatrix (fun i : Fin (n 1) => ⟨0, i⟩) (oneHiddenCoord n) =
      fromCols (W 0) (0 : Matrix (Fin (n 1)) (Fin (n 1)) ℝ) := by
  ext i (j | j)
  · exact matA_apply_same W 0 i j
  · exact matA_apply_ne W 0 i 1 j (by decide)

lemma oneHidden_matB :
    (matB (ℓ := 1) n).submatrix (fun i : Fin (n 1) => ⟨0, i⟩) (oneHiddenCoord n) =
      fromCols (0 : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) 1 := by
  ext i (j | j)
  · simp [matB, oneHiddenCoord]
  · by_cases h : i = j
    · subst h; exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
    · simp [matB, oneHiddenCoord, h]

lemma oneHidden_row_zero :
    (blockRow (ℓ := 1) n 0).submatrix id (oneHiddenCoord n) =
      fromCols (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) 0 := by
  ext i (j | j)
  · by_cases h : i = j
    · subst h; exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
    · simp [blockRow, oneHiddenCoord, h]
  · simp [blockRow, oneHiddenCoord]

lemma oneHidden_row_one :
    (blockRow (ℓ := 1) n 1).submatrix id (oneHiddenCoord n) =
      fromCols (0 : Matrix (Fin (n 1)) (Fin (n 0)) ℝ) 1 := by
  ext i (j | j)
  · simp [blockRow, oneHiddenCoord]
  · by_cases h : i = j
    · subst h; exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
    · simp [blockRow, oneHiddenCoord, h]

lemma oneHidden_matC (W : Weights (ℓ := 1) n) :
    (matC W).submatrix id (oneHiddenCoord n) =
      fromCols (0 : Matrix (Fin (n 2)) (Fin (n 0)) ℝ) (W 1) := by
  have h : (matC W).submatrix id (oneHiddenCoord n) =
      (W 1 : Matrix (Fin (n 2)) (Fin (n 1)) ℝ) *
        (blockRow (ℓ := 1) n 1).submatrix id (oneHiddenCoord n) := rfl
  rw [h, oneHidden_row_one, mul_fromCols, Matrix.mul_zero, Matrix.mul_one]

/-- Hidden neurons of a network with one hidden layer. -/
def oneHiddenNeuron (n : Fin 3 → ℕ) : Fin (n 1) ≃ Neuron (ℓ := 1) n :=
  (Equiv.uniqueSigma fun k : Fin 1 => Fin (n k.castSucc.succ)).symm

/-- For one hidden layer `M(ρ, T)` is the matrix of Theorem 1, (10), of the source. -/
theorem matM_one_hidden (α β : ℝ) (W : Weights (ℓ := 1) n) (ρ : ℝ) (t : Neuron (ℓ := 1) n → ℝ) :
    let W0 : Matrix (Fin (n 1)) (Fin (n 0)) ℝ := W 0
    let W1 : Matrix (Fin (n 2)) (Fin (n 1)) ℝ := W 1
    let T : Matrix (Fin (n 1)) (Fin (n 1)) ℝ := diagonal fun i => t ⟨0, i⟩
    (matM α β W ρ t).submatrix (oneHiddenCoord n) (oneHiddenCoord n) =
      fromBlocks (-(2 * α * β) • (W0ᵀ * T * W0) - ρ • 1) ((α + β) • (W0ᵀ * T))
        ((α + β) • (T * W0)) (-(2 : ℝ) • T + W1ᵀ * W1) := by
  intro W0 W1 T
  set e := oneHiddenCoord n
  set g : Fin (n 1) ⊕ Fin (n 1) ≃ Neuron (ℓ := 1) n ⊕ Neuron (ℓ := 1) n :=
    Equiv.sumCongr (oneHiddenNeuron n) (oneHiddenNeuron n)
  have key : ∀ (X : Matrix (Neuron (ℓ := 1) n ⊕ Neuron (ℓ := 1) n) (Coord (ℓ := 1) n) ℝ)
      (N : Matrix (Neuron (ℓ := 1) n ⊕ Neuron (ℓ := 1) n)
        (Neuron (ℓ := 1) n ⊕ Neuron (ℓ := 1) n) ℝ),
      (Xᵀ * N * X).submatrix e e = (X.submatrix g e)ᵀ * N.submatrix g g * X.submatrix g e := by
    intro X N
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  have hX : (fromRows (matA W) (matB (ℓ := 1) n)).submatrix g e = fromBlocks W0 0 0 1 := by
    rw [← fromRows_fromCols_eq_fromBlocks, ← oneHidden_matB]
    change _ = fromRows (fromCols (W 0) (0 : Matrix (Fin (n 1)) (Fin (n 1)) ℝ)) _
    rw [← oneHidden_matA]
    ext (i | i) j <;> rfl
  have hT : (diagonal t).submatrix (oneHiddenNeuron n) (oneHiddenNeuron n) = T :=
    submatrix_diagonal_equiv _ _
  have hN : (fromBlocks (-(2 * α * β) • diagonal t) ((α + β) • diagonal t)
      ((α + β) • diagonal t) (-(2 : ℝ) • diagonal t)).submatrix g g =
      fromBlocks (-(2 * α * β) • T) ((α + β) • T) ((α + β) • T) (-(2 : ℝ) • T) := by
    rw [← hT]
    ext (i | i) (j | j) <;> rfl
  have hR : ∀ {m : Type} [Fintype m] (X : Matrix m (Coord (ℓ := 1) n) ℝ),
      (Xᵀ * X).submatrix e e = (X.submatrix id e)ᵀ * X.submatrix id e := fun X => rfl
  have hS : ∀ Y Z U : Matrix (Coord (ℓ := 1) n) (Coord (ℓ := 1) n) ℝ,
      (Y + (-ρ • Z + U)).submatrix e e =
        Y.submatrix e e + (-ρ • Z.submatrix e e + U.submatrix e e) := fun _ _ _ => rfl
  rw [matM, hS, key, hX, hN, hR, hR, oneHidden_row_zero, oneHidden_matC]
  let J : Matrix (Fin (n 0)) (Fin (n 0) ⊕ Fin (n 1)) ℝ :=
    fromCols (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ) (0 : Matrix (Fin (n 0)) (Fin (n 1)) ℝ)
  change _ + (-ρ • (Jᵀ * J) + (fromCols 0 W1)ᵀ * fromCols 0 W1) = _
  simp only [J]
  rw [transpose_fromCols, fromRows_mul_fromCols, transpose_fromCols, fromRows_mul_fromCols,
    fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul,
    fromBlocks_add, fromBlocks_add]
  simp [sub_eq_add_neg]

end OneHiddenLayer

/-! ## A feasible pair certifies a Lipschitz bound -/

lemma relu_increment (a c : ℝ) : 0 ≤ (max a 0 - max c 0) * ((a - c) - (max a 0 - max c 0)) := by
  rcases max_cases a 0 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases max_cases c 0 with ⟨k, k'⟩ | ⟨k, k'⟩ <;>
    rw [h, k] <;> nlinarith

lemma activation_succ (W : Weights n) (b : Biases n) (x : Fin (n 0) → ℝ) (k : Fin ℓ) :
    activation W b x k.succ =
      relu (W k.castSucc *ᵥ activation W b x k.castSucc + b k.castSucc) := rfl

/-- Theorem 2 of the source for the ReLU: every feasible pair certifies a Lipschitz bound, for all
weights and all biases. -/
theorem feasible_lipschitz {W : Weights n} {ρ : ℝ} {t : Neuron n → ℝ} (h : Feasible W ρ t)
    (b : Biases n) : LipschitzWith (√ρ).toNNReal (network W b) := by
  obtain ⟨hρ, ht, hq⟩ := (feasible_iff W ρ t).1 h
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
  have hd := hq fun k => activation W b x.ofLp k - activation W b y.ofLp k
  have hs : 0 ≤ ∑ k : Fin ℓ, ∑ i, t ⟨k, i⟩ *
      ((activation W b x.ofLp k.succ - activation W b y.ofLp k.succ) i *
        ((W k.castSucc *ᵥ (activation W b x.ofLp k.castSucc - activation W b y.ofLp k.castSucc)) i -
          (activation W b x.ofLp k.succ - activation W b y.ofLp k.succ) i)) := by
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => mul_nonneg (ht _) ?_
    have := relu_increment ((W k.castSucc *ᵥ activation W b x.ofLp k.castSucc) i + b k.castSucc i)
      ((W k.castSucc *ᵥ activation W b y.ofLp k.castSucc) i + b k.castSucc i)
    rw [mulVec_sub, activation_succ, activation_succ]
    simp only [relu, Pi.sub_apply, Pi.add_apply]
    simpa only [add_sub_add_right_eq_sub] using this
  have h0 : ∑ i, (activation W b x.ofLp 0 - activation W b y.ofLp 0) i ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have h1 : ∑ i, (W (Fin.last ℓ) *ᵥ (activation W b x.ofLp (Fin.last ℓ) -
      activation W b y.ofLp (Fin.last ℓ))) i ^ 2 = ‖network W b x - network W b y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mulVec_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [network]
  unfold quadForm at hd
  have hle : ‖network W b x - network W b y‖ ^ 2 ≤ ρ * ‖x - y‖ ^ 2 := by
    rw [← h1, ← h0]
    linarith
  calc ‖network W b x - network W b y‖ ≤ √(ρ * ‖x - y‖ ^ 2) := Real.le_sqrt_of_sq_le hle
    _ = √ρ * ‖x - y‖ := by rw [Real.sqrt_mul hρ, Real.sqrt_sq (norm_nonneg _)]

/-! ## One hidden layer of width one -/

/-- Widths `1, 1, 1`: for all weights, of any signs, the least certified bound is the modulus of
the product, and it is attained. -/
theorem width_one (W : Weights (ℓ := 1) fun _ => 1) :
    IsLeast (certifiedBounds W) |W 1 0 0 * W 0 0 0| := by
  have form : ∀ (ρ : ℝ) (t : Neuron (ℓ := 1) (fun _ => 1) → ℝ)
      (x : Layers (ℓ := 1) fun _ => 1), quadForm W ρ t x =
      2 * (t ⟨0, 0⟩ * (x 1 0 * (W 0 0 0 * x 0 0 - x 1 0))) - ρ * x 0 0 ^ 2 +
        (W 1 0 0 * x 1 0) ^ 2 := by
    intro ρ t x
    simp [quadForm, mulVec, dotProduct]
  constructor
  · refine ⟨(W 1 0 0 * W 0 0 0) ^ 2, fun _ => W 1 0 0 ^ 2, (feasible_iff _ _ _).2
      ⟨sq_nonneg _, fun _ => sq_nonneg _, fun x => ?_⟩, (Real.sqrt_sq_eq_abs _).symm⟩
    rw [form]
    nlinarith [sq_nonneg (W 1 0 0 * (x 1 0 - W 0 0 0 * x 0 0))]
  · rintro L ⟨ρ, t, h, rfl⟩
    have h1 := ((feasible_iff _ _ _).1 h).2.2 fun k _ => if k = 0 then 1 else W 0 0 0
    rw [form] at h1
    refine Real.abs_le_sqrt ?_
    simp at h1
    nlinarith

/-! ## The infimum need not be attained -/

/-- Widths `1, 2, 1`; the second hidden neuron has no incoming weight: `W 0 = (1, 0)ᵀ` and
`W 1 = (1, 1)`. The network is `f x = relu (x + b₁) + relu b₂ + b₃`. -/
def deadNeuron : Weights (ℓ := 1) ![1, 2, 1] :=
  fun k => Matrix.of fun i _ => if k = 0 then (if (i : ℕ) = 0 then 1 else 0) else 1

lemma deadNeuron_nonneg : Nonneg deadNeuron := by
  intro k i j
  simp only [deadNeuron, of_apply]
  split_ifs <;> norm_num

lemma deadNeuron_product :
    product deadNeuron = (diagonal fun _ => 1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := deadNeuron 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := deadNeuron 1
  have h : product deadNeuron = B * (A * (1 : Matrix (Fin 1) (Fin 1) ℝ)) := rfl
  rw [h, Matrix.mul_one]
  ext i j
  change ∑ c : Fin 2, (1 : ℝ) * (if (c : ℕ) = 0 then 1 else 0) = _
  rw [Subsingleton.elim i j]
  simp

lemma deadNeuron_norm : ‖product deadNeuron‖ = 1 := by
  rw [deadNeuron_product]
  exact (l2_opNorm_diagonal (𝕜 := ℝ) (fun _ : Fin 1 => (1 : ℝ))).trans (by simp)

/-- Nonnegative weights for which the optimal value, which is `1` by the statement, is not
attained by any feasible pair. -/
theorem not_attained : ‖product deadNeuron‖ ∉ certifiedBounds deadNeuron := by
  rw [deadNeuron_norm]
  rintro ⟨ρ, t, h, hρ⟩
  obtain ⟨h0, ht, hq⟩ := (feasible_iff _ _ _).1 h
  have hρ1 : ρ = 1 := by
    have := Real.sq_sqrt h0
    rw [← hρ] at this
    linarith
  have ht1 : 0 ≤ t ⟨0, (1 : Fin 2)⟩ := ht _
  set d : ℝ := 1 / (1 + t ⟨0, (1 : Fin 2)⟩) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d * (1 + t ⟨0, (1 : Fin 2)⟩) = 1 := by
    rw [hd]; field_simp
  let x : Layers (ℓ := 1) ![1, 2, 1] :=
    fun k i => if k = 0 then 1 else if (i : ℕ) = 0 then 1 else d
  have h1 : deadNeuron (Fin.castSucc 0) *ᵥ x (Fin.castSucc 0) =
      (fun i => if (i : ℕ) = 0 then 1 else 0 : Fin 2 → ℝ) := by
    ext i
    change ∑ c : Fin 1, (if (i : ℕ) = 0 then 1 else 0 : ℝ) * 1 = _
    simp
  have h2 : deadNeuron (Fin.last 1) *ᵥ x (Fin.last 1) = (fun _ => 1 + d : Fin 1 → ℝ) := by
    ext i
    change ∑ c : Fin 2, (1 : ℝ) * (if (c : ℕ) = 0 then 1 else d) = _
    simp
  have form : quadForm deadNeuron ρ t x =
      2 * (t ⟨0, (0 : Fin 2)⟩ * (1 * (1 - 1)) + t ⟨0, (1 : Fin 2)⟩ * (d * (0 - d))) - ρ * 1 +
        (1 + d) ^ 2 := by
    unfold quadForm
    rw [h2]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
    rw [h1]
    change 2 * ∑ i : Fin 2, t ⟨0, i⟩ * ((if (i : ℕ) = 0 then 1 else d) *
      ((if (i : ℕ) = 0 then 1 else 0) - (if (i : ℕ) = 0 then 1 else d))) -
      ρ * ∑ _i : Fin 1, (1 : ℝ) ^ 2 + ∑ _i : Fin 1, (1 + d) ^ 2 = _
    simp
  have hx := hq x
  rw [form, hρ1] at hx
  nlinarith

/-! ## With balanced signs the Lipschitz constant depends on the biases -/

/-- Widths `1, 2, 1`, `W 0 = (1, -1)ᵀ`, `W 1 = (1, -1)`: without biases the network is
`f x = relu x - relu (-x) = x`, while the product of the weights is `2`. -/
def signPair : Weights (ℓ := 1) ![1, 2, 1] :=
  fun k => Matrix.of fun i j => if k = 0 then (if (i : ℕ) = 0 then 1 else -1)
    else (if (j : ℕ) = 0 then 1 else -1)

lemma signPair_balanced : Balanced signPair := by
  refine ⟨fun k i => if k = 1 ∧ (i : ℕ) = 1 then -1 else 1, fun k i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp
  · refine Fin.forall_fin_two.2 ⟨fun i j => ?_, fun i j => ?_⟩
    · change 0 ≤ (if (1 : Fin 3) = 1 ∧ (i : ℕ) = 1 then (-1 : ℝ) else 1) *
        (if (i : ℕ) = 0 then 1 else -1) * (if (0 : Fin 3) = 1 ∧ (j : ℕ) = 1 then (-1 : ℝ) else 1)
      have hi : (i : ℕ) < 2 := i.isLt
      by_cases h : (i : ℕ) = 0
      · simp [h]
      · have : (i : ℕ) = 1 := by omega
        simp [this]
    · change 0 ≤ (if (2 : Fin 3) = 1 ∧ (i : ℕ) = 1 then (-1 : ℝ) else 1) *
        (if (j : ℕ) = 0 then 1 else -1) * (if (1 : Fin 3) = 1 ∧ (j : ℕ) = 1 then (-1 : ℝ) else 1)
      have hj : (j : ℕ) < 2 := j.isLt
      by_cases h : (j : ℕ) = 0
      · simp [h]
      · have : (j : ℕ) = 1 := by omega
        simp [this]

/-- For balanced weights and zero biases the Lipschitz constant can be below the optimal value. -/
theorem signPair_gap : ‖product signPair‖ = 2 ∧ LipschitzWith 1 (network signPair fun _ => 0) := by
  constructor
  · let A : Matrix (Fin 2) (Fin 1) ℝ := signPair 0
    let B : Matrix (Fin 1) (Fin 2) ℝ := signPair 1
    have h : product signPair = B * (A * (1 : Matrix (Fin 1) (Fin 1) ℝ)) := rfl
    have hp : product signPair = (diagonal fun _ => 2 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [h, Matrix.mul_one]
      ext i j
      change ∑ c : Fin 2, (if (c : ℕ) = 0 then (1 : ℝ) else -1) *
        (if (c : ℕ) = 0 then 1 else -1) = _
      rw [Subsingleton.elim i j]
      norm_num [Fin.sum_univ_two]
    rw [hp]
    exact (l2_opNorm_diagonal (𝕜 := ℝ) (fun _ : Fin 1 => (2 : ℝ))).trans (by simp)
  · have hf : ∀ x : EuclideanSpace ℝ (Fin 1), network signPair (fun _ => 0) x = x := by
      intro x
      ext i
      change Fin 1 at i
      change (∑ c : Fin 2, (if (c : ℕ) = 0 then (1 : ℝ) else -1) *
        max ((∑ d : Fin 1, (if (c : ℕ) = 0 then (1 : ℝ) else -1) * x.ofLp d) + 0) 0) + 0 =
          x.ofLp i
      rw [Subsingleton.elim i 0]
      simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero]
      rcases le_total 0 (x.ofLp 0) with hx | hx <;> simp [hx]
    have hid : network signPair (fun _ => 0) = fun x => x := funext hf
    rw [hid]
    exact LipschitzWith.id

/-! ## Objects of the classes -/

lemma Nonneg.balanced {W : Weights n} (h : Nonneg W) : Balanced W :=
  ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, fun k i j => by simpa using h k i j⟩

/-- Every depth and every width carries nonnegative weights, with no zero row if no width is
zero. -/
theorem exists_nonneg (n : Fin (ℓ + 2) → ℕ) (hn : ∀ k, 0 < n k) :
    ∃ W : Weights n, Nonneg W ∧ NoZeroRow W :=
  ⟨fun _ => Matrix.of fun _ _ => 1, fun _ _ _ => zero_le_one,
    fun _ _ => ⟨⟨0, hn _⟩, one_ne_zero⟩⟩

/-- Every choice of signs occurs, with entries of both signs. -/
theorem exists_balanced (s : ∀ k : Fin (ℓ + 2), Fin (n k) → ℝ)
    (hs : ∀ k i, s k i = 1 ∨ s k i = -1) :
    ∃ W : Weights n, Balanced W ∧ ∀ k i j, W k i j = s k.succ i * s k.castSucc j := by
  refine ⟨fun k => Matrix.of fun i j => s k.succ i * s k.castSucc j, ⟨s, hs, fun k i j => ?_⟩,
    fun _ _ _ => rfl⟩
  simp only [of_apply]
  have : s k.succ i * (s k.succ i * s k.castSucc j) * s k.castSucc j =
      s k.succ i ^ 2 * s k.castSucc j ^ 2 := by ring
  rw [this]
  positivity

/-- The hypotheses of the statement are satisfiable, all of them by one object: one hidden layer,
widths one, positive weights. -/
theorem statement_witness :
    ∃ (ℓ : ℕ) (n : Fin (ℓ + 2) → ℕ) (W : Weights n) (_ : Balanced W),
      (∃ _ : Biases n, True) ∧ (∃ (_ : Nonneg W) (_ : Biases n), True) ∧
        ∃ _ : NoZeroRow W, True := by
  obtain ⟨W, hW, hz⟩ := exists_nonneg (ℓ := 1) (fun _ => 1) fun _ => one_pos
  exact ⟨1, _, W, hW.balanced, ⟨fun _ _ => 0, trivial⟩, ⟨hW, fun _ _ => 0, trivial⟩, hz, trivial⟩

end LipSDPExactness
