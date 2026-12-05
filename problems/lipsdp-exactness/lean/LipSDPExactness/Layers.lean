import LipSDPExactness.Sanity

set_option autoImplicit false

/-!
# A supersolution of the layer recursion gives a feasible pair

The quadratic form of LipSDP-Neuron telescopes over the layers: one layer inequality with positive
weights `v k` and nonnegative dual vectors `p k`.
-/

namespace LipSDPExactness

open Matrix

variable {ℓ : ℕ} {n : Fin (ℓ + 2) → ℕ}

section Layer

variable {a c : ℕ} {A : Matrix (Fin c) (Fin a) ℝ} {v x : Fin a → ℝ} {u y q : Fin c → ℝ}

/-- One layer. -/
lemma layer_le (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ j, 0 < v j) (hu : ∀ i, 0 < u i)
    (hAv : ∀ i, (A *ᵥ v) i ≤ u i) (hq : ∀ i, 0 ≤ q i) :
    2 * ∑ i, q i / u i * (y i * ((A *ᵥ x) i - y i)) ≤
      ∑ j, (Aᵀ *ᵥ q) j / v j * x j ^ 2 - ∑ i, q i / u i * y i ^ 2 := by
  have key : ∀ i j, 2 * (q i / u i * (y i * (A i j * x j))) ≤
      q i / u i ^ 2 * y i ^ 2 * (A i j * v j) + A i j * q i / v j * x j ^ 2 := by
    intro i j
    have hvj := hv j
    have hui := hu i
    have e : q i / u i ^ 2 * y i ^ 2 * (A i j * v j) + A i j * q i / v j * x j ^ 2 -
        2 * (q i / u i * (y i * (A i j * x j))) =
        A i j * q i / v j * (y i * v j / u i - x j) ^ 2 := by
      field_simp
      ring
    have : 0 ≤ A i j * q i / v j * (y i * v j / u i - x j) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (hA i j) (hq i)) hvj.le) (sq_nonneg _)
    linarith
  have h1 : 2 * ∑ i, q i / u i * (y i * (A *ᵥ x) i) ≤
      ∑ i, q i / u i ^ 2 * y i ^ 2 * (A *ᵥ v) i + ∑ j, (Aᵀ *ᵥ q) j / v j * x j ^ 2 := by
    calc 2 * ∑ i, q i / u i * (y i * (A *ᵥ x) i)
        = ∑ i, ∑ j, 2 * (q i / u i * (y i * (A i j * x j))) := by
          simp only [mulVec, dotProduct, Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, (q i / u i ^ 2 * y i ^ 2 * (A i j * v j) +
            A i j * q i / v j * x j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          congr 1
          · simp only [mulVec, dotProduct, Finset.mul_sum]
          · rw [Finset.sum_comm]
            simp only [mulVec, dotProduct, transpose_apply, Finset.sum_div, Finset.sum_mul]
  have h2 : ∑ i, q i / u i ^ 2 * y i ^ 2 * (A *ᵥ v) i ≤ ∑ i, q i / u i * y i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hui := hu i
    calc q i / u i ^ 2 * y i ^ 2 * (A *ᵥ v) i ≤ q i / u i ^ 2 * y i ^ 2 * u i :=
          mul_le_mul_of_nonneg_left (hAv i)
            (mul_nonneg (div_nonneg (hq i) (sq_nonneg _)) (sq_nonneg _))
      _ = q i / u i * y i ^ 2 := by field_simp
  have h3 : 2 * ∑ i, q i / u i * (y i * ((A *ᵥ x) i - y i)) =
      2 * ∑ i, q i / u i * (y i * (A *ᵥ x) i) - 2 * ∑ i, q i / u i * y i ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- The last layer. -/
lemma last_le (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ j, 0 < v j) :
    ∑ i, (A *ᵥ x) i ^ 2 ≤ ∑ j, (Aᵀ *ᵥ (A *ᵥ v)) j / v j * x j ^ 2 := by
  calc ∑ i, (A *ᵥ x) i ^ 2 ≤ ∑ i, (A *ᵥ v) i * ∑ j, A i j / v j * x j ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
          (r := fun j => A i j * x j) (f := fun j => A i j * v j)
          (g := fun j => A i j / v j * x j ^ 2)
          (fun j _ => mul_nonneg (hA i j) (hv j).le)
          (fun j _ => mul_nonneg (div_nonneg (hA i j) (hv j).le) (sq_nonneg _)) fun j _ => by
            have := (hv j).ne'
            apply le_of_eq
            field_simp
        exact this
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [mulVec, dotProduct, Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [transpose_apply]; ring

end Layer

lemma sum_telescope : ∀ {m : ℕ} (g : Fin (m + 1) → ℝ),
    ∑ k : Fin m, (g k.castSucc - g k.succ) = g 0 - g (Fin.last m)
  | 0, g => by simp
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have := sum_telescope fun k : Fin (m + 1) => g k.castSucc
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero] at this ⊢
    rw [this]
    ring

/-- Positive layer vectors `v`, a supersolution of the recursion of the weights, and the dual
vectors `p` started from the last layer give a feasible pair. -/
theorem feasible_of_supersolution {W : Weights n} (hW : Nonneg W) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (v p : Layers n) (hv : ∀ k i, 0 < v k i) (hp : ∀ k i, 0 ≤ p k i)
    (hvs : ∀ (k : Fin ℓ) i, (W k.castSucc *ᵥ v k.castSucc) i ≤ v k.succ i)
    (hps : ∀ k : Fin ℓ, p k.castSucc = (W k.castSucc)ᵀ *ᵥ p k.succ)
    (hpl : p (Fin.last ℓ) = (W (Fin.last ℓ))ᵀ *ᵥ (W (Fin.last ℓ) *ᵥ v (Fin.last ℓ)))
    (hp0 : ∀ i, p 0 i ≤ ρ * v 0 i) :
    Feasible W ρ fun q => p q.1.succ q.2 / v q.1.succ q.2 := by
  refine (feasible_iff _ _ _).2 ⟨hρ, fun q => div_nonneg (hp _ _) (hv _ _).le, fun x => ?_⟩
  let g : Fin (ℓ + 1) → ℝ := fun k => ∑ i, p k i / v k i * x k i ^ 2
  have h1 : 2 * ∑ k : Fin ℓ, ∑ i, p k.succ i / v k.succ i *
      (x k.succ i * ((W k.castSucc *ᵥ x k.castSucc) i - x k.succ i)) ≤ g 0 - g (Fin.last ℓ) := by
    rw [← sum_telescope, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := layer_le (x := x k.castSucc) (y := x k.succ) (hW k.castSucc) (hv k.castSucc)
      (hv k.succ) (hvs k) (hp k.succ)
    rw [← hps k] at this
    exact this
  have h2 : ∑ i, (W (Fin.last ℓ) *ᵥ x (Fin.last ℓ)) i ^ 2 ≤ g (Fin.last ℓ) := by
    have := last_le (x := x (Fin.last ℓ)) (hW (Fin.last ℓ)) (hv (Fin.last ℓ))
    rw [← hpl] at this
    exact this
  have h3 : g 0 ≤ ρ * ∑ i, x 0 i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (div_le_iff₀ (hv 0 i)).2 (hp0 i)
  have h4 := add_le_add (sub_le_sub_right h1 (ρ * ∑ i, x 0 i ^ 2)) h2
  unfold quadForm
  refine h4.trans ?_
  linarith

end LipSDPExactness
