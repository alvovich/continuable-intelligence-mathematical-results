import PauliLayers.Basic

/-! # Denominators: combinations of Pauli operators with coefficients in `Z[√2]/√2^k` -/

set_option autoImplicit false

namespace PauliLayers

open Matrix Complex

/-- The embedding of `ℤ[√2]` into the complex numbers. -/
noncomputable def toC : ℤ√2 →+* ℂ :=
  (Complex.ofRealHom).comp (Zsqrtd.toReal (d := 2) (by norm_num))

/-- The residue modulo `√2`. -/
def res : ℤ√2 →+* ZMod 2 := Zsqrtd.lift ⟨0, by decide⟩

/-- The element `√2` of `ℤ[√2]`. -/
def root : ℤ√2 := ⟨0, 1⟩

/-- The number `√2` as a complex number. -/
noncomputable def r2 : ℂ := (Real.sqrt 2 : ℝ)

theorem r2_sq : r2 * r2 = 2 := by
  rw [r2, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem r2_ne : r2 ≠ 0 := by
  intro h
  have := r2_sq
  rw [h] at this
  norm_num at this

theorem r2_inv_sq : r2⁻¹ * r2⁻¹ = 1 / 2 := by
  rw [← mul_inv, r2_sq, one_div]

theorem toC_root : toC root = r2 := by
  simp [toC, root, r2, Zsqrtd.toReal]

theorem res_root : res root = 0 := by
  simp [res, root]

theorem toC_injective : Function.Injective toC := by
  intro a b h
  have : Zsqrtd.toReal (d := 2) (by norm_num) a = Zsqrtd.toReal (d := 2) (by norm_num) b :=
    Complex.ofReal_injective h
  refine Zsqrtd.toReal_injective (d := 2) (by norm_num) ?_ this
  intro n hn
  have h1 : n ≤ 1 := by nlinarith
  have h2 : -1 ≤ n := by nlinarith
  interval_cases n <;> omega

variable {n : ℕ}

/-- The combination of the Pauli operators with coefficients `c q / √2^k`. -/
noncomputable def vec (k : ℕ) (c : Label n → ℤ√2) : Matrix (Index n) (Index n) ℂ :=
  ∑ q, (r2⁻¹ ^ k * toC (c q)) • pauli q

theorem vec_injective {k : ℕ} {c d : Label n → ℤ√2} (h : vec k c = vec k d) : c = d := by
  have := pauli_coeff_injective h
  funext q
  exact toC_injective (mul_left_cancel₀ (pow_ne_zero k (inv_ne_zero r2_ne)) (congrFun this q))

theorem vec_succ (k : ℕ) (c : Label n → ℤ√2) : vec k c = vec (k + 1) fun q => root * c q := by
  unfold vec
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, toC_root, pow_succ]
  congr 1
  field_simp [r2_ne]

theorem vec_single (q : Label n) : vec 0 (Pi.single q 1) = pauli q := by
  unfold vec
  rw [Finset.sum_eq_single q]
  · simp
  · intro p _ hp
    simp [Pi.single_eq_of_ne hp]
  · simp

/-- The operators with denominator exponent at most `k`. -/
def Lat (n k : ℕ) : Set (Matrix (Index n) (Index n) ℂ) := Set.range (vec (n := n) k)

theorem lat_mono {k l : ℕ} (h : k ≤ l) : Lat n k ⊆ Lat n l := by
  induction l, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ l _ ih =>
    intro X hX
    obtain ⟨c, rfl⟩ := ih hX
    exact ⟨_, (vec_succ l c).symm⟩

/-- A vector with a nonzero residue at exponent `k` has no smaller denominator exponent. -/
theorem not_mem_lat {k l : ℕ} (c : Label n → ℤ√2) {q : Label n} (hq : res (c q) ≠ 0)
    (h : vec k c ∈ Lat n l) : k ≤ l := by
  by_contra hlt
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d, hd⟩ := lat_mono (show l ≤ j by omega) h
  rw [vec_succ] at hd
  have := vec_injective hd
  apply hq
  rw [← this, map_mul, res_root, zero_mul]

/-- Conjugation as a linear map. -/
theorem conj_vec (A : Matrix (Index n) (Index n) ℂ) (k j : ℕ) (e : Label n → Label n → ℤ√2)
    (h : ∀ q, Aᴴ * pauli q * A = vec j (e q)) (c : Label n → ℤ√2) :
    Aᴴ * vec k c * A = vec (k + j) fun r => ∑ q, c q * e q r := by
  unfold vec
  rw [Finset.mul_sum, Finset.sum_mul]
  have h1 : ∀ q, Aᴴ * ((r2⁻¹ ^ k * toC (c q)) • pauli q) * A =
      ∑ r, (r2⁻¹ ^ (k + j) * toC (c q * e q r)) • pauli r := by
    intro q
    rw [Matrix.mul_smul, Matrix.smul_mul, h q, vec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, map_mul, pow_add]
    congr 1
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_smul, map_sum, Finset.mul_sum]

end PauliLayers
