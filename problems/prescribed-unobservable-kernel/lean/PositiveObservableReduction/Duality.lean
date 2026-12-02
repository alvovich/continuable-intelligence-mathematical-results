import PositiveObservableReduction.Example

/-!
# Replacement systems and duality with the reachable criterion

* For entrywise nonnegative replacements `A', B', C'`, the exact quotient identities hold with the
  same `E, J` when `A'` preserves `N = ker O` and `C'` annihilates `N` (Section 2, last sentence).
* The prescribed-kernel condition is dual to the reachable criterion: the transposed system
  `(Aᵀ, Cᵀ)` has reachable space `im Oᵀ`, and a nonnegative retraction `J_d E_d` onto it gives
  `E = J_dᵀ`, `J = E_dᵀ` with `EJ = I` and `ker E = ker O`; transposing the factors gives the
  converse (last paragraph before the Lean paragraph).
-/

open Matrix
open scoped BigOperators

namespace PositiveObservableReduction

section Replacement

variable {R : Type*} [Field R]
variable {m n i q p : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]

omit [DecidableEq n] in
/-- The quotient identities for a replacement transition preserving `N` and a replacement output
annihilating `N`, with the same fixed factors `E, J`. -/
theorem replacement_intertwining {O : Matrix p n R} {A' : Matrix n n R} {C' : Matrix m n R}
    {E : Matrix q n R} {J : Matrix n q R} (hEJ : E * J = 1)
    (hker : LinearMap.ker E.mulVecLin = LinearMap.ker O.mulVecLin)
    (hA : ∀ x ∈ LinearMap.ker O.mulVecLin, A' *ᵥ x ∈ LinearMap.ker O.mulVecLin)
    (hC : ∀ x ∈ LinearMap.ker O.mulVecLin, C' *ᵥ x = 0) :
    (E * A' * J) * E = E * A' ∧ (C' * J) * E = C' := by
  have hEP : E * (J * E) = E := by rw [← Matrix.mul_assoc, hEJ, Matrix.one_mul]
  have hA' : LinearMap.ker E.mulVecLin ≤ LinearMap.ker (E * A').mulVecLin := by
    intro x hx
    change (E * A') *ᵥ x = 0
    rw [← mulVec_mulVec]
    have hy : A' *ᵥ x ∈ LinearMap.ker E.mulVecLin := by
      rw [hker] at hx ⊢
      exact hA x hx
    exact LinearMap.mem_ker.mp hy
  have hC' : LinearMap.ker E.mulVecLin ≤ LinearMap.ker C'.mulVecLin := by
    intro x hx
    rw [hker] at hx
    exact hC x hx
  exact ⟨by rw [Matrix.mul_assoc]; exact mul_of_ker_le hA' hEP,
         by rw [Matrix.mul_assoc]; exact mul_of_ker_le hC' hEP⟩

/-- The output and Markov-parameter identities of the replacement system. -/
theorem replacement_output {O : Matrix p n R} {A' : Matrix n n R} {B' : Matrix n i R}
    {C' : Matrix m n R} {E : Matrix q n R} {J : Matrix n q R} (hEJ : E * J = 1)
    (hker : LinearMap.ker E.mulVecLin = LinearMap.ker O.mulVecLin)
    (hA : ∀ x ∈ LinearMap.ker O.mulVecLin, A' *ᵥ x ∈ LinearMap.ker O.mulVecLin)
    (hC : ∀ x ∈ LinearMap.ker O.mulVecLin, C' *ᵥ x = 0) (k : ℕ) :
    (C' * J) * (E * A' * J) ^ k * E = C' * A' ^ k ∧
    (C' * J) * (E * A' * J) ^ k * (E * B') = C' * A' ^ k * B' := by
  obtain ⟨hA', hC'⟩ := replacement_intertwining hEJ hker hA hC
  have hp (l : ℕ) : (E * A' * J) ^ l * E = E * A' ^ l := by
    induction l with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ l ih =>
      rw [pow_succ (E * A' * J), Matrix.mul_assoc, hA', ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, ← pow_succ]
  have hy : (C' * J) * (E * A' * J) ^ k * E = C' * A' ^ k := by
    rw [Matrix.mul_assoc, hp, ← Matrix.mul_assoc, hC']
  exact ⟨hy, by rw [← Matrix.mul_assoc, hy]⟩

end Replacement

section Duality

variable {R : Type*} [Field R]
variable {m n q : Type*} [Fintype m] [Fintype n] [Fintype q]

omit [Fintype m] in
/-- The kernel of a matrix is determined by the range of its transpose. -/
theorem mem_ker_iff_orthogonal_range_transpose (M : Matrix q n R) (x : n → R) :
    x ∈ LinearMap.ker M.mulVecLin ↔
      ∀ y ∈ LinearMap.range Mᵀ.mulVecLin, y ⬝ᵥ x = 0 := by
  constructor
  · rintro hx _ ⟨w, rfl⟩
    have hx' : M *ᵥ x = 0 := hx
    change Mᵀ *ᵥ w ⬝ᵥ x = 0
    rw [mulVec_transpose, ← dotProduct_mulVec, hx', dotProduct_zero]
  · intro h
    apply LinearMap.mem_ker.mpr
    change M *ᵥ x = 0
    funext a
    classical
    have := h (Mᵀ *ᵥ Pi.single a 1) ⟨_, rfl⟩
    rwa [mulVec_transpose, ← dotProduct_mulVec, single_dotProduct, one_mul] at this

theorem ker_eq_of_range_transpose_eq {M : Matrix q n R} {O : Matrix m n R}
    (h : LinearMap.range Mᵀ.mulVecLin = LinearMap.range Oᵀ.mulVecLin) :
    LinearMap.ker M.mulVecLin = LinearMap.ker O.mulVecLin := by
  ext x
  rw [mem_ker_iff_orthogonal_range_transpose, mem_ker_iff_orthogonal_range_transpose, h]

/-- An injective matrix has a left inverse. -/
theorem exists_left_inverse [DecidableEq q] {V : Matrix m q R}
    (hV : Function.Injective V.mulVec) : ∃ W : Matrix q m R, W * V = 1 := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective V.mulVecLin
    (LinearMap.ker_eq_bot.mpr hV)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
  exact LinearMap.congr_fun hg x

/-- Under a split, the row spaces of `E` and `O` agree. -/
theorem range_transpose_eq_of_split [DecidableEq q] {O : Matrix m n R}
    {E : Matrix q n R} {J : Matrix n q R} (hEJ : E * J = 1)
    (hker : LinearMap.ker E.mulVecLin = LinearMap.ker O.mulVecLin) :
    LinearMap.range Eᵀ.mulVecLin = LinearMap.range Oᵀ.mulVecLin := by
  have hO := split_observation hEJ hker
  have hinj : Function.Injective (O * J).mulVec := by
    intro x y hxy
    have hOx : O *ᵥ (J *ᵥ (x - y)) = 0 := by
      rw [mulVec_mulVec, mulVec_sub, hxy, sub_self]
    have hz := hker.ge (LinearMap.mem_ker.mpr hOx)
    change E *ᵥ (J *ᵥ (x - y)) = 0 at hz
    rwa [mulVec_mulVec, hEJ, one_mulVec, sub_eq_zero] at hz
  obtain ⟨W, hW⟩ := exists_left_inverse hinj
  have hE : W * O = E := by
    calc W * O = W * (O * J * E) := by rw [hO]
      _ = (W * (O * J)) * E := by rw [Matrix.mul_assoc W (O * J) E]
      _ = E := by rw [hW, Matrix.one_mul]
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    refine ⟨Wᵀ *ᵥ y, ?_⟩
    change Oᵀ *ᵥ (Wᵀ *ᵥ y) = Eᵀ *ᵥ y
    rw [mulVec_mulVec, ← Matrix.transpose_mul, hE]
  · rintro _ ⟨y, rfl⟩
    refine ⟨(O * J)ᵀ *ᵥ y, ?_⟩
    change Eᵀ *ᵥ ((O * J)ᵀ *ᵥ y) = Oᵀ *ᵥ y
    rw [mulVec_mulVec, ← Matrix.transpose_mul, hO]

variable [LinearOrder R] [IsStrictOrderedRing R]

omit [Fintype n] [Fintype q] [IsStrictOrderedRing R] in
theorem nonnegative_transpose {M : Matrix q n R} (hM : Nonnegative M) : Nonnegative Mᵀ :=
  fun i j => hM j i

omit [IsStrictOrderedRing R] in
/-- **Duality with the reachable criterion.** A prescribed-kernel split exists iff there is a
nonnegative retraction `J_d E_d`, with `E_d J_d = I`, onto the row space `im Oᵀ`. -/
theorem positiveSplit_iff_retraction (O : Matrix m n R) :
    PositiveSplit O ↔
      ∃ (Jd : Matrix n (Fin O.rank) R) (Ed : Matrix (Fin O.rank) n R),
        Nonnegative Jd ∧ Nonnegative Ed ∧ Ed * Jd = 1 ∧
          LinearMap.range Jd.mulVecLin = LinearMap.range Oᵀ.mulVecLin := by
  constructor
  · rintro ⟨E, J, hE, hJ, hEJ, hker⟩
    refine ⟨Eᵀ, Jᵀ, nonnegative_transpose hE, nonnegative_transpose hJ, ?_,
      range_transpose_eq_of_split hEJ hker⟩
    rw [← Matrix.transpose_mul, hEJ, Matrix.transpose_one]
  · rintro ⟨Jd, Ed, hJd, hEd, hEJ, hrange⟩
    refine ⟨Jdᵀ, Edᵀ, nonnegative_transpose hJd, nonnegative_transpose hEd, ?_, ?_⟩
    · rw [← Matrix.transpose_mul, hEJ, Matrix.transpose_one]
    · apply ker_eq_of_range_transpose_eq
      rwa [Matrix.transpose_transpose]

end Duality

section Reachable

variable {R : Type*} [Field R]
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The reachable space of a pair `(A, B)`: the span of all `A^k B u`. -/
def reachableSpace {i : Type*} [Fintype i] (A : Matrix n n R) (B : Matrix n i R) :
    Submodule R (n → R) :=
  Submodule.span R {v | ∃ (k : ℕ) (u : i → R), v = (A ^ k * B) *ᵥ u}

theorem transpose_observability_mulVec (A : Matrix n n R) (C : Matrix m n R)
    (v : Fin (Fintype.card n) × m → R) :
    (observability A C)ᵀ *ᵥ v = ∑ k : Fin (Fintype.card n), (C * A ^ k.val)ᵀ *ᵥ
      (fun a => v (k, a)) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, observability, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_apply]

/-- Every `(C A^k)ᵀ u` lies in the row space of the observability matrix (Cayley--Hamilton). -/
theorem transpose_power_mem_range (A : Matrix n n R) (C : Matrix m n R) (k : ℕ) (u : m → R) :
    (C * A ^ k)ᵀ *ᵥ u ∈ LinearMap.range (observability A C)ᵀ.mulVecLin := by
  classical
  induction k using Nat.strong_induction_on generalizing u with
  | h k ih =>
    by_cases hk : k < Fintype.card n
    · refine ⟨fun a => if a.1 = ⟨k, hk⟩ then u a.2 else 0, ?_⟩
      change (observability A C)ᵀ *ᵥ _ = _
      rw [transpose_observability_mulVec, Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb
        have : (fun a => if (b, a).1 = (⟨k, hk⟩ : Fin (Fintype.card n)) then u a else 0) = 0 := by
          funext a
          simp [hb]
        rw [this, mulVec_zero]
      · simp
    · have hk' : k = k - Fintype.card n + Fintype.card n := by omega
      have hpow : C * A ^ k = -∑ j ∈ Finset.range (Fintype.card n),
          A.charpoly.coeff j • (C * A ^ (k - Fintype.card n + j)) := by
        conv_lhs => rw [hk', pow_add, top_power_eq_sum A]
        simp only [Matrix.mul_neg, Matrix.mul_sum, Matrix.mul_smul, ← pow_add]
      rw [hpow, Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.transpose_sum, Matrix.sum_mulVec]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
      rw [Matrix.transpose_smul, Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (ih _ (by have := Finset.mem_range.mp hj; omega) u)

/-- The transposed system `(Aᵀ, Cᵀ)` has reachable space `im Oᵀ`. -/
theorem reachableSpace_transpose (A : Matrix n n R) (C : Matrix m n R) :
    reachableSpace Aᵀ Cᵀ = LinearMap.range (observability A C)ᵀ.mulVecLin := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨k, u, rfl⟩
    have h := transpose_power_mem_range A C k u
    rwa [Matrix.transpose_mul, Matrix.transpose_pow] at h
  · rintro _ ⟨v, rfl⟩
    change (observability A C)ᵀ *ᵥ v ∈ _
    rw [transpose_observability_mulVec]
    refine Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨k.val, fun a => v (k, a), ?_⟩
    rw [Matrix.transpose_mul, Matrix.transpose_pow]

end Reachable

end PositiveObservableReduction
