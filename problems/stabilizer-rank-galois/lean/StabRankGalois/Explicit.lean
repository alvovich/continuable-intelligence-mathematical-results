import StabRankGalois.Statement

set_option autoImplicit false

/-!
# The explicit form gives stabilizer states

A vector supported on an affine subspace, with amplitudes `c · ∏ i ^ (l j x j) · (-1) ^ (x · B x)`,
is a stabilizer state.
-/

namespace StabRankGalois

open Matrix Complex

/-- The sign character of `ZMod 2`. -/
noncomputable def sgn (a : ZMod 2) : ℂ := (-1) ^ a.val

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  by_cases h : a = 0
  · exact Or.inl h
  · exact Or.inr (Fin.eq_one_of_ne_zero a h)

lemma val_one2 : (1 : ZMod 2).val = 1 := rfl

lemma one_add_one2 : (1 + 1 : ZMod 2) = 0 := rfl

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_one : sgn 1 = -1 := by simp [sgn, val_one2]

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn_zero, sgn_one, CharTwo.add_self_eq_zero]

lemma sgn_sq (a : ZMod 2) : sgn a ^ 2 = 1 := by
  rw [sgn, ← pow_mul, mul_comm, pow_mul]; simp

lemma sgn_ne_zero (a : ZMod 2) : sgn a ≠ 0 := by simp [sgn]

lemma sgn_eq (a : ZMod 2) : sgn a = 1 ∨ sgn a = -1 := by
  rcases zmod2_cases a with rfl | rfl
  · exact Or.inl sgn_zero
  · exact Or.inr sgn_one

lemma sgn_inj {a b : ZMod 2} (h : sgn a = sgn b) : a = b := by
  revert h
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    norm_num [sgn_zero, sgn_one]

/-- The map `a ↦ i ^ a` on `ZMod 2 = {0, 1}`. -/
noncomputable def ipow (a : ZMod 2) : ℂ := I ^ a.val

lemma ipow_zero : ipow 0 = 1 := by simp [ipow]

lemma ipow_one : ipow 1 = I := by simp [ipow, val_one2]

lemma ipow_add (a b : ZMod 2) : ipow (a + b) = ipow a * ipow b * sgn (a * b) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn_zero, sgn_one, ipow_zero, ipow_one, CharTwo.add_self_eq_zero]

lemma ipow_ne_zero (a : ZMod 2) : ipow a ≠ 0 := by simp [ipow]

variable {m : ℕ}

lemma add_self_bits (x : Bits m) : x + x = 0 := by
  funext j; exact CharTwo.add_self_eq_zero (x j)

lemma add_add_self_bits (x u : Bits m) : x + u + u = x := by
  rw [add_assoc, add_self_bits, add_zero]

/-- The phase `∏ i ^ (l j x j) · (-1) ^ (x · B x)`. -/
noncomputable def phase (l : Bits m) (B : Matrix (Fin m) (Fin m) (ZMod 2)) (x : Bits m) : ℂ :=
  (∏ j, ipow (l j * x j)) * sgn (x ⬝ᵥ B *ᵥ x)

lemma phase_ne_zero (l : Bits m) (B : Matrix (Fin m) (Fin m) (ZMod 2)) (x : Bits m) :
    phase l B x ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => ipow_ne_zero _) (sgn_ne_zero _)

/-- The linear map `u ↦ l u + (B + Bᵀ) u`. -/
noncomputable def shiftMap (l : Bits m) (B : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Bits m →ₗ[ZMod 2] Bits m :=
  Matrix.mulVecLin (Matrix.diagonal l + B + Bᵀ)

lemma prod_sgn (f : Bits m) : ∏ j, sgn (f j) = sgn (∑ j, f j) := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, sgn_add, ih]

lemma phase_add (l : Bits m) (B : Matrix (Fin m) (Fin m) (ZMod 2)) (x u : Bits m) :
    phase l B (x + u) = phase l B u * sgn (shiftMap l B u ⬝ᵥ x) * phase l B x := by
  have h1 : ∏ j, ipow (l j * (x + u) j)
      = (∏ j, ipow (l j * x j)) * (∏ j, ipow (l j * u j)) * sgn (∑ j, l j * u j * x j) := by
    rw [← prod_sgn, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Pi.add_apply, mul_add, ipow_add]
    congr 2
    have : l j * l j = l j := by
      rcases zmod2_cases (l j) with h | h <;> simp [h]
    linear_combination (x j * u j) * this
  have h2 : (x + u) ⬝ᵥ B *ᵥ (x + u)
      = x ⬝ᵥ B *ᵥ x + u ⬝ᵥ B *ᵥ u + ((B + Bᵀ) *ᵥ u) ⬝ᵥ x := by
    have h3 : u ⬝ᵥ B *ᵥ x = (Bᵀ *ᵥ u) ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, Matrix.add_mulVec,
      add_dotProduct, h3, dotProduct_comm x (B *ᵥ u)]
    ring
  have h4 : shiftMap l B u ⬝ᵥ x = (∑ j, l j * u j * x j) + ((B + Bᵀ) *ᵥ u) ⬝ᵥ x := by
    rw [shiftMap, Matrix.mulVecLin_apply, add_assoc, Matrix.add_mulVec, add_dotProduct]
    congr 1
    simp [dotProduct, Matrix.mulVec_diagonal]
  rw [phase, phase, phase, h1, h2, h4, sgn_add, sgn_add, sgn_add]
  ring

/-- The orthogonal complement for the dot product. -/
def perp (N : Submodule (ZMod 2) (Bits m)) : Submodule (ZMod 2) (Bits m) :=
  (N.map (dotProductEquiv (ZMod 2) (Fin m)).toLinearMap).dualCoannihilator

lemma mem_perp {N : Submodule (ZMod 2) (Bits m)} {x : Bits m} :
    x ∈ perp N ↔ ∀ n ∈ N, n ⬝ᵥ x = 0 := by
  rw [perp, Submodule.mem_dualCoannihilator]
  constructor
  · intro h n hn
    exact h _ (Submodule.mem_map_of_mem hn)
  · rintro h _ ⟨n, hn, rfl⟩
    exact h n hn

lemma finrank_perp (N : Submodule (ZMod 2) (Bits m)) :
    Module.finrank (ZMod 2) N + Module.finrank (ZMod 2) (perp N) = m := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (N.map (dotProductEquiv (ZMod 2) (Fin m)).toLinearMap)
  rw [LinearEquiv.finrank_map_eq, Module.finrank_fin_fun] at h
  exact h

open Classical in
/-- **The explicit form is a stabilizer state.** -/
theorem isStabilizer_explicit (U : Submodule (ZMod 2) (Bits m)) (x₀ : Bits m) (c : ℂ) (hc : c ≠ 0)
    (l : Bits m) (B : Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsStabilizer fun x => if x + x₀ ∈ U then c * phase l B x else 0 := by
  set f : Bits m → ℂ := fun x => if x + x₀ ∈ U then c * phase l B x else 0 with hf
  have hne : f ≠ 0 := by
    intro h
    have := congrFun h x₀
    simp [hf, add_self_bits, hc, phase_ne_zero] at this
  let g : (U × perp U) →ₗ[ZMod 2] Bits m × Bits m :=
    LinearMap.prod (U.subtype ∘ₗ LinearMap.fst _ _ _)
      (shiftMap l B ∘ₗ U.subtype ∘ₗ LinearMap.fst _ _ _
        + (perp U).subtype ∘ₗ LinearMap.snd _ _ _)
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, n⟩ h
    have h1 : (u : Bits m) = 0 := congrArg Prod.fst h
    have h2 : shiftMap l B u + (n : Bits m) = 0 := congrArg Prod.snd h
    rw [h1, map_zero, zero_add] at h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  refine ⟨hne, LinearMap.range g, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hg, Module.finrank_prod, finrank_perp]
  · rintro _ ⟨⟨u, n⟩, rfl⟩
    refine ⟨phase l B u * sgn (n.1 ⬝ᵥ x₀), ?_⟩
    funext x
    change sgn ((shiftMap l B u + (n : Bits m)) ⬝ᵥ x) * f (x + u) = _ * f x
    have hmem : x + u + x₀ ∈ U ↔ x + x₀ ∈ U := by
      rw [show x + u + x₀ = x + x₀ + u by abel]
      exact Submodule.add_mem_iff_left _ u.2
    simp only [hf, hmem]
    split_ifs with h
    · have hn : (n : Bits m) ⬝ᵥ x = n.1 ⬝ᵥ x₀ := by
        have h1 := mem_perp.mp n.2 _ h
        have h2 : (n : Bits m) ⬝ᵥ (x + x₀) = 0 := by rw [dotProduct_comm]; exact h1
        rw [dotProduct_add] at h2
        exact CharTwo.add_eq_zero.mp h2
      rw [phase_add, add_dotProduct, sgn_add, hn]
      linear_combination (c * phase l B u * sgn (n.1 ⬝ᵥ x₀) * phase l B x)
        * sgn_sq (shiftMap l B u ⬝ᵥ x)
    · simp

end StabRankGalois
