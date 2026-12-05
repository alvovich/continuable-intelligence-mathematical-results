import CyclicSignPPT.Structure
import CyclicSignPPT.Sanity

/-! # A covariant PPT map that is not entanglement breaking -/

set_option autoImplicit false

namespace CyclicSignPPT

open Matrix
open scoped ComplexOrder ComplexConjugate

/-- The square roots of the first row of the first circulant matrix. -/
noncomputable def wg : ZMod 4 → ℂ := four 1 (1 / 2) 1 2

theorem wg_mul : ∀ m, wg m * wg (-m) = 1 := by
  refine forall_four ?_ ?_ ?_ ?_
  · change (1 : ℂ) * 1 = 1
    norm_num
  · change (1 / 2 : ℂ) * 2 = 1
    norm_num
  · change (1 : ℂ) * 1 = 1
    norm_num
  · change (2 : ℂ) * (1 / 2) = 1
    norm_num

theorem wg_conj : ∀ m, star (wg m) = wg m := by
  refine forall_four ?_ ?_ ?_ ?_ <;> simp [wg]

/-- The map with the entry `X k l` off the diagonal and with the diagonal of a circulant matrix. -/
noncomputable def witnessMap : Mat →ₗ[ℂ] Mat where
  toFun X := Matrix.of fun k l => if k = l then ∑ i, wg (k - i) ^ 2 * X i i else X k l
  map_add' X Y := by
    ext k l
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
    · rfl
  map_smul' t X := by
    ext k l
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rfl

theorem witnessMap_apply (X : Mat) (k l : ZMod 4) :
    witnessMap X k l = if k = l then ∑ i, wg (k - i) ^ 2 * X i i else X k l := rfl

theorem sign_sq (e : ℤˣ) : ((e : ℤ) : ℂ) * ((e : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h]

theorem witnessMap_covariant : CyclicSignCovariant witnessMap := by
  intro s ε X
  ext k l
  rw [conj_apply, witnessMap_apply, witnessMap_apply]
  by_cases h : k = l
  · subst h
    rw [if_pos rfl, if_pos rfl, sign_sq, one_mul, ← Equiv.sum_comp (Equiv.addRight s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conj_apply, sign_sq, one_mul, Equiv.coe_addRight, add_sub_cancel_right]
    rw [show k - (i + s) = k - s - i by ring]
  · rw [if_neg h, if_neg fun e => h (sub_left_injective e), conj_apply]

theorem choi_witness (i k j l : ZMod 4) : choi witnessMap (i, k) (j, l) =
    if k = l then (if i = j then wg (k - i) ^ 2 else 0)
    else (if i = k ∧ j = l then 1 else 0) := by
  rw [choi, Matrix.of_apply, witnessMap_apply]
  simp only [Matrix.single_apply]
  split_ifs with h1 h2 h3
  · subst h2
    simp
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨rfl, rfl⟩
    exact h2 rfl
  · rfl
  · rfl

theorem witness_ppt : IsPPT witnessMap := by
  constructor
  · have h : choi witnessMap =
        vecMulVec (fun x : ZMod 4 × ZMod 4 => if x.1 = x.2 then (1 : ℂ) else 0)
          (star fun x : ZMod 4 × ZMod 4 => if x.1 = x.2 then (1 : ℂ) else 0) +
        diagonal fun x : ZMod 4 × ZMod 4 => if x.1 = x.2 then 0 else wg (x.2 - x.1) ^ 2 := by
      ext x y
      obtain ⟨i, k⟩ := x
      obtain ⟨j, l⟩ := y
      rw [choi_witness, Matrix.add_apply, vecMulVec_apply, diagonal_apply]
      simp only [Pi.star_apply, Prod.mk.injEq]
      by_cases h1 : i = k <;> by_cases h2 : j = l <;> by_cases h3 : k = l <;>
        by_cases h4 : i = j <;> simp_all [wg]
    rw [h]
    refine (posSemidef_vecMulVec_self_star _).add (PosSemidef.diagonal fun x => ?_)
    simp only [Pi.zero_apply]
    split_ifs
    · exact le_rfl
    · rw [pow_two]
      nth_rewrite 1 [← wg_conj]
      exact star_mul_self_nonneg _
  · let c : ZMod 4 × ZMod 4 → ℂ := fun x => if x.1 = x.2 then 0 else wg (x.2 - x.1)
    let F : BMat := Matrix.of fun x z =>
      c x * ((if z = x then 1 else 0) + (if z = x.swap then 1 else 0))
    have hcs : ∀ x, star (c x) = c x := by
      intro x
      simp only [c]
      split_ifs
      · exact star_zero _
      · exact wg_conj _
    have hF : ∀ x y, (F * Fᴴ) x y =
        c x * c y * (2 * (if x = y then 1 else 0) + 2 * (if x = y.swap then 1 else 0)) := by
      intro x y
      have e1 : ∀ z, F x z * Fᴴ z y = c x * c y *
          ((if z = x then (if z = y then 1 else 0) + (if z = y.swap then 1 else 0) else 0) +
            (if z = x.swap then (if z = y then 1 else 0) + (if z = y.swap then 1 else 0)
              else 0)) := by
        intro z
        have hA : star ((if z = y then (1 : ℂ) else 0) + (if z = y.swap then 1 else 0)) =
            (if z = y then 1 else 0) + (if z = y.swap then 1 else 0) := by
          split_ifs <;> simp
        rw [Matrix.conjTranspose_apply]
        simp only [F, Matrix.of_apply, star_mul', hcs, hA]
        split_ifs <;> ring
      rw [Matrix.mul_apply]
      simp only [e1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Prod.swap_eq_iff_eq_swap, Prod.swap_swap]
      ring
    have h : partialTranspose (choi witnessMap) = ((1 / 2 : ℝ) : ℂ) • (F * Fᴴ) +
        diagonal fun x : ZMod 4 × ZMod 4 => if x.1 = x.2 then (1 : ℂ) else 0 := by
      ext x y
      obtain ⟨i, k⟩ := x
      obtain ⟨j, l⟩ := y
      rw [Matrix.add_apply, Matrix.smul_apply, hF, diagonal_apply, partialTranspose,
        Matrix.of_apply, choi_witness]
      simp only [c, Prod.mk.injEq, Prod.swap_prod_mk, smul_eq_mul]
      have hw0 : wg 0 = 1 := rfl
      have hinv : ∀ i k : ZMod 4, wg (k - i) * wg (i - k) = 1 := fun i k => by
        rw [← neg_sub k i]
        exact wg_mul _
      by_cases h1 : l = k
      · subst h1
        by_cases h2 : i = j
        · subst h2
          by_cases h3 : i = l
          · subst h3
            simp [hw0]
          · simp [h3]
            ring
        · have h3 : ¬ (i = l ∧ l = j) := fun e => h2 (e.1.trans e.2)
          simp [h2, h3]
      · rw [if_neg h1]
        by_cases h2 : i = l ∧ j = k
        · obtain ⟨rfl, rfl⟩ := h2
          have h3 : ¬ j = i := fun e => h1 e.symm
          have := hinv i j
          simp only [h1, h3, and_self, if_true, if_false, one_div, Complex.ofReal_inv,
            Complex.ofReal_ofNat, mul_zero, mul_one, add_zero, zero_add]
          linear_combination -this
        · have h3 : ¬ (i = l ∧ k = j) := fun e => h2 ⟨e.1, e.2.symm⟩
          have h4 : ¬ (i = j ∧ k = l) := fun e => h1 e.2.symm
          simp [h2, h3, h4]
    rw [h]
    refine (PosSemidef.smul (posSemidef_self_mul_conjTranspose F) ?_).add
      (PosSemidef.diagonal fun x => ?_)
    · exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · simp only [Pi.zero_apply]
      split_ifs
      · exact zero_le_one
      · exact le_rfl

/-- **The map is not entanglement breaking.** -/
theorem witness_not_breaking : ¬ EntanglementBreaking witnessMap := by
  rintro ⟨n, v, w, h⟩
  have hd : ∀ i j, ∑ r, v r i * w r i * star (v r j * w r j) = 1 := by
    intro i j
    rw [← h, choi_witness]
    by_cases hij : i = j
    · subst hij
      simp [wg]
    · simp [hij]
  -- all products of the coordinates are equal
  have heq : ∀ (r : Fin n) (i j : ZMod 4), v r i * w r i = v r j * w r j := by
    intro r i j
    have h1 : ∑ r, (v r i * w r i - v r j * w r j) * star (v r i * w r i - v r j * w r j) = 0 := by
      have e : ∀ r, (v r i * w r i - v r j * w r j) * star (v r i * w r i - v r j * w r j) =
          v r i * w r i * star (v r i * w r i) - v r i * w r i * star (v r j * w r j) -
          v r j * w r j * star (v r i * w r i) + v r j * w r j * star (v r j * w r j) := by
        intro r
        rw [star_sub]
        ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, hd]
      norm_num
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_star_self_nonneg _).1 h1 r
      (Finset.mem_univ r)
    rcases mul_eq_zero.1 h2 with e | e
    · exact sub_eq_zero.1 e
    · exact sub_eq_zero.1 (star_eq_zero.1 e)
  have hs : ∀ i : ZMod 4, ∑ r, ‖v r i * w r (i + 1)‖ ^ 2 = 1 / 4 := by
    intro i
    have h1 := h i (i + 1) i (i + 1)
    rw [choi_witness, if_pos rfl, if_pos rfl, add_sub_cancel_left] at h1
    have h2 : (∑ r, ‖v r i * w r (i + 1)‖ ^ 2 : ℝ) = (1 / 4 : ℂ) := by
      push_cast
      have e : wg 1 ^ 2 = (1 / 4 : ℂ) := by
        change (1 / 2 : ℂ) ^ 2 = _
        norm_num
      rw [← e, h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have h3 : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by norm_num
    rw [← h3] at h2
    exact_mod_cast h2
  have hl : ∑ r, ‖v r 0 * w r 0‖ ^ 2 = 1 := by
    have h1 := hd 0 0
    have h2 : ((∑ r, ‖v r 0 * w r 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h1]
      push_cast
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    exact_mod_cast h2
  have hr : ∀ r : Fin n, 4 * ‖v r 0 * w r 0‖ ^ 2 ≤ ‖v r 0 * w r 1‖ ^ 2 + ‖v r 1 * w r 2‖ ^ 2 +
      ‖v r 2 * w r 3‖ ^ 2 + ‖v r 3 * w r 0‖ ^ 2 := by
    intro r
    have e1 := congrArg norm (heq r 1 0)
    have e2 := congrArg norm (heq r 2 0)
    have e3 := congrArg norm (heq r 3 0)
    simp only [norm_mul] at e1 e2 e3 ⊢
    have x0 := norm_nonneg (v r 0)
    have y0 := norm_nonneg (w r 0)
    set t := ‖v r 0‖ * ‖w r 0‖ with ht
    have key : (‖v r 0‖ * ‖w r 1‖ * (‖v r 2‖ * ‖w r 3‖)) *
        (‖v r 1‖ * ‖w r 2‖ * (‖v r 3‖ * ‖w r 0‖)) = t ^ 4 := by
      calc _ = t * (‖v r 1‖ * ‖w r 1‖) * (‖v r 2‖ * ‖w r 2‖) * (‖v r 3‖ * ‖w r 3‖) := by
            rw [ht]
            ring
        _ = _ := by
            rw [e1, e2, e3]
            ring
    have hX : 0 ≤ ‖v r 0‖ * ‖w r 1‖ * (‖v r 2‖ * ‖w r 3‖) := by positivity
    have hY : 0 ≤ ‖v r 1‖ * ‖w r 2‖ * (‖v r 3‖ * ‖w r 0‖) := by positivity
    have hsum : 2 * t ^ 2 ≤ ‖v r 0‖ * ‖w r 1‖ * (‖v r 2‖ * ‖w r 3‖) +
        ‖v r 1‖ * ‖w r 2‖ * (‖v r 3‖ * ‖w r 0‖) := by
      generalize ‖v r 0‖ * ‖w r 1‖ * (‖v r 2‖ * ‖w r 3‖) = X at *
      generalize ‖v r 1‖ * ‖w r 2‖ * (‖v r 3‖ * ‖w r 0‖) = Y at *
      refine (abs_le_of_sq_le_sq' ?_ (add_nonneg hX hY)).2
      linarith [sq_nonneg (X - Y)]
    linarith [sq_nonneg (‖v r 0‖ * ‖w r 1‖ - ‖v r 2‖ * ‖w r 3‖),
      sq_nonneg (‖v r 1‖ * ‖w r 2‖ - ‖v r 3‖ * ‖w r 0‖)]
  have hfin := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hr r
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hl] at hfin
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  have s3 := hs 3
  change ∑ r, ‖v r 0 * w r 1‖ ^ 2 = 1 / 4 at s0
  change ∑ r, ‖v r 1 * w r 2‖ ^ 2 = 1 / 4 at s1
  change ∑ r, ‖v r 2 * w r 3‖ ^ 2 = 1 / 4 at s2
  change ∑ r, ‖v r 3 * w r 0‖ ^ 2 = 1 / 4 at s3
  rw [s0, s1, s2, s3] at hfin
  norm_num at hfin

end CyclicSignPPT
