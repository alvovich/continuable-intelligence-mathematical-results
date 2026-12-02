import SparseMomentExtension.MonomialRecovery
import SparseMomentExtension.RationalFeasibility.FreeFeasibility
import SparseMomentExtension.RationalFeasibility.LPRationalNormalization

/-!
# The nonzero support of a monomial point has an exposing weight

A rational separation certificate would produce a forbidden homogeneous binomial
with its entire left side in the support and a positive exponent outside on the right.
-/

open Matrix
open RationalFeasibility

namespace SparseMomentExtension

section Rational

variable {J K : Type*} [Fintype J] [Fintype K]

private theorem rational_rows_alternative (A : J → K → ℚ) (b : J → ℚ) :
    (∃ x : K → ℚ, ∀ i, (∑ j, A i j * x j) ≤ b i) ∨
      ∃ y : J → ℚ, (∀ i, 0 ≤ y i) ∧
        (∀ j, (∑ i, y i * A i j) = 0) ∧ (∑ i, y i * b i) < 0 := by
  classical
  let e := Fintype.equivFin J
  let f := Fintype.equivFin K
  let A' : Matrix (Fin (Fintype.card J)) (Fin (Fintype.card K)) ℚ :=
    fun i j ↦ A (e.symm i) (f.symm j)
  rcases FreeFeasibility.solve A' (b ∘ e.symm) with ⟨x, hx⟩ | ⟨y, hy, hyA, hyb⟩
  · left
    refine ⟨fun j ↦ x (f j), fun i => ?_⟩
    have hd := hx (e i)
    change (∑ j, A (e.symm (e i)) (f.symm j) * x j) ≤ b (e.symm (e i)) at hd
    simpa only [Equiv.symm_apply_apply, ← f.sum_comp
      (fun j ↦ A i (f.symm j) * x j)] using hd
  · right
    refine ⟨fun i ↦ y (e i), fun i => hy (e i), fun j => ?_, ?_⟩
    · have hz := hyA (f j)
      change (∑ i, y i * A (e.symm i) (f.symm (f j))) = 0 at hz
      simpa only [Equiv.symm_apply_apply, ← e.sum_comp
        (fun i ↦ y i * A (e.symm i) j)] using hz
    · change (∑ i, y i * b (e.symm i)) < 0 at hyb
      simpa only [Equiv.symm_apply_apply, ← e.sum_comp (fun i ↦ y i * b (e.symm i))] using hyb

omit [Fintype J] [Fintype K] in
private theorem exists_common_integer_scale [Finite J] (v : J → ℚ) :
    ∃ d : ℚ, 0 < d ∧ ∃ z : J → ℤ, ∀ i, (z i : ℚ) = d * v i := by
  classical
  let := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let s := PathFollowing.FreeInput.normalize
    (0 : Matrix (Fin (Fintype.card J)) (Fin 0) ℚ) (v ∘ e.symm) 0
  refine ⟨s.scale, s.positive, fun i ↦ s.bound (e i), fun i => ?_⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using s.bound_eq (e i)

end Rational

section Exposure

variable {ι κ τ : Type*} [Finite ι] [Fintype κ]

/-- There is a rational weight attaining one value exactly on the nonzero retained
coordinates of any real point of the complex projective cone. -/
theorem rational_exposingWeight_of_projectiveCone
    (a : ι → κ → ℕ) (p : (ι ⊕ τ) → ℝ)
    (hp : p ∈ realProjectiveCone (projectiveGenerators a)) :
    ∃ (w : κ → ℚ) (b : ℚ),
      (∀ i, p (.inl i) ≠ 0 → (∑ j, w j * a i j) = b) ∧
        (∀ i, p (.inl i) = 0 → (∑ j, w j * a i j) < b) := by
  classical
  let := Fintype.ofFinite ι
  let m (i : ι) (j : Option κ) : ℚ := homogenizedExponent a i j
  let A : ι ⊕ ι → Option κ → ℚ := Sum.elim m
    (fun i j ↦ if p (.inl i) = 0 then 0 else -m i j)
  let c : ι ⊕ ι → ℚ := Sum.elim (fun i ↦ if p (.inl i) = 0 then -1 else 0) 0
  rcases rational_rows_alternative A c with ⟨x, hx⟩ | ⟨y, hy, hyA, hyc⟩
  · refine ⟨fun j ↦ x (some j), -x none, ?_, ?_⟩
    · intro i hi
      have hpos := hx (.inl i)
      have hneg := hx (.inr i)
      simp only [A, c, Sum.elim_inl, Sum.elim_inr, hi, if_false, Fintype.sum_option, m,
        homogenizedExponent, Int.cast_one, Int.cast_natCast, one_mul, Pi.zero_apply,
        neg_mul, Finset.sum_neg_distrib, mul_comm] at hpos hneg
      simp only [mul_comm]
      linarith
    · intro i hi
      have hpos := hx (.inl i)
      simp only [A, c, Sum.elim_inl, hi, if_true, Fintype.sum_option, m,
        homogenizedExponent, Int.cast_one, Int.cast_natCast, one_mul, mul_comm] at hpos
      simp only [mul_comm]
      linarith
  · exfalso
    obtain ⟨d, hd, z, hz⟩ := exists_common_integer_scale y
    have hzn (r : ι ⊕ ι) : 0 ≤ z r := by
      have hq : (0 : ℚ) ≤ (z r : ℚ) := (hz r).symm ▸ mul_nonneg hd.le (hy r)
      exact_mod_cast hq
    have hA (j : Option κ) : (∑ r, (z r : ℚ) * A r j) = 0 := by
      simp_rw [hz, mul_assoc, ← Finset.mul_sum, hyA, mul_zero]
    have hsep : (∑ r, (z r : ℚ) * c r) < 0 := by
      simpa only [hz, mul_assoc, ← Finset.mul_sum] using mul_neg_of_pos_of_neg hd hyc
    let u (i : ι) := if p (.inl i) = 0 then 0 else (z (.inr i)).toNat
    let v (i : ι) := (z (.inl i)).toNat
    have hv (i : ι) : (v i : ℚ) = (z (.inl i) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (hzn (.inl i))
    have hu (i : ι) (hi : p (.inl i) ≠ 0) : (u i : ℚ) = (z (.inr i) : ℚ) := by
      simp only [u, if_neg hi]
      exact_mod_cast Int.toNat_of_nonneg (hzn (.inr i))
    have hann (j : Option κ) :
        (∑ i, (u i : ℚ) * m i j) = ∑ i, (v i : ℚ) * m i j := by
      have hright :
          (∑ i, (z (.inr i) : ℚ) * A (.inr i) j) =
            -(∑ i, (u i : ℚ) * m i j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : p (.inl i) = 0
        · simp [hi, A, u]
        · simp only [A, Sum.elim_inr, hi, if_false, hu i hi, mul_neg]
      have hh := hA j
      rw [Fintype.sum_sum_type, hright] at hh
      simp only [A, Sum.elim_inl, ← hv] at hh
      linarith
    have hdegree : (∑ i, u i) = ∑ i, v i := by
      have h := hann none
      simp only [m, homogenizedExponent, Int.cast_one, mul_one] at h
      exact_mod_cast h
    have hrel (j : κ) : (∑ i, a i j * u i) = ∑ i, a i j * v i := by
      have h := hann (some j)
      simp only [m, homogenizedExponent, Int.cast_natCast, mul_comm] at h
      exact_mod_cast h
    have hb (i : ι) (hnu : u i ≠ 0) : p (.inl i) ≠ 0 := by
      intro hi
      exact hnu (by simp [u, hi])
    have hvnonzero := support_closed_under_binomial a hp u v hdegree hrel hb
    have hterm (r : ι ⊕ ι) : (z r : ℚ) * c r = 0 := by
      cases r with
      | inl i =>
        by_cases hi : p (.inl i) = 0
        · have hv0 : v i = 0 := by
            by_contra hz
            exact hvnonzero i hz hi
          have hz0 : (z (.inl i) : ℚ) = 0 := by rw [← hv i, hv0]; rfl
          rw [hz0, zero_mul]
        · simp [c, hi]
      | inr i => simp [c]
    exact (lt_irrefl (0 : ℚ)) (by simpa only [hterm, Finset.sum_const_zero] using hsep)

/-- A homogeneous family with nonempty support has an exposing weight with all coordinates
nonnegative integers. Adding the same shift to every weight leaves each comparison unchanged. -/
theorem natural_exposingWeight_of_projectiveCone
    (a : ι → κ → ℕ) (p : (ι ⊕ τ) → ℝ) (degree : ℕ)
    (hdegree : ∀ i, (∑ j, a i j) = degree)
    (hp : p ∈ realProjectiveCone (projectiveGenerators a))
    (hsupport : ∃ i, p (.inl i) ≠ 0) :
    ∃ (w : κ → ℕ) (b : ℕ),
      (∀ i, p (.inl i) ≠ 0 → (∑ j, w j * a i j) = b) ∧
        (∀ i, p (.inl i) = 0 → (∑ j, w j * a i j) < b) := by
  classical
  obtain ⟨w, b, heq, hlt⟩ := rational_exposingWeight_of_projectiveCone a p hp
  let value : Option κ → ℚ := fun
    | none => b
    | some j => w j
  obtain ⟨s, hs, z, hz⟩ := exists_common_integer_scale value
  have hwcast (i : ι) : (((∑ j, z (some j) * (a i j : ℤ)) : ℤ) : ℚ) =
      s * ∑ j, w j * (a i j : ℚ) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, hz, value, mul_assoc, Finset.mul_sum]
  have hzeq (i : ι) (hi : p (.inl i) ≠ 0) :
      (∑ j, z (some j) * (a i j : ℤ)) = z none := by
    have hq : (((∑ j, z (some j) * (a i j : ℤ)) : ℤ) : ℚ) = (z none : ℚ) := by
      rw [hwcast, heq i hi, hz]
    exact_mod_cast hq
  have hzlt (i : ι) (hi : p (.inl i) = 0) :
      (∑ j, z (some j) * (a i j : ℤ)) < z none := by
    have hq : (((∑ j, z (some j) * (a i j : ℤ)) : ℤ) : ℚ) < (z none : ℚ) := by
      rw [hwcast, hz]
      exact mul_lt_mul_of_pos_left (hlt i hi) hs
    exact_mod_cast hq
  let shift : ℕ := ∑ j : κ, (z (some j)).natAbs
  have hshift (j : κ) : 0 ≤ z (some j) + (shift : ℤ) := by
    have hle : (z (some j)).natAbs ≤ shift :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (z (some k)).natAbs) (Finset.mem_univ j)
    have hneg : -(z (some j)) ≤ (↑(z (some j)).natAbs : ℤ) := by
      simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -(z (some j))))
    omega
  have hsum (i : ι) :
      (∑ j, (z (some j) + (shift : ℤ)) * (a i j : ℤ)) =
        (∑ j, z (some j) * (a i j : ℤ)) + (shift : ℤ) * degree := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hdegree i]
  let threshold := z none + (shift : ℤ) * degree
  have hn : 0 ≤ threshold := by
    obtain ⟨i, hi⟩ := hsupport
    have h := Finset.sum_nonneg
      (fun j (_ : j ∈ Finset.univ) ↦ mul_nonneg (hshift j) (Int.natCast_nonneg (a i j)))
    rw [hsum, hzeq i hi] at h
    exact h
  let weight (j : κ) := (z (some j) + (shift : ℤ)).toNat
  have hcast (i : ι) :
      ((∑ j, weight j * a i j : ℕ) : ℤ) =
        (∑ j, z (some j) * (a i j : ℤ)) + (shift : ℤ) * degree := by
    simp only [Nat.cast_sum, Nat.cast_mul, weight, Int.toNat_of_nonneg (hshift _), hsum]
  refine ⟨weight, threshold.toNat, fun i hi => ?_, fun i hi => ?_⟩
  · apply Int.ofNat_inj.mp
    rw [hcast, hzeq i hi, Int.toNat_of_nonneg hn]
  · apply Int.ofNat_lt.mp
    rw [hcast, Int.toNat_of_nonneg hn]
    exact add_lt_add_left (hzlt i hi) ((shift : ℤ) * degree)

end Exposure

end SparseMomentExtension
