import StabRankGalois.Galois

set_option autoImplicit false

/-!
# The even and the odd part of `T^{⊗ m}`, and the lower bounds for two and three copies
-/

namespace StabRankGalois

open Matrix Complex

variable {m : ℕ}

/-- The Hamming weight. -/
def wt (x : Bits m) : ℕ := ∑ j, (x j).val

/-- The parity of the weight, in `ZMod 2`. -/
def par (x : Bits m) : ZMod 2 := ∑ j, x j

lemma par_add (x y : Bits m) : par (x + y) = par x + par y := by
  simp [par, Finset.sum_add_distrib]

lemma wt_cast (x : Bits m) : ((wt x : ℕ) : ZMod 2) = par x := by
  simp [wt, par]

lemma par_zero_iff (x : Bits m) : par x = 0 ↔ ∃ k, wt x = 2 * k := by
  rw [← wt_cast, ZMod.natCast_eq_zero_iff_even, even_iff_exists_two_mul]

lemma par_one_iff (x : Bits m) : par x = 1 ↔ ∃ k, wt x = 2 * k + 1 := by
  rw [← wt_cast, ZMod.natCast_eq_one_iff_odd]
  rfl

/-- The even part of `T^{⊗ m}`. -/
noncomputable def ev (x : Bits m) : ℂ := if Even (wt x) then I ^ (wt x / 2) else 0

/-- The odd part of `T^{⊗ m}` divided by `ζ`. -/
noncomputable def od (x : Bits m) : ℂ := if Even (wt x) then 0 else I ^ (wt x / 2)

lemma ev_even {x : Bits m} {k : ℕ} (h : wt x = 2 * k) : ev x = I ^ k := by simp [ev, h]

lemma od_even {x : Bits m} {k : ℕ} (h : wt x = 2 * k) : od x = 0 := by simp [od, h]

lemma ev_odd {x : Bits m} {k : ℕ} (h : wt x = 2 * k + 1) : ev x = 0 := by
  simp [ev, h, parity_simps]

lemma od_odd {x : Bits m} {k : ℕ} (h : wt x = 2 * k + 1) : od x = I ^ k := by
  have : (2 * k + 1) / 2 = k := by omega
  simp [od, h, parity_simps, this]

lemma ev_mem (x : Bits m) : ev x ∈ Qi := by
  unfold ev
  split_ifs
  · exact pow_mem I_mem _
  · exact zero_mem _

lemma od_mem (x : Bits m) : od x ∈ Qi := by
  unfold od
  split_ifs
  · exact zero_mem _
  · exact pow_mem I_mem _

lemma magic_eq_pow (x : Bits m) : magic m x = ζ ^ wt x := by
  rw [wt, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases zmod2_cases (x j) with h | h
  · simp [h]
  · simp [h, val_one2, ζ]

lemma magic_eq (x : Bits m) : magic m x = ev x + ζ * od x := by
  rw [magic_eq_pow]
  rcases Nat.even_or_odd' (wt x) with ⟨k, h | h⟩
  · rw [ev_even h, od_even h, h, pow_mul, ζ_sq]; ring
  · rw [ev_odd h, od_odd h, h, pow_succ, pow_mul, ζ_sq]; ring

/-- A combination of at most `R` stabilizer states is a sum of `R` vectors with `Good`. -/
lemma exists_good_sum {ψ : Bits m → ℂ} {r R : ℕ} (h : IsCombination ψ r) (hR : r ≤ R) :
    ∃ φ : Fin R → Bits m → ℂ, (∀ j, Good (φ j)) ∧ ∀ x, ψ x = ∑ j, φ j x := by
  induction R, hR using Nat.le_induction with
  | base =>
    obtain ⟨φ, hφ, c, hc⟩ := h
    refine ⟨fun j => c j • φ j, fun j => (hφ j).good.smul _, fun x => ?_⟩
    rw [hc, Finset.sum_apply]
  | succ R _ ih =>
    obtain ⟨φ, hφ, hs⟩ := ih
    refine ⟨Fin.cons 0 φ, fun j => ?_, fun x => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact good_zero
      · exact hφ j
    · rw [Fin.sum_univ_succ, hs x]
      simp

/-- The even and the odd part are combinations of the same vectors. -/
theorem exists_parts {r R : ℕ} (h : IsCombination (magic m) r) (hR : r ≤ R) :
    ∃ g : Fin R → Bits m → ℂ, (∀ j, Good (g j)) ∧
      (∃ α : Fin R → ℂ, (∀ j, α j ∈ Qi) ∧ ∀ x, ev x = ∑ j, α j * g j x) ∧
      ∃ β : Fin R → ℂ, (∀ j, β j ∈ Qi) ∧ ∀ x, od x = ∑ j, β j * g j x := by
  obtain ⟨φ, hφ, hs⟩ := exists_good_sum h hR
  choose c g hg hgQ hcg using fun j => (hφ j).normalize
  refine ⟨g, hg, descent ev_mem od_mem hgQ (c := c) fun x => ?_⟩
  rw [← magic_eq, hs x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcg j]
  rfl

/-- `I` is not plus or minus one. -/
lemma I_ne : I ≠ 1 ∧ I ≠ -1 := by
  constructor <;> intro h <;> have := congrArg Complex.im h <;> simp at this

/-- Two copies of `T` are not a stabilizer state. -/
theorem two_le {r : ℕ} (h : IsCombination (magic 2) r) : 2 ≤ r := by
  by_contra hr
  obtain ⟨φ, hφ, hs⟩ := exists_good_sum h (show r ≤ 1 by omega)
  have hg := hφ 0
  have hv : ∀ x, φ 0 x = ζ ^ wt x := fun x => by rw [← magic_eq_pow, hs x]; simp
  obtain ⟨U, h1, h2⟩ := hg
  have e0 : wt (0 : Bits 2) = 0 := by decide
  have e1 : wt (![1, 0] : Bits 2) = 1 := by decide
  have hmem := h1 0 ![1, 0] (by rw [hv, e0]; simp) (by rw [hv, e1]; simp [ζ_ne_zero])
  obtain ⟨μ, v, hμ, h⟩ := h2 _ hmem
  have h3 := h 0
  rw [zero_add, zero_add, hv, hv, e0, e1, dotProduct_zero, sgn_zero] at h3
  have h4 : ζ = μ := by simpa using h3
  have h5 : ζ ^ 4 = -1 := by
    rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, ζ_sq, I_sq]
  rw [h4, hμ] at h5
  norm_num at h5

/-- No nonzero combination of the even and the odd part of three copies with coefficients in `ℚ(i)`
is a multiple of a stabilizer state. -/
lemma not_good_three {a b : ℂ} (ha : a ∈ Qi) (hb : b ∈ Qi) {f : Bits 3 → ℂ} (hf : Good f)
    (h : ∀ x, f x = a * ev x + b * od x) : a = 0 ∧ b = 0 := by
  have v0 : f 0 = a := by
    rw [h, ev_even (k := 0) (by decide), od_even (k := 0) (by decide)]; simp
  have v1 : ∀ x, wt x = 1 → f x = b := fun x hx => by
    rw [h, ev_odd (k := 0) hx, od_odd (k := 0) hx]; simp
  have v2 : ∀ x, wt x = 2 → f x = a * I := fun x hx => by
    rw [h, ev_even (k := 1) hx, od_even (k := 1) hx]; simp
  have v3 : ∀ x, wt x = 3 → f x = b * I := fun x hx => by
    rw [h, ev_odd (k := 1) hx, od_odd (k := 1) hx]; simp
  by_cases ha0 : a = 0
  · refine ⟨ha0, ?_⟩
    by_contra hb0
    have e := hf.edge (x := ![1, 0, 0]) (u := ![1, 1, 0]) (by rw [v1 _ (by decide)]; exact hb0)
      (by rw [v1 _ (by decide)]; exact hb0) ![0, 0, 1]
    rw [v1 ![1, 0, 0] (by decide), v1 (![1, 0, 0] + ![1, 1, 0]) (by decide),
      v1 ![0, 0, 1] (by decide), v3 _ (by decide)] at e
    have hbb : b * b ≠ 0 := mul_ne_zero hb0 hb0
    rcases e with e | e
    · exact I_ne.1 (mul_left_cancel₀ hbb (by linear_combination e))
    · exact I_ne.2 (mul_left_cancel₀ hbb (by linear_combination e))
  · exfalso
    by_cases hb0 : b = 0
    · have e := hf.edge (x := 0) (u := ![1, 1, 0]) (by rw [v0]; exact ha0)
        (by rw [v2 _ (by decide)]; exact mul_ne_zero ha0 I_ne_zero) ![1, 0, 1]
      rw [v0, v2 (0 + ![1, 1, 0]) (by decide), v2 ![1, 0, 1] (by decide), v2 _ (by decide)] at e
      have haa : a * a * I ≠ 0 := mul_ne_zero (mul_ne_zero ha0 ha0) I_ne_zero
      rcases e with e | e
      · exact I_ne.1 (mul_left_cancel₀ haa (by linear_combination -e))
      · exact I_ne.2 (mul_left_cancel₀ haa (by linear_combination e))
    · have e := hf.edge (x := 0) (u := ![1, 0, 0]) (by rw [v0]; exact ha0)
        (by rw [v1 _ (by decide)]; exact hb0) ![0, 1, 0]
      rw [v0, v1 (0 + ![1, 0, 0]) (by decide), v1 ![0, 1, 0] (by decide), v2 _ (by decide)] at e
      have hz := sq_ne_I (div_mem hb ha)
      rcases e with e | e
      · exact hz.1 (by rw [div_pow]; field_simp; linear_combination -e)
      · exact hz.2 (by rw [div_pow]; field_simp; linear_combination e)

/-- Three copies of `T` are not a combination of two stabilizer states. -/
theorem three_le {r : ℕ} (h : IsCombination (magic 3) r) : 3 ≤ r := by
  by_contra hr
  obtain ⟨g, hg, ⟨α, hα, hE⟩, β, hβ, hO⟩ := exists_parts h (show r ≤ 2 by omega)
  simp only [Fin.sum_univ_two] at hE hO
  obtain ⟨h1, h2⟩ := not_good_three (hβ 1) (neg_mem (hα 1))
    ((hg 0).smul (α 0 * β 1 - α 1 * β 0)) fun x => by
      rw [hE, hO, Pi.smul_apply, smul_eq_mul]; ring
  rw [neg_eq_zero] at h2
  have h3 := not_good_three (one_mem Qi) (zero_mem Qi) ((hg 0).smul (α 0)) fun x => by
      rw [hE, h2, Pi.smul_apply, smul_eq_mul]; ring
  exact one_ne_zero h3.1

end StabRankGalois
