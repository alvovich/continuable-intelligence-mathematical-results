import Isoholonomic.Frames.IsoholonomicSpectrum
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.GetD

/-! # The dimension penalty in the source's own symbols: principal arguments and the count of 1s

The dimension-gap theorem states its margin through
the excluded eigenvalue `sigma Γ N` and its threshold through `rank (1 - Γ)`. This module
restates both in the vocabulary of arXiv 2404.05844v2: the absolute principal arguments `|θ_j|` of
the eigenvalues of the gate `Γ` (its eq. 1 and footnote 2) and the number `k` of 1s in its
spectrum.

* `rank_one_sub_add_unitCount`: `rank (1 - Γ) + k = n` for every unitary `Γ`;
* `sigma_eq_sorted`: `sigma Γ N` is the entry of index `N` of the decreasing arrangement of the `2n`
  numbers `1 - |θ_j| / 2π`, `|θ_j| / 2π`; hence it depends on the characteristic polynomial only;
* `sigma_eq_absArgDesc`: for `N ≥ n`, `sigma Γ N` is the `(N - n + 1)`-th largest `|θ_j|` divided
  by `2π`;
* `absArgDesc_pos_iff`: that argument is positive exactly when `N < 2n - k`. -/

namespace Isoholonomic.Frames.IsoholonomicArguments

open Matrix Polynomial IsoholonomicSpectrum
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The absolute principal arguments `|θ_j|` of the eigenvalues of a gate, with multiplicity
(arXiv 2404.05844v2, eq. 1 and footnote 2). -/
def absArgs (Γ : Matrix κ κ ℂ) : Multiset ℝ := Γ.charpoly.roots.map fun z => |Complex.arg z|

/-- The source's `k`: the number of 1s in the spectrum of `Γ`, with multiplicity. -/
def unitCount (Γ : Matrix κ κ ℂ) : ℕ := Γ.charpoly.roots.count 1

/-- The `(m + 1)`-th largest absolute principal argument; zero when there are at most `m`. -/
def absArgDesc (Γ : Matrix κ κ ℂ) (m : ℕ) : ℝ := ((absArgs Γ).sort (· ≥ ·)).getD m 0

/-- The source's squared bound (eq. 1) as a sum over the absolute principal arguments. -/
theorem isoBoundSq_eq_absArgs (Γ : Matrix κ κ ℂ) :
    isoBoundSq Γ = ((absArgs Γ).map fun a => a * (2 * Real.pi - a)).sum := by
  rw [absArgs, Multiset.map_map]
  rfl

/-! ### Lists and multisets -/

/-- Two pairs of maps that agree up to a swap at every point have the same joint multiset. -/
theorem map_add_map_swap {α : Type*} (s : Multiset α) (f g f' g' : α → ℝ)
    (h : ∀ a, (f a = f' a ∧ g a = g' a) ∨ (f a = g' a ∧ g a = f' a)) :
    s.map f + s.map g = s.map f' + s.map g' := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, ih]
    rcases h a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Multiset.cons_swap]

theorem getD_map_div (l : List ℝ) (c : ℝ) (m : ℕ) :
    (l.map fun a => a / c).getD m 0 = l.getD m 0 / c := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[m]? <;> simp

/-- For numbers in `[0, 1/2]`, the decreasing arrangement of the complements `1 - a` followed by
the numbers themselves: every complement precedes every number. -/
theorem sort_complement_add (A : Multiset ℝ) (hA : ∀ a ∈ A, a ≤ 1 / 2) (N : ℕ)
    (hN : Multiset.card A ≤ N) :
    ((A.map (fun a => 1 - a) + A).sort (· ≥ ·)).getD N 0 =
      (A.sort (· ≥ ·)).getD (N - Multiset.card A) 0 := by
  have hLA : ((A.sort (· ≥ ·) : List ℝ) : Multiset ℝ) = A := Multiset.sort_eq _ _
  have hlen : (A.sort (· ≥ ·)).length = Multiset.card A := Multiset.length_sort _
  have hmem : ∀ a ∈ A.sort (· ≥ ·), a ≤ 1 / 2 := fun a ha =>
    hA a (by rw [← hLA]; exact Multiset.mem_coe.mpr ha)
  have hpw : (A.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hsorted : (((A.sort (· ≥ ·)).reverse.map fun a => 1 - a) ++ A.sort (· ≥ ·)).Pairwise
      (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, hpw, ?_⟩
    · rw [List.pairwise_map, List.pairwise_reverse]
      exact hpw.imp fun {a b : ℝ} (h : a ≥ b) => show 1 - b ≥ 1 - a by linarith
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have h1 := hmem a (List.mem_reverse.mp ha)
      have h2 := hmem y hy
      linarith
  have hperm : ((((A.sort (· ≥ ·)).reverse.map fun a => 1 - a) ++ A.sort (· ≥ ·) : List ℝ) :
      Multiset ℝ) = A.map (fun a => 1 - a) + A := by
    rw [← Multiset.coe_add, ← Multiset.map_coe, Multiset.coe_reverse, hLA]
  have hsort : (A.map (fun a => 1 - a) + A).sort (· ≥ ·) =
      ((A.sort (· ≥ ·)).reverse.map fun a => 1 - a) ++ A.sort (· ≥ ·) := by
    apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (Multiset.pairwise_sort _ _) hsorted
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hperm]
  have hl : ((A.sort (· ≥ ·)).reverse.map fun a => 1 - a).length = Multiset.card A := by
    rw [List.length_map, List.length_reverse, hlen]
  rw [hsort, List.getD_append_right _ _ _ _ (by rw [hl]; exact hN), hl]

/-! ### Conjugates of a diagonal matrix -/

theorem roots_conj_diagonal (u : (Matrix κ κ ℂ)ˣ) (d : κ → ℂ) :
    ((u : Matrix κ κ ℂ) * diagonal d *
      ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ)).charpoly.roots = Finset.univ.val.map d := by
  rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal,
    Finset.prod_eq_multiset_prod,
    show Multiset.map (fun i => X - C (d i)) Finset.univ.val =
      (Finset.univ.val.map d).map (fun a => X - C a) by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]

theorem one_sub_conj_diagonal (u : (Matrix κ κ ℂ)ˣ) (d : κ → ℂ) :
    1 - (u : Matrix κ κ ℂ) * diagonal d * ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) =
      (u : Matrix κ κ ℂ) * diagonal (fun j => 1 - d j) *
        ((u⁻¹ : (Matrix κ κ ℂ)ˣ) : Matrix κ κ ℂ) := by
  have hd : diagonal (fun j => 1 - d j) = 1 - diagonal d := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  rw [hd]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.mul_inv]

/-! ### The spectrum of a gate through a unit logarithm -/

section Log

variable {P Γ : Matrix κ κ ℂ}

/-- The eigenvalues of a gate are the exponentials of the eigenvalues of a Hermitian logarithm. -/
theorem roots_gate (hP : P.IsHermitian)
    (hexp : NormedSpace.exp ((-(2 * Real.pi * Complex.I) : ℂ) • P) = Γ) :
    Γ.charpoly.roots = Finset.univ.val.map fun j =>
      Complex.exp (-(2 * Real.pi * Complex.I) * (hP.eigenvalues j : ℂ)) := by
  subst hexp
  rw [exp_smul_conj_diagonal hP, roots_conj_diagonal]

/-- The principal argument of `exp (-(2πi) p)` on the closed unit interval. -/
theorem abs_arg_exp {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    |Complex.arg (Complex.exp (-(2 * Real.pi * Complex.I) * p))| =
      2 * Real.pi * min p (1 - p) := by
  have hz : -(2 * Real.pi * Complex.I) * (p : ℂ) = ((-(2 * Real.pi * p) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz, Complex.arg_exp_mul_I]
  have hπ := Real.pi_pos
  rcases lt_or_ge p (1 / 2) with hp | hp
  · rw [(toIocMod_eq_self _).2 ⟨by nlinarith, by nlinarith⟩, abs_of_nonpos (by nlinarith),
      min_eq_left (by linarith)]
    ring
  · have hshift : toIocMod Real.two_pi_pos (-Real.pi) (-(2 * Real.pi * p)) =
        2 * Real.pi * (1 - p) := by
      have h := toIocMod_add_zsmul Real.two_pi_pos (-Real.pi) (-(2 * Real.pi * p)) 1
      rw [← h, (toIocMod_eq_self _).2 ⟨by simp; nlinarith, by simp; nlinarith⟩]
      simp; ring
    rw [hshift, abs_of_nonneg (by nlinarith), min_eq_right (by linarith)]

/-- The normalized absolute arguments are the distances of the logarithm's eigenvalues to
`{0, 1}`. -/
theorem absArgs_of_log (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (hexp : NormedSpace.exp ((-(2 * Real.pi * Complex.I) : ℂ) • P) = Γ) :
    (absArgs Γ).map (fun a => a / (2 * Real.pi)) = Finset.univ.val.map fun j =>
      min (hP0.isHermitian.eigenvalues j) (1 - hP0.isHermitian.eigenvalues j) := by
  rw [absArgs, roots_gate hP0.isHermitian hexp, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  obtain ⟨h0, h1⟩ := eigenvalues_mem_unit hP0.isHermitian hP0 hP1 j
  simp only [Function.comp_apply]
  rw [abs_arg_exp h0 h1]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The eigenvalues of the target `K_P = diag (1 - P, P)`. -/
theorem target_roots (hP : P.IsHermitian) :
    (BinaryDimensionGram.target P).charpoly.roots.map RCLike.re =
      (Finset.univ.val.map fun j => 1 - hP.eigenvalues j) +
        Finset.univ.val.map fun j => hP.eigenvalues j := by
  have h1 : (1 - P).charpoly.roots =
      Finset.univ.val.map fun j => 1 - (hP.eigenvalues j : ℂ) := by
    conv_lhs => rw [eq_conj_diagonal hP, one_sub_conj_diagonal, roots_conj_diagonal]
  have h2 : P.charpoly.roots = Finset.univ.val.map fun j => (hP.eigenvalues j : ℂ) := by
    conv_lhs => rw [eq_conj_diagonal hP, roots_conj_diagonal]
  rw [BinaryDimensionGram.target, Matrix.charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
      (Matrix.charpoly_monic _).ne_zero),
    h1, h2, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1

/-- The excluded eigenvalue as an entry of a decreasing list of charpoly roots. -/
theorem excluded_eq_getD {m : Type*} [Fintype m] [DecidableEq m] (D : Matrix m m ℂ)
    (hD : D.IsHermitian) (N : ℕ) :
    MatrixRankShortage.excludedEigenvalue D hD N =
      ((D.charpoly.roots.map RCLike.re).sort (· ≥ ·)).getD N 0 := by
  rw [hD.sort_roots_charpoly_eq_eigenvalues₀, MatrixRankShortage.excludedEigenvalue]
  split_ifs with hk
  · simp [List.getD_eq_getElem?_getD, hk]
  · simp [List.getD_eq_getElem?_getD, hk]

/-- The excluded eigenvalue of every unit logarithm, through the gate's arguments only. -/
theorem excluded_of_log_sorted (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (hexp : NormedSpace.exp ((-(2 * Real.pi * Complex.I) : ℂ) • P) = Γ) (N : ℕ) :
    MatrixRankShortage.excludedEigenvalue (BinaryDimensionGram.target P)
        (BinaryDimensionGram.target_hermitian P hP0.isHermitian) N =
      ((((absArgs Γ).map fun a => a / (2 * Real.pi)).map (fun a => 1 - a) +
        (absArgs Γ).map fun a => a / (2 * Real.pi)).sort (· ≥ ·)).getD N 0 := by
  have key : (BinaryDimensionGram.target P).charpoly.roots.map RCLike.re =
      ((absArgs Γ).map fun a => a / (2 * Real.pi)).map (fun a => 1 - a) +
        (absArgs Γ).map fun a => a / (2 * Real.pi) := by
    rw [target_roots hP0.isHermitian, absArgs_of_log hP0 hP1 hexp, Multiset.map_map]
    refine map_add_map_swap _ _ _ _ _ fun j => ?_
    rcases le_total (hP0.isHermitian.eigenvalues j) (1 - hP0.isHermitian.eigenvalues j) with h | h
    · left; simp [min_eq_left h]
    · right; simp [min_eq_right h]
  rw [excluded_eq_getD, key]

end Log

/-! ### The gate alone -/

theorem card_absArgs (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) :
    Multiset.card (absArgs Γ) = Fintype.card κ := by
  obtain ⟨hP0, _, hexp⟩ := spectralLog_isUnitLog Γ hΓ
  rw [absArgs, roots_gate hP0.isHermitian hexp]
  simp

/-- for a unitary gate, `rank (1 - Γ) = n - k`, `k` counted with multiplicity. -/
theorem rank_one_sub_add_unitCount (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) :
    (1 - Γ).rank + unitCount Γ = Fintype.card κ := by
  obtain ⟨hP0, _, hexp⟩ := spectralLog_isUnitLog Γ hΓ
  set e : κ → ℂ := fun j =>
    Complex.exp (-(2 * Real.pi * Complex.I) * (hP0.isHermitian.eigenvalues j : ℂ)) with he
  have hroots : Γ.charpoly.roots = Finset.univ.val.map e := roots_gate hP0.isHermitian hexp
  have hrank : (1 - Γ).rank = Fintype.card {j // 1 - e j ≠ 0} := by
    conv_lhs => rw [← hexp, exp_smul_conj_diagonal hP0.isHermitian, one_sub_conj_diagonal,
      rank_units_conj, Matrix.rank_diagonal]
  have hc1 : unitCount Γ = (Finset.univ.filter fun j => 1 = e j).card := by
    rw [unitCount, hroots, Multiset.count_map]
    rfl
  have hc2 : Fintype.card {j // 1 - e j ≠ 0} = (Finset.univ.filter fun j => ¬ 1 = e j).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext j
    simp [sub_eq_zero]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ))
    (p := fun j => 1 = e j)
  rw [Finset.card_univ] at hsum
  rw [hrank, hc1, hc2]
  omega

/-- The excluded eigenvalue of a gate, for every `N`, through its absolute arguments only. -/
theorem sigma_eq_sorted (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (N : ℕ) :
    sigma Γ N = ((((absArgs Γ).map fun a => a / (2 * Real.pi)).map (fun a => 1 - a) +
      (absArgs Γ).map fun a => a / (2 * Real.pi)).sort (· ≥ ·)).getD N 0 := by
  obtain ⟨hP0, hP1, hexp⟩ := spectralLog_isUnitLog Γ hΓ
  exact excluded_of_log_sorted hP0 hP1 hexp N

/-- for `N ≥ n`, the excluded eigenvalue is the `(N - n + 1)`-th largest
absolute principal argument of the gate's eigenvalues, divided by `2π`. -/
theorem sigma_eq_absArgDesc (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (N : ℕ)
    (hN : Fintype.card κ ≤ N) :
    sigma Γ N = absArgDesc Γ (N - Fintype.card κ) / (2 * Real.pi) := by
  have hcard : Multiset.card ((absArgs Γ).map fun a => a / (2 * Real.pi)) = Fintype.card κ := by
    rw [Multiset.card_map, card_absArgs Γ hΓ]
  have hA : ∀ a ∈ (absArgs Γ).map (fun a => a / (2 * Real.pi)), a ≤ 1 / 2 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hb
    rw [div_le_iff₀ (by positivity)]
    linarith [Complex.abs_arg_le_pi z]
  have hmap : ((absArgs Γ).map fun a => a / (2 * Real.pi)).sort (· ≥ ·) =
      ((absArgs Γ).sort (· ≥ ·)).map fun a => a / (2 * Real.pi) := by
    refine (Multiset.map_sort _ _ _ _ fun a _ b _ => ?_).symm
    exact (div_le_div_iff_of_pos_right (by positivity)).symm
  rw [sigma_eq_sorted Γ hΓ N, sort_complement_add _ hA N (by rw [hcard]; exact hN), hcard, hmap,
    getD_map_div, absArgDesc]

/-- The `(m + 1)`-th largest absolute argument is positive exactly when fewer than `n - m`
eigenvalues equal 1. With `m = N - n` this is the source's threshold `N < 2n - k`. -/
theorem absArgDesc_pos_iff (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (m : ℕ) :
    0 < absArgDesc Γ m ↔ m + unitCount Γ < Fintype.card κ := by
  have h1 := sigma_pos_iff Γ hΓ (Fintype.card κ + m)
  have h2 := sigma_eq_absArgDesc Γ hΓ (Fintype.card κ + m) (Nat.le_add_right _ _)
  have h3 := rank_one_sub_add_unitCount Γ hΓ
  rw [Nat.add_sub_cancel_left] at h2
  rw [h2, div_pos_iff_of_pos_right (by positivity)] at h1
  rw [h1]
  omega

end

end Isoholonomic.Frames.IsoholonomicArguments
