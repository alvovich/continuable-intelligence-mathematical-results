import Isoholonomic.Frames.ExactMinimum.ExactLengthStatement
import Isoholonomic.Frames.IsoholonomicArguments

/-! # The exact threshold `N = 2n - k`

The paragraph after Theorem 1 of the note: the pair sum in the exact formula is empty for
`d ≥ m` and positive for `0 < d < m`, where `m` is the number of nonidentity eigenvalues.
Since `m = n - k`, the formula equals the classical value exactly when `N ≥ 2n - k`. -/

namespace Isoholonomic.ExactLength

open Matrix Isoholonomic.Frames
open scoped BigOperators ComplexOrder

/-- The single-phase part of the exact formula, divided by `4π²`. -/
noncomputable def singleSum (q : List ℝ) : ℝ :=
  ∑ i : Fin q.length, q[i] * (1 - q[i])

/-- The pair correction of the exact formula, divided by `4π²`: the pairs `i < j` with
`i ≡ j (mod d)`, zero-based indices. -/
noncomputable def pairSum (d : ℕ) (q : List ℝ) : ℝ :=
  ∑ i : Fin q.length, ∑ j : Fin q.length,
    if i < j ∧ i.val % d = j.val % d then q[i] * (1 - q[j]) else 0

theorem candidateSq_eq_single_add_pair (d : ℕ) (q : List ℝ) :
    candidateSq d q = 4 * Real.pi ^ 2 * (singleSum q + pairSum d q) := rfl

/-- The pair sum is empty when `d ≥ m`. -/
theorem pairSum_eq_zero_of_length_le {d : ℕ} {q : List ℝ} (hd : q.length ≤ d) :
    pairSum d q = 0 := by
  unfold pairSum
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  rintro ⟨hij, hmod⟩
  have hi : i.val < d := lt_of_lt_of_le i.isLt hd
  have hj : j.val < d := lt_of_lt_of_le j.isLt hd
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
  exact (ne_of_lt (Fin.lt_def.mp hij)) hmod

/-- The pair sum is positive when `0 < d < m` and all phases lie in `(0, 1)`. -/
theorem pairSum_pos_of_lt_length {d : ℕ} {q : List ℝ} (hd0 : 0 < d) (hd : d < q.length)
    (hq : ∀ x ∈ q, 0 < x ∧ x < 1) : 0 < pairSum d q := by
  have hmem (i : Fin q.length) : 0 < q[i] ∧ q[i] < 1 := hq _ (List.getElem_mem _)
  have hterm (i j : Fin q.length) :
      0 ≤ (if i < j ∧ i.val % d = j.val % d then q[i] * (1 - q[j]) else 0) := by
    split_ifs
    · exact mul_nonneg (hmem i).1.le (by linarith [(hmem j).2])
    · exact le_refl 0
  let i0 : Fin q.length := ⟨0, by omega⟩
  let j0 : Fin q.length := ⟨d, hd⟩
  have hij : i0 < j0 := Fin.lt_def.mpr hd0
  have hmod : i0.val % d = j0.val % d := by simp [i0, j0]
  have hval : (if i0 < j0 ∧ i0.val % d = j0.val % d then q[i0] * (1 - q[j0]) else 0) =
      q[i0] * (1 - q[j0]) := if_pos ⟨hij, hmod⟩
  have hpos : 0 < q[i0] * (1 - q[j0]) := mul_pos (hmem i0).1 (by linarith [(hmem j0).2])
  unfold pairSum
  calc (0 : ℝ) < q[i0] * (1 - q[j0]) := hpos
    _ = (if i0 < j0 ∧ i0.val % d = j0.val % d then q[i0] * (1 - q[j0]) else 0) := hval.symm
    _ ≤ ∑ j : Fin q.length,
          (if i0 < j ∧ i0.val % d = j.val % d then q[i0] * (1 - q[j]) else 0) :=
        Finset.single_le_sum (fun j _ => hterm i0 j) (Finset.mem_univ j0)
    _ ≤ ∑ i : Fin q.length, ∑ j : Fin q.length,
          (if i < j ∧ i.val % d = j.val % d then q[i] * (1 - q[j]) else 0) :=
        Finset.single_le_sum (f := fun i => ∑ j : Fin q.length,
            (if i < j ∧ i.val % d = j.val % d then q[i] * (1 - q[j]) else 0))
          (fun i _ => Finset.sum_nonneg fun j _ => hterm i j) (Finset.mem_univ i0)

/-- Every entry of the canonical phase list lies in `(0, 1)`. -/
theorem mem_nonunitPhases {κ : Type*} [Fintype κ] [DecidableEq κ] {Γ : Matrix κ κ ℂ} {x : ℝ}
    (hx : x ∈ nonunitPhases Γ) : 0 < x ∧ x < 1 := by
  rw [nonunitPhases, Multiset.mem_sort, Multiset.mem_filter, Multiset.mem_map] at hx
  obtain ⟨⟨z, -, rfl⟩, hz⟩ := hx
  exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hz), Int.fract_lt_one _⟩

/-- On the unit circle the logarithm parameter vanishes exactly at `1`. -/
theorem phaseParameter_eq_zero_iff {z : ℂ} (hz : ‖z‖ = 1) : phaseParameter z = 0 ↔ z = 1 := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h
    have hpi : 0 < Real.pi := Real.pi_pos
    have harg1 := Complex.neg_pi_lt_arg z
    have harg2 := Complex.arg_le_pi z
    have hm1 : -(Complex.arg z) = (m : ℝ) * (2 * Real.pi) := by
      rw [hm]; field_simp
    have hlo : (-1 : ℝ) < m := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hhi : (m : ℝ) < 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hm0 : m = 0 := by
      have h1 : (-1 : ℤ) < m := by exact_mod_cast hlo
      have h2 : m < (1 : ℤ) := by exact_mod_cast hhi
      omega
    have harg : Complex.arg z = 0 := by
      rw [hm0, Int.cast_zero, zero_mul] at hm1; linarith
    have hpolar := Complex.norm_mul_exp_arg_mul_I z
    rw [harg, hz] at hpolar
    simpa using hpolar.symm
  · rintro rfl
    simp [phaseParameter]

/-- The number of nonidentity phases of a unitary gate is `m = n - k`. -/
theorem length_nonunitPhases {κ : Type*} [Fintype κ] [DecidableEq κ] (Γ : Matrix κ κ ℂ)
    (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) :
    (nonunitPhases Γ).length =
      Fintype.card κ - IsoholonomicArguments.unitCount Γ := by
  obtain ⟨hP0, _, hexp⟩ := IsoholonomicSpectrum.spectralLog_isUnitLog Γ hΓ
  have hroots := IsoholonomicArguments.roots_gate hP0.isHermitian hexp
  have hnorm : ∀ z ∈ Γ.charpoly.roots, ‖z‖ = 1 := by
    intro z hz
    rw [hroots, Multiset.mem_map] at hz
    obtain ⟨j, -, rfl⟩ := hz
    rw [Complex.norm_exp]
    simp
  have hcard : Multiset.card Γ.charpoly.roots = Fintype.card κ := by
    rw [hroots]; simp
  rw [nonunitPhases, Multiset.length_sort, Multiset.filter_map, Multiset.card_map]
  have hfilter : Multiset.filter ((fun q => q ≠ 0) ∘ phaseParameter) Γ.charpoly.roots =
      Multiset.filter (fun z => ¬ (1 = z)) Γ.charpoly.roots := by
    refine Multiset.filter_congr fun z hz => ?_
    simp only [Function.comp, ne_eq, phaseParameter_eq_zero_iff (hnorm z hz)]
    exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
  rw [hfilter, IsoholonomicArguments.unitCount, Multiset.count_eq_card_filter_eq, ← hcard]
  have h := congrArg Multiset.card (Multiset.filter_add_not (fun z => 1 = z) Γ.charpoly.roots)
  rw [Multiset.card_add] at h
  omega

/-- **The exact threshold.** For a unitary gate in positive codimension `d = N - n`, the exact
squared minimum equals the classical value `4π² Σ q_j (1 - q_j)` exactly when
`N ≥ 2n - k`, with `k` the multiplicity of the eigenvalue `1`. -/
theorem candidateSq_eq_single_iff {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ))
    (hdim : Fintype.card κ < Fintype.card ι) :
    candidateSq (Fintype.card ι - Fintype.card κ) (nonunitPhases Γ) =
        4 * Real.pi ^ 2 * singleSum (nonunitPhases Γ) ↔
      2 * Fintype.card κ ≤ Fintype.card ι + IsoholonomicArguments.unitCount Γ := by
  have hlen := length_nonunitPhases Γ hΓ
  have hk : IsoholonomicArguments.unitCount Γ ≤ Fintype.card κ := by
    have := IsoholonomicArguments.rank_one_sub_add_unitCount Γ hΓ
    omega
  have hpi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  rw [candidateSq_eq_single_add_pair]
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hpos := pairSum_pos_of_lt_length (d := Fintype.card ι - Fintype.card κ)
      (q := nonunitPhases Γ) (by omega) (by omega) fun x hx => mem_nonunitPhases hx
    nlinarith
  · intro h
    rw [pairSum_eq_zero_of_length_le (by omega), add_zero]

end Isoholonomic.ExactLength
