import QubitMub.Examples

/-!
# Consistency of the definitions
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate
open scoped ComplexOrder InnerProductSpace

namespace QubitMub

variable {d : ℕ}

/-- The marginal condition makes the parent family a measurement. -/
theorem sum_depolarise (hd : 0 < d) (η : ℝ) (a : Bases d) :
    ∑ i, depolarise η (measurement a) i = 1 := by
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp_rw [depolarise_measurement, Finset.sum_add_distrib, ← Finset.smul_sum, sum_measurement]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    ← add_smul]
  push_cast
  rw [div_mul_cancel₀ _ h0]
  simp

/-- With `η = 0` every pair is jointly measurable. -/
theorem jointlyMeasurable_zero (a b : Bases d) :
    JointlyMeasurable (depolarise 0 (measurement a)) (depolarise 0 (measurement b)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : ∀ c : Bases d, ∀ k, depolarise 0 (measurement c) k =
      ∑ _j : Fin d, (((1 / (d * d) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := fun c k => by
    rw [depolarise_measurement, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ofReal_zero, zero_smul, zero_add]
    congr 1
    push_cast
    field_simp
    simp
  refine ⟨fun _ _ => ((1 / (d * d) : ℝ) : ℂ) • 1, fun _ _ => ?_, fun i => (e a i).symm,
    fun j => (e b j).symm⟩
  have : (0 : ℝ) ≤ 1 / (d * d) := by positivity
  exact PosSemidef.one.smul (by exact_mod_cast this)

/-- Joint measurability is inherited by convex combinations of the noise parameters. -/
theorem jointlyMeasurable_convex {a b : Bases d} {η θ s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : JointlyMeasurable (depolarise η (measurement a)) (depolarise η (measurement b)))
    (h' : JointlyMeasurable (depolarise θ (measurement a)) (depolarise θ (measurement b))) :
    JointlyMeasurable (depolarise (s * η + (1 - s) * θ) (measurement a))
      (depolarise (s * η + (1 - s) * θ) (measurement b)) := by
  obtain ⟨G, hG, hA, hB⟩ := h
  obtain ⟨G', hG', hA', hB'⟩ := h'
  have e : ∀ c : Bases d, ∀ k, (s : ℂ) • depolarise η (measurement c) k +
      ((1 - s : ℝ) : ℂ) • depolarise θ (measurement c) k =
      depolarise (s * η + (1 - s) * θ) (measurement c) k := fun c k => by
    simp_rw [depolarise_measurement, smul_add, smul_smul, ← ofReal_mul]
    rw [add_add_add_comm, ← add_smul, ← add_smul, ← ofReal_add, ← ofReal_add]
    congr 3
    ring
  refine ⟨fun i j => (s : ℂ) • G i j + ((1 - s : ℝ) : ℂ) • G' i j, fun i j => ?_, fun i => ?_,
    fun j => ?_⟩
  · have h1 : (0 : ℂ) ≤ (s : ℂ) := by exact_mod_cast hs0
    have h2 : (0 : ℂ) ≤ ((1 - s : ℝ) : ℂ) := by
      have : 0 ≤ 1 - s := by linarith
      exact_mod_cast this
    exact ((hG i j).smul h1).add ((hG' i j).smul h2)
  · rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hA, hA', e]
  · rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hB, hB', e]

/-- Joint measurability is monotone in the noise: less visibility keeps it. -/
theorem jointlyMeasurable_mono {a b : Bases d} {η θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ η)
    (h : JointlyMeasurable (depolarise η (measurement a)) (depolarise η (measurement b))) :
    JointlyMeasurable (depolarise θ (measurement a)) (depolarise θ (measurement b)) := by
  rcases eq_or_lt_of_le (h0.trans h1) with hη | hη
  · obtain rfl : θ = η := by linarith
    exact h
  · have k := jointlyMeasurable_convex (s := θ / η) (by positivity) ((div_le_one hη).2 h1) h
      (jointlyMeasurable_zero a b)
    rwa [div_mul_cancel₀ _ hη.ne', mul_zero, add_zero] at k

/-- A basis is jointly measurable with itself without noise. -/
theorem jointlyMeasurable_self (a : Bases d) :
    JointlyMeasurable (depolarise 1 (measurement a)) (depolarise 1 (measurement a)) := by
  have e : ∀ i, depolarise 1 (measurement a) i = measurement a i := fun i => by
    rw [depolarise_measurement]
    simp
  refine ⟨fun i j => if i = j then measurement a i else 0, fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · beta_reduce
    split_ifs
    · exact posSemidef_measurement a i
    · exact PosSemidef.zero
  · rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i), e]
  · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j), e]

/-- Without noise, joint measurability forces every overlap to be `0` or of modulus `1`: the bases
agree up to phases and a permutation. -/
theorem overlap_of_jointlyMeasurable_one {a b : Bases d}
    (h : JointlyMeasurable (depolarise 1 (measurement a)) (depolarise 1 (measurement b)))
    (i j : Fin d) : ⟪a i, b j⟫_ℂ = 0 ∨ ‖⟪a i, b j⟫_ℂ‖ = 1 := by
  have e : ∀ (c : Bases d) i, depolarise 1 (measurement c) i = measurement c i := fun c i => by
    rw [depolarise_measurement]
    simp
  obtain ⟨G, hG, hA, hB⟩ := h
  simp_rw [e] at hA hB
  rw [← overlap_eq_inner]
  by_cases hz : overlap a b i j = 0
  · exact Or.inl hz
  right
  -- `G k j` kills `a i` for `k ≠ i`
  have kill : ∀ k l m, l ≠ k → G k m *ᵥ (a l).ofLp = 0 := fun k l m hlk => by
    have hs : ∑ n, star (a l).ofLp ⬝ᵥ (G k n *ᵥ (a l).ofLp) = 0 := by
      rw [← dotProduct_sum, ← sum_mulVec, hA, measurement_mulVec, coord_self, if_neg hlk.symm,
        zero_smul, dotProduct_zero]
    have hn := (Finset.sum_eq_zero_iff_of_nonneg fun n _ =>
      (hG k n).dotProduct_mulVec_nonneg (a l).ofLp).1 hs m (Finset.mem_univ m)
    exact ((hG k m).dotProduct_mulVec_zero_iff _).1 hn
  have hkey : ∀ k, k ≠ i → overlap a b k j = 0 := fun k hk => by
    have h1 : measurement b j *ᵥ (a i).ofLp = G i j *ᵥ (a i).ofLp := by
      rw [← hB, sum_mulVec]
      exact Finset.sum_eq_single i (fun l _ hl => kill l i j hl.symm) (by simp)
    have h2 := congrArg (fun y => star (a k).ofLp ⬝ᵥ y) h1
    simp only [measurement_mulVec, dotProduct_smul, smul_eq_mul] at h2
    have h3 : star (a k).ofLp ⬝ᵥ (G i j *ᵥ (a i).ofLp) = 0 := by
      rw [dotProduct_mulVec, ← (hG i j).isHermitian.eq, ← star_mulVec, kill i k j hk, star_zero,
        zero_dotProduct]
    rw [h3, coord_basis, ← overlap_conj a b i j] at h2
    rcases mul_eq_zero.1 h2 with h4 | h4
    · exact absurd ((map_eq_zero _).1 h4) hz
    · exact h4
  have hb := coord_change a b (b j).ofLp j
  rw [coord_self, if_pos rfl, Finset.sum_eq_single i (fun k _ hk => by
    rw [coord_basis, hkey k hk, mul_zero]) (by simp), coord_basis, mul_comm, mul_conj] at hb
  have hb' : normSq (overlap a b i j) = 1 := by exact_mod_cast hb.symm
  rw [normSq_eq_norm_sq] at hb'
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hb'

/-- The robustness of a basis with itself is `1`, the largest possible value. -/
theorem robustness_self (a : Bases d) : robustness (measurement a) (measurement a) = 1 :=
  le_antisymm (csSup_le ⟨1, zero_le_one, le_rfl, jointlyMeasurable_self a⟩ fun _ h => h.2.1)
    (le_csSup (bddAbove_set _ _) ⟨zero_le_one, le_rfl, jointlyMeasurable_self a⟩)

/-- The least value of `Statement` is not the value of every pair. -/
theorem qMUBValue_lt_one (hd : 0 < d) : qMUBValue d < 1 := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h : √2 / (d + √2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  rw [qMUBValue]
  linarith

/-- The hypotheses of `Statement` are satisfiable. -/
theorem statement_witness : (∃ _ _ : Bases 3, True) ∧
    ∃ a b : Bases 3, ∃ _ : IsQMUB a b, True := by
  obtain ⟨a, b, h⟩ := exists_isQMUB
  exact ⟨⟨a, b, trivial⟩, a, b, h, trivial⟩

/-- The hypotheses of `StatementEvery` are satisfiable; see `exists_oneLarge_four` and
`exists_twoLarge_five` for large overlaps different from `1`. -/
theorem statementEvery_witness :
    (∃ (d : ℕ) (a b : Bases d) (i₀ j₀ : Fin d),
      ∃ _ : ∀ i j, ¬(i = i₀ ∧ j = j₀) → ‖⟪a i, b j⟫_ℂ‖ ≤ 697 / 1000, True) ∧
    ∃ (d : ℕ) (a b : Bases d) (i₀ i₁ j₀ j₁ : Fin d), ∃ _ : i₀ ≠ i₁, ∃ _ : j₀ ≠ j₁,
      ∃ _ : 1 / √2 ≤ ‖⟪a i₀, b j₀⟫_ℂ‖, ∃ _ : 1 / √2 ≤ ‖⟪a i₁, b j₁⟫_ℂ‖,
      ∃ _ : ∀ i j, ¬(i = i₀ ∧ j = j₀) → ¬(i = i₁ ∧ j = j₁) → ‖⟪a i, b j⟫_ℂ‖ ≤ 681 / 1000,
      True := by
  obtain ⟨a, b, -, -, h⟩ := exists_oneLarge_four
  obtain ⟨a', b', k1, k2, -, -, k5⟩ := exists_twoLarge_five
  exact ⟨⟨4, a, b, 0, 0, h, trivial⟩, 5, a', b', 0, 1, 0, 1, by decide, by decide, k1.le, k2.le,
    k5, trivial⟩

end QubitMub
