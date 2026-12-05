import EquiangularSeventh.Perron

/-!
# An explicit code with all inner products `+1/7`

For every `n ≥ 1129` the vectors `v_i = √(6/7) e_{i+1} + √(1/7) e_0` in `ℝ^(n+1)` form a
`{±1/7}`-code with all inner products `+1/7`; with all signs `+1` the Gram form has the
nonnegative maximiser `1/√n` (Cauchy–Schwarz), and the graph of negative pairs is empty, hence
triangle-free.
-/

namespace EquiangularSeventh.Unconnected

open Matrix Module Finset GramBridge KClass
open scoped InnerProductSpace

/-- A code all of whose inner products are `+1/7` is Perron and has no negative pairs. -/
theorem perron_of_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : V → E) (hin : ∀ i j, ⟪v i, v j⟫_ℝ = 1 / 7 + if i = j then 6 / 7 else 0) :
    PerronCode v ∧ TriFree (negGraph v) := by
  have hW : ∀ z : V → ℝ, ⟪W v z, W v z⟫_ℝ = (∑ i, z i) ^ 2 / 7 + 6 / 7 * ∑ i, z i ^ 2 := by
    intro z
    rw [inner_W_left]
    have : ∀ i, z i * ⟪v i, W v z⟫_ℝ = z i * (∑ j, z j) / 7 + 6 / 7 * z i ^ 2 := by
      intro i
      rw [inner_W_right]
      simp only [hin, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rw [← Finset.sum_mul]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card V) ^ 2 = Fintype.card V := Real.sq_sqrt hn0.le
  have hs0 : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr hn0
  refine ⟨⟨fun _ => (Real.sqrt (Fintype.card V))⁻¹, fun _ => by positivity, ?_, ?_⟩, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow, hs]
    field_simp
  · intro z
    rw [hW, hW]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
    have hx1 : ∑ _i : V, (Real.sqrt (Fintype.card V))⁻¹ ^ 2 = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow, hs]
      field_simp
    have hx2 : (∑ _i : V, (Real.sqrt (Fintype.card V))⁻¹) ^ 2 = Fintype.card V := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_pow, inv_pow, hs]
      field_simp
    rw [hx1, hx2]
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (z i)]
  · intro a b c h1 _ _
    have h := h1.2
    rw [hin, if_neg h1.1] at h
    norm_num at h

/-- The explicit code `v_i = √(6/7) e_{i+1} + √(1/7) e_0` in `ℝ^(n+1)`. -/
noncomputable def wv (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  Real.sqrt (6 / 7) • EuclideanSpace.single i.succ 1 + Real.sqrt (1 / 7) • EuclideanSpace.single 0 1

theorem inner_ss {m : ℕ} (a b : Fin m) :
    ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)⟫_ℝ =
      if a = b then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

theorem wv_inner (n : ℕ) (i j : Fin n) :
    ⟪wv n i, wv n j⟫_ℝ = 1 / 7 + if i = j then 6 / 7 else 0 := by
  have ha : Real.sqrt (6 / 7) * Real.sqrt (6 / 7) = 6 / 7 := Real.mul_self_sqrt (by norm_num)
  have hb : Real.sqrt (1 / 7) * Real.sqrt (1 / 7) = 1 / 7 := Real.mul_self_sqrt (by norm_num)
  simp only [wv, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_ss, Fin.succ_inj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, if_false, if_true,
    mul_zero, mul_one, add_zero, zero_add]
  by_cases h : i = j
  · simp only [h, if_true]
    linarith
  · simp only [h, if_false]
    linarith

/-- **Satisfiability witness** for the hypotheses of `rung_statement`, for every `n ≥ 1129`. -/
theorem rung_statement_hyps (n : ℕ) (hn : 1129 ≤ n) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin (n + 1)), IsCode v ∧
      ∃ σ : Fin n → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ PerronCode (fun i => σ i • v i) ∧
        TriFree (negGraph (fun i => σ i • v i)) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcode : IsCode (wv n) := by
    refine ⟨fun i => ?_, fun i j hij => Or.inl ?_⟩
    · rw [wv_inner, if_pos rfl]
      norm_num
    · rw [wv_inner, if_neg hij]
      norm_num
  refine ⟨wv n, hcode, fun _ => 1, fun _ => Or.inl rfl, ?_⟩
  simp only [one_smul]
  exact perron_of_pos (wv n) (wv_inner n)

end EquiangularSeventh.Unconnected
