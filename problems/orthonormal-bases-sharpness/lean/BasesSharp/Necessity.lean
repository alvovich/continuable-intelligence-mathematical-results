import BasesSharp.Bound

set_option autoImplicit false

/-!
# Necessity: in the case of equality all blocks have the same size
-/

namespace BasesSharp

open scoped InnerProductSpace

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {ι : Type} [Fintype ι] {L : ℕ}

/-- The block sizes of a linearly dependent set of columns. -/
theorem exists_blocks (B : Fin L → OrthonormalBasis ι 𝕜 E) {μ : ℝ}
    (hμ : IsCoherence 𝕜 (union B) μ) {s : Finset (Fin L × ι)}
    (hdep : ¬ LinearIndependent 𝕜 fun c : s => union B c) :
    0 ≤ μ ∧ ∃ m : Fin L → ℕ, ∑ l, m l = s.card ∧ ∑ l, 1 / (1 + μ * m l) ≤ (L : ℝ) - 1 := by
  classical
  have hμ0 : 0 ≤ μ := by
    obtain ⟨c, c', -, h⟩ := hμ.1
    rw [h]; positivity
  have hμle : ∀ l l' i i', l ≠ l' → ‖⟪B l i, B l' i'⟫_𝕜‖ ≤ μ := fun l l' i i' h =>
    hμ.2 ⟨(l, i), (l', i'), fun h' => h (congrArg Prod.fst h'), rfl⟩
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, ⟨c0, hc0⟩⟩ := hdep
  let G : Fin L → ι → 𝕜 := fun l i => if h : (l, i) ∈ s then g ⟨(l, i), h⟩ else 0
  have hker : ∑ l, ∑ i, G l i • B l i = 0 := by
    have h1 : ∑ c : s, g c • union B c = ∑ p ∈ s, G p.1 p.2 • B p.1 p.2 := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun c _ => ?_
      have : G c.1.1 c.1.2 = g c := dif_pos c.2
      rw [this]
      rfl
    rw [← Fintype.sum_prod_type' (f := fun l i => G l i • B l i), ← hg, h1]
    refine (Finset.sum_subset (Finset.subset_univ s) fun p _ hp => ?_).symm
    have : G p.1 p.2 = 0 := dif_neg hp
    rw [this, zero_smul]
  refine ⟨hμ0, fun l => (Finset.univ.filter fun i => (l, i) ∈ s).card, ?_, ?_⟩
  · have h1 : s.card = ∑ p : Fin L × ι, if p ∈ s then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp
    rw [h1, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun l _ => Finset.card_filter _ _
  · have hne : ∃ l i, G l i ≠ 0 := by
      refine ⟨c0.1.1, c0.1.2, ?_⟩
      have : G c0.1.1 c0.1.2 = g c0 := dif_pos c0.2
      rw [this]
      exact hc0
    exact uncertainty B hμ0 hμle hker hne fun l =>
      ⟨Finset.univ.filter fun i => (l, i) ∈ s, le_rfl, fun i hi =>
        dif_neg fun h => hi (by simpa using h)⟩

/-- The sum of squares behind the inequality of the means. -/
theorem blocks_inequality (hL : 2 ≤ L) {μ : ℝ} (hμ0 : 0 ≤ μ) {m : Fin L → ℕ}
    (hm : ∑ l, 1 / (1 + μ * m l) ≤ (L : ℝ) - 1) :
    ∑ l, (1 - ((L : ℝ) - 1) / L * (1 + μ * m l)) ^ 2 / (1 + μ * m l) ≤
      ((L : ℝ) - 1) ^ 2 / L ^ 2 * (μ * ((∑ l, m l : ℕ) : ℝ) - L / (L - 1)) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : (L : ℝ) - 1 ≠ 0 := by linarith
  have hL0 : (L : ℝ) ≠ 0 := by linarith
  have h1 : ∀ l, (1 - ((L : ℝ) - 1) / L * (1 + μ * m l)) ^ 2 / (1 + μ * m l) =
      1 / (1 + μ * m l) - 2 * (((L : ℝ) - 1) / L) +
        (((L : ℝ) - 1) / L) ^ 2 * (1 + μ * m l) := fun l => by
    have : 0 < 1 + μ * m l := by positivity
    field_simp
    ring
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  have h2 : ((L : ℝ) - 1) ^ 2 / L ^ 2 * (μ * ∑ l, (m l : ℝ) - L / (L - 1)) =
      (L - 1) - L * (2 * (((L : ℝ) - 1) / L)) +
        (((L : ℝ) - 1) / L) ^ 2 * (L + μ * ∑ l, (m l : ℝ)) := by
    field_simp
    ring
  rw [h2]
  linarith

/-- The bound for every linearly dependent set of columns. -/
theorem le_coherence_mul_card (hL : 2 ≤ L) (B : Fin L → OrthonormalBasis ι 𝕜 E) {μ : ℝ}
    (hμ : IsCoherence 𝕜 (union B) μ) {s : Finset (Fin L × ι)}
    (hdep : ¬ LinearIndependent 𝕜 fun c : s => union B c) :
    1 + 1 / ((L : ℝ) - 1) ≤ μ * s.card := by
  obtain ⟨hμ0, m, hsum, hm⟩ := exists_blocks B hμ hdep
  have h := blocks_inequality hL hμ0 hm
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : 0 < (L : ℝ) - 1 := by linarith
  have h0 : 0 ≤ ((L : ℝ) - 1) ^ 2 / L ^ 2 * (μ * ((∑ l, m l : ℕ) : ℝ) - L / (L - 1)) :=
    le_trans (Finset.sum_nonneg fun l _ => by positivity) h
  have h1 := (mul_nonneg_iff_of_pos_left (by positivity)).1 h0
  rw [hsum] at h1
  have h5 : 1 + 1 / ((L : ℝ) - 1) = L / (L - 1) := by
    field_simp
    ring
  rw [h5]
  linarith

/-- Equality forces the coherence `1 / ((L - 1) m)`. -/
theorem exists_of_attains (hL : 2 ≤ L) (B : Fin L → OrthonormalBasis ι 𝕜 E) {z : ℕ} {μ : ℝ}
    (hz : IsSpark 𝕜 (union B) z) (hμ : IsCoherence 𝕜 (union B) μ)
    (heq : μ * z = 1 + 1 / ((L : ℝ) - 1)) :
    ∃ m : ℕ, 0 < m ∧ z = L * m ∧ μ = 1 / (((L : ℝ) - 1) * m) := by
  obtain ⟨s, hs, hdep⟩ := hz.1
  obtain ⟨hμ0, m, hsum, hm⟩ := exists_blocks B hμ hdep
  have h := blocks_inequality hL hμ0 hm
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : 0 < (L : ℝ) - 1 := by linarith
  have h5 : 1 + 1 / ((L : ℝ) - 1) = L / (L - 1) := by
    field_simp
    ring
  rw [hsum, hs, heq, h5, sub_self, mul_zero] at h
  have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => by positivity).1
    (le_antisymm h (Finset.sum_nonneg fun l _ => by positivity))
  have hb : ∀ l, μ * m l = 1 / ((L : ℝ) - 1) := by
    intro l
    have h1 := hz0 l (Finset.mem_univ l)
    have hp : 0 < 1 + μ * m l := by positivity
    have h2 : 1 - ((L : ℝ) - 1) / L * (1 + μ * m l) = 0 := by
      have := (div_eq_zero_iff.1 h1).resolve_right hp.ne'
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h3 : 1 + μ * m l = L / (L - 1) := by
      have hL0 : (0 : ℝ) < L := by linarith
      rw [eq_div_iff hd.ne']
      field_simp at h2
      linarith
    rw [eq_div_iff hd.ne']
    rw [eq_div_iff hd.ne'] at h3
    linarith
  have hμ1 : 0 < μ := by
    rcases hμ0.eq_or_lt with h0 | h0
    · have := hb ⟨0, by omega⟩
      rw [← h0, zero_mul] at this
      have h6 : 0 < 1 / ((L : ℝ) - 1) := by positivity
      linarith
    · exact h0
  have hall : ∀ l, m l = m ⟨0, by omega⟩ := fun l => by
    have : μ * m l = μ * m ⟨0, by omega⟩ := by rw [hb, hb]
    exact_mod_cast mul_left_cancel₀ hμ1.ne' this
  refine ⟨m ⟨0, by omega⟩, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (m ⟨0, by omega⟩) with h0 | h0
    · have := hb ⟨0, by omega⟩
      rw [h0, Nat.cast_zero, mul_zero] at this
      have h6 : 0 < 1 / ((L : ℝ) - 1) := by positivity
      linarith
    · exact h0
  · rw [← hs, ← hsum]
    simp [hall]
  · have h6 := hb ⟨0, by omega⟩
    have hm0 : (m ⟨0, by omega⟩ : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h6
      have : 0 < 1 / ((L : ℝ) - 1) := by positivity
      linarith
    rw [eq_div_iff (mul_ne_zero hd.ne' hm0)]
    rw [eq_div_iff hd.ne'] at h6
    linarith

end BasesSharp
