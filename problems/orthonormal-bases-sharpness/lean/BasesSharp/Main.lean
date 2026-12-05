import BasesSharp.Blocks

set_option autoImplicit false

/-!
# When the bound is sharp
-/

namespace BasesSharp

open scoped InnerProductSpace

section Stage

variable {ι : Type} [Fintype ι] {L m : ℕ}

/-- After `k` steps each basis contains the first `k` vectors of its block, and all other inner
products are small. -/
def Stage (s : Fin L → Fin m → EuclideanSpace ℝ ι)
    (B : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (idx : Fin m → ι) (k : ℕ) (ε : ℝ) :
    Prop :=
  (∀ l (j : Fin m), (j : ℕ) < k → B l (idx j) = s l j) ∧
  (∀ l l' j i, (∀ j' : Fin m, (j' : ℕ) < k → i ≠ idx j') → |⟪s l' j, B l i⟫_ℝ| ≤ 2 * ε) ∧
  ∀ l l' i i', l ≠ l' → (∀ j' : Fin m, (j' : ℕ) < k → i ≠ idx j') →
    (∀ j' : Fin m, (j' : ℕ) < k → i' ≠ idx j') → |⟪B l i, B l' i'⟫_ℝ| ≤ ε

variable {s : Fin L → Fin m → EuclideanSpace ℝ ι} {idx : Fin m → ι}

theorem Stage.step (hs : ∀ l, Orthonormal ℝ (s l)) (hidx : Function.Injective idx)
    {B : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)} {k : ℕ} {ε : ℝ} (hk : k < m)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (H : Stage s B idx k ε) :
    ∃ B' : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι), Stage s B' idx (k + 1) (81 * ε) := by
  obtain ⟨h1, h2, h3⟩ := H
  let jk : Fin m := ⟨k, hk⟩
  have hnew : ∀ j' : Fin m, (j' : ℕ) < k → idx jk ≠ idx j' := fun j' hj' h => by
    have := hidx h
    rw [← this] at hj'
    exact lt_irrefl _ hj'
  have hold : ∀ {i : ι}, (∀ j' : Fin m, (j' : ℕ) < k + 1 → i ≠ idx j') →
      ∀ j' : Fin m, (j' : ℕ) < k → i ≠ idx j' := fun h j' hj' => h j' (by omega)
  have hf1 : ∀ l, ‖B l (idx jk)‖ = 1 := fun l => (B l).orthonormal.1 _
  have hs1 : ∀ l j, ‖s l j‖ = 1 := fun l j => (hs l).1 j
  have hfs : ∀ l, |⟪B l (idx jk), s l jk⟫_ℝ| ≤ 2 * ε := fun l => by
    rw [real_inner_comm]
    exact h2 l l jk (idx jk) hnew
  have hne : ∀ l, B l (idx jk) ≠ s l jk := fun l h => by
    have h4 := hfs l
    rw [h, real_inner_self_eq_norm_sq, hs1] at h4
    norm_num at h4
    linarith
  have hcoef : ∀ l i, (∀ j' : Fin m, (j' : ℕ) < k + 1 → i ≠ idx j') →
      |2 * (⟪B l (idx jk) - s l jk, B l i⟫_ℝ / ‖B l (idx jk) - s l jk‖ ^ 2)| ≤ 4 * ε :=
    fun l i hi => abs_coeff_le (hf1 l) (hs1 l jk) hε1 (hfs l)
      ((B l).orthonormal.2 (hi jk (Nat.lt_succ_self k)).symm) (h2 l l jk i (hold hi))
  let B' : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := fun l =>
    (B l).map (ℝ ∙ (B l (idx jk) - s l jk))ᗮ.reflection
  have hB : ∀ l i, B' l i = refl (B l (idx jk)) (s l jk) (B l i) := fun l i => by
    simp only [B']
    rw [OrthonormalBasis.map_apply, refl_eq]
  refine ⟨B', fun l j hj => ?_, fun l l' j i hi => ?_, fun l l' i i' hl hi hi' => ?_⟩
  · rw [hB]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
    · rw [h1 l j hj']
      have h4 : ⟪B l (idx jk) - s l jk, s l j⟫_ℝ = 0 := by
        have h5 : ⟪B l (idx jk), s l j⟫_ℝ = 0 := by
          rw [← h1 l j hj']
          exact (B l).orthonormal.2 (hnew j hj')
        have h6 : ⟪s l jk, s l j⟫_ℝ = 0 := (hs l).2 fun h => by
          rw [← h] at hj'
          exact lt_irrefl _ hj'
        rw [inner_sub_left, h5, h6, sub_zero]
      rw [refl, h4, zero_div, mul_zero, zero_smul, sub_zero]
    · have : j = jk := Fin.ext hj'
      rw [this]
      exact refl_self (hf1 l) (hs1 l jk) (hne l)
  · rw [hB]
    have := abs_inner_simplex_le (hf1 l) (hs1 l' j) (hs1 l jk) hε (hcoef l i hi)
      (h2 l l' j i (hold hi))
    linarith
  · rw [hB, hB]
    exact abs_inner_refl_le (hf1 l) (hf1 l') (hs1 l jk) (hs1 l' jk) ((B l).orthonormal.1 i)
      ((B l').orthonormal.1 i') hε (by linarith) (hcoef l i hi) (hcoef l' i' hi')
      (h3 l l' i i' hl (hold hi) (hold hi'))

theorem Stage.iterate (hs : ∀ l, Orthonormal ℝ (s l)) (hidx : Function.Injective idx)
    {B : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)} {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : 81 ^ m * ε ≤ 1 / 4) (H : Stage s B idx 0 ε) :
    ∀ k ≤ m, ∃ B' : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι),
      Stage s B' idx k (81 ^ k * ε) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨B, by simpa using H⟩
  | succ k ih =>
    intro hk
    obtain ⟨B', hB'⟩ := ih (by omega)
    have h1 : (81 : ℝ) ^ k * ε ≤ 1 / 4 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hε) hε1
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨B'', hB''⟩ := hB'.step hs hidx (by omega) (by positivity) h1
    refine ⟨B'', ?_⟩
    have : (81 : ℝ) ^ (k + 1) * ε = 81 * (81 ^ k * ε) := by ring
    rwa [this]

end Stage

/-- A criterion: bases with a common block of indices, whose vectors have zero sum, and inner
products between different bases bounded by `1 / ((L - 1) m)`, with equality for some pair. -/
theorem attainsWith_of_blocks {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {L m : ℕ} (hL : 3 ≤ L)
    (hm : 0 < m) (B : Fin L → OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (idx : Fin m → ι)
    (hidx : Function.Injective idx) (hsum : ∑ l, ∑ j, B l (idx j) = 0)
    (heq : ∃ l l' i i', l ≠ l' ∧ ‖⟪B l i, B l' i'⟫_𝕜‖ = 1 / (((L : ℝ) - 1) * m))
    (hle : ∀ l l' i i', l ≠ l' → ‖⟪B l i, B l' i'⟫_𝕜‖ ≤ 1 / (((L : ℝ) - 1) * m)) :
    AttainsWith 𝕜 L (1 / (((L : ℝ) - 1) * m)) := by
  classical
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < L - 1 := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcoh : IsCoherence 𝕜 (union B) (1 / (((L : ℝ) - 1) * m)) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨l, l', i, i', hl, h⟩ := heq
      exact ⟨(l, i), (l', i'), fun h' => hl (congrArg Prod.fst h'), h.symm⟩
    · rintro r ⟨⟨l, i⟩, ⟨l', i'⟩, hne, rfl⟩
      by_cases hl : l = l'
      · subst hl
        have hi : i ≠ i' := fun h => hne (by rw [h])
        simp only [union]
        rw [(B l).orthonormal.2 hi, norm_zero]
        positivity
      · exact hle l l' i i' hl
  refine ⟨ι, inferInstance, B, L * m, ⟨?_, ?_⟩, hcoh, ?_⟩
  · let D : Fin L × Fin m → Fin L × ι := fun p => (p.1, idx p.2)
    have hD : Function.Injective D := fun p p' h => by
      have e1 : (D p).1 = (D p').1 := congrArg Prod.fst h
      have e2 : (D p).2 = (D p').2 := congrArg Prod.snd h
      exact Prod.ext e1 (hidx e2)
    refine ⟨Finset.univ.map ⟨D, hD⟩, ?_, fun hli => ?_⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
    · have hmem : ∀ p, D p ∈ (Finset.univ.map ⟨D, hD⟩ : Finset (Fin L × ι)) := fun p => by simp
      have hli2 : LinearIndependent 𝕜 fun p : Fin L × Fin m => B p.1 (idx p.2) := by
        have hcomp := hli.comp (fun p : Fin L × Fin m => (⟨D p, hmem p⟩ :
          (Finset.univ.map ⟨D, hD⟩ : Finset (Fin L × ι)))) fun p p' h =>
            hD (congrArg Subtype.val h)
        have hfun : (fun p : Fin L × Fin m => B p.1 (idx p.2)) =
            (fun c : (Finset.univ.map ⟨D, hD⟩ : Finset (Fin L × ι)) => union B c) ∘
              fun p : Fin L × Fin m => ⟨D p, hmem p⟩ := rfl
        rw [hfun]
        exact hcomp
      have hz : ∑ p : Fin L × Fin m, (fun _ : Fin L × Fin m => (1 : 𝕜)) p • B p.1 (idx p.2) =
          0 := by
        simp only [one_smul]
        rw [Fintype.sum_prod_type]
        exact hsum
      exact one_ne_zero (Fintype.linearIndependent_iff.1 hli2 _ hz (⟨0, by omega⟩, ⟨0, hm⟩))
  · rintro k ⟨s, rfl, hdep⟩
    have h := le_coherence_mul_card (by omega) B hcoh hdep
    have h5 : 1 + 1 / ((L : ℝ) - 1) = L / (L - 1) := by
      field_simp
      ring
    rw [h5, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hpos (by positivity)] at h
    have h6 : (L : ℝ) * m ≤ s.card := by
      have : ((L : ℝ) - 1) * (L * m) ≤ (L - 1) * s.card := by linarith
      exact le_of_mul_le_mul_left this hpos
    exact_mod_cast h6
  · push_cast
    field_simp
    ring

/-- The real construction with blocks of size `m`. -/
theorem exists_real_blocks {L m : ℕ} (hL : 3 ≤ L) (hm : 0 < m) :
    ∃ (ι : Type) (_ : Fintype ι) (idx : Fin m → ι)
      (B : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)), Function.Injective idx ∧
      ∑ l, ∑ j, B l (idx j) = 0 ∧
      (∃ l l' i i', l ≠ l' ∧ |⟪B l i, B l' i'⟫_ℝ| = 1 / (((L : ℝ) - 1) * m)) ∧
      ∀ l l' i i', l ≠ l' → |⟪B l i, B l' i'⟫_ℝ| ≤ 1 / (((L : ℝ) - 1) * m) := by
  classical
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < L - 1 := by linarith
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let r := 4 * 81 ^ m * L * m
  have hr0 : r ≠ 0 := by positivity
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 r) = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 r hr0]
  have hbig : 4 * 81 ^ m * L * m ≤ Fintype.card (GaloisField 2 r) := by
    rw [hcard]; exact Nat.lt_two_pow_self.le
  have hLm : L * m ≤ Fintype.card (GaloisField 2 r) := by
    refine le_trans ?_ hbig
    have h1 : 1 ≤ 4 * 81 ^ m := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 := Nat.mul_le_mul_right (L * m) h1
    rw [one_mul, ← mul_assoc] at h2
    exact h2
  obtain ⟨χ, hχ⟩ := exists_real_char (GaloisField 2 r)
  obtain ⟨t, ht⟩ := exists_no_root (F := GaloisField 2 r)
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α := Fin L) (β := GaloisField 2 r)
    (by rw [Fintype.card_fin]; nlinarith)
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le (α := Fin L × Fin m)
    (β := GaloisField 2 r) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := GaloisField 2 r)
    (by rw [Fintype.card_fin]; nlinarith)
  choose B0 hB0 using fun a : GaloisField 2 r => exists_basis hχ t a
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 / Fintype.card (GaloisField 2 r) := ⟨_, rfl⟩
  have hq : (4 : ℝ) * 81 ^ m * L * m ≤ Fintype.card (GaloisField 2 r) := by exact_mod_cast hbig
  have hq0 : (0 : ℝ) < Fintype.card (GaloisField 2 r) := lt_of_lt_of_le (by positivity) hq
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hεm : 2 * (81 ^ m * ε) ≤ 1 / (L * m) := by
    rw [hε, le_div_iff₀ (by positivity)]
    have h1 : 2 * (81 ^ m * (2 / (Fintype.card (GaloisField 2 r) : ℝ))) * (L * m) =
        (4 * 81 ^ m * L * m) / Fintype.card (GaloisField 2 r) := by
      field_simp
      ring
    rw [h1, div_le_one hq0]
    exact hq
  have hLm1 : 1 / ((L : ℝ) * m) ≤ 1 / (((L : ℝ) - 1) * m) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hLm3 : 1 / ((L : ℝ) * m) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  -- the block vectors
  let e : Fin L × Fin m → EuclideanSpace ℝ (GaloisField 2 r × GaloisField 2 r) := fun p =>
    EuclideanSpace.single (x p, 0) 1
  have he : Orthonormal ℝ e := by
    have h := (EuclideanSpace.basisFun (GaloisField 2 r × GaloisField 2 r) ℝ).orthonormal.comp
      (fun p : Fin L × Fin m => (x p, (0 : GaloisField 2 r))) fun i j h =>
        x.injective (congrArg Prod.fst h)
    have h2 : e = (EuclideanSpace.basisFun (GaloisField 2 r × GaloisField 2 r) ℝ) ∘
        fun p : Fin L × Fin m => (x p, (0 : GaloisField 2 r)) := by
      funext p
      simp [e]
    rw [h2]
    exact h
  let s : Fin L → Fin m → EuclideanSpace ℝ (GaloisField 2 r × GaloisField 2 r) := fun l j =>
    ∑ p, bcoef L m (l, j) p • e p
  have hss : ∀ l l' j j', ⟪s l j, s l' j'⟫_ℝ =
      if l = l' then (if j = j' then 1 else 0) else -(1 / (((L : ℝ) - 1) * m)) := by
    intro l l' j j'
    rw [← sum_bcoef_mul hL hm (l, j) (l', j')]
    have := he.inner_sum (bcoef L m (l, j)) (bcoef L m (l', j')) Finset.univ
    simpa [s] using this
  have hsorth : ∀ l, Orthonormal ℝ (s l) := fun l => by
    rw [orthonormal_iff_ite]
    intro j j'
    rw [hss, if_pos rfl]
  have hvs : ∀ l j c d, |⟪s l j, vec χ t c d⟫_ℝ| ≤ 2 * ε := by
    intro l j c d
    simp only [s]
    rw [sum_inner]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ p, |⟪bcoef L m (l, j) p • e p, vec χ t c d⟫_ℝ| =
        |bcoef L m (l, j) p| * (1 / Fintype.card (GaloisField 2 r)) := fun p => by
      rw [real_inner_smul_left, abs_mul, real_inner_comm]
      congr 1
      exact norm_inner_single χ t c d (x p, 0)
    simp only [h1]
    rw [← Finset.sum_mul]
    have h2 := mul_le_mul_of_nonneg_right (sum_abs_bcoef hL hm (l, j))
      (by positivity : (0 : ℝ) ≤ 1 / Fintype.card (GaloisField 2 r))
    refine h2.trans (le_of_eq ?_)
    rw [hε]
    ring
  let idx : Fin m → GaloisField 2 r × GaloisField 2 r := fun j => (b j, 0)
  have hidx : Function.Injective idx := fun j j' h => b.injective (congrArg Prod.fst h)
  have hstage : Stage s (fun l => B0 (a l)) idx 0 ε := by
    refine ⟨fun l j hj => absurd hj (Nat.not_lt_zero _), fun l l' j i _ => ?_,
      fun l l' i i' hl _ _ => ?_⟩
    · rw [hB0]
      exact hvs l' j _ _
    · rw [hB0, hB0]
      refine (norm_inner_vec hχ ht (fun h' => hl (a.injective h')) i i').le.trans ?_
      rw [hε]
      exact div_le_div_of_nonneg_right (by norm_num) hq0.le
  obtain ⟨B, hB1, hB2, hB3⟩ := hstage.iterate hsorth hidx hε0 (by linarith) m le_rfl
  have hBs : ∀ l j, B l (idx j) = s l j := fun l j => hB1 l j j.2
  have hpm : 0 ≤ 81 ^ m * ε := by positivity
  have hneg : ∀ l l' j j', l ≠ l' → |⟪s l j, s l' j'⟫_ℝ| = 1 / (((L : ℝ) - 1) * m) := by
    intro l l' j j' h
    rw [hss, if_neg h, abs_neg, abs_of_pos (by positivity)]
  refine ⟨_, inferInstance, idx, B, hidx, ?_, ?_, fun l l' i i' hl => ?_⟩
  · simp only [hBs, s]
    rw [← Fintype.sum_prod_type' (f := fun l j => ∑ p, bcoef L m (l, j) p • e p),
      Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_smul]
    have : ∑ q : Fin L × Fin m, bcoef L m (q.1, q.2) p = 0 := sum_bcoef hL hm p
    rw [this, zero_smul]
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, idx ⟨0, hm⟩, idx ⟨0, hm⟩, by simp, ?_⟩
    rw [hBs, hBs]
    exact hneg _ _ _ _ (by simp)
  · by_cases hi : ∃ j, i = idx j <;> by_cases hi' : ∃ j, i' = idx j
    · obtain ⟨j, rfl⟩ := hi
      obtain ⟨j', rfl⟩ := hi'
      rw [hBs, hBs]
      exact (hneg _ _ _ _ hl).le
    · obtain ⟨j, rfl⟩ := hi
      rw [hBs]
      have := hB2 l' l j i' fun j' _ h => hi' ⟨j', h⟩
      linarith
    · obtain ⟨j', rfl⟩ := hi'
      rw [hBs, real_inner_comm]
      have := hB2 l l' j' i fun j _ h => hi ⟨j, h⟩
      linarith
    · have := hB3 l l' i i' hl (fun j _ h => hi ⟨j, h⟩) fun j _ h => hi' ⟨j, h⟩
      linarith

/-- When the bound is sharp. -/
theorem main : Statement := by
  intro L hL μ
  have nec : ∀ {𝕜 : Type} [RCLike 𝕜], AttainsWith 𝕜 L μ →
      ∃ m : ℕ, 0 < m ∧ μ = 1 / (((L : ℝ) - 1) * m) := by
    rintro 𝕜 _ ⟨ι, _, B, z, hz, hμ, heq⟩
    obtain ⟨m, hm, -, h⟩ := exists_of_attains (by omega) B hz hμ heq
    exact ⟨m, hm, h⟩
  refine ⟨⟨nec, ?_⟩, ⟨nec, ?_⟩⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨ι, _, idx, B, hidx, hsum, heq, hle⟩ := exists_real_blocks hL hm
    exact attainsWith_of_blocks hL hm B idx hidx hsum heq hle
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨ι, _, idx, B, hidx, hsum, heq, hle⟩ := exists_real_blocks hL hm
    choose C hC using fun l => exists_complex_basis (B l)
    have hn : ∀ l l' i i', ‖⟪C l i, C l' i'⟫_ℂ‖ = |⟪B l i, B l' i'⟫_ℝ| := fun l l' i i' => by
      rw [hC, hC, inner_cvec, Complex.norm_real, Real.norm_eq_abs]
    refine attainsWith_of_blocks hL hm C idx hidx ?_ ?_ fun l l' i i' h => ?_
    · have h1 : ∀ i, ∑ l, ∑ j, B l (idx j) i = 0 := fun i => by
        have := congrArg (fun v : EuclideanSpace ℝ ι => v i) hsum
        simpa using this
      ext i
      have h2 := h1 i
      simp only [hC]
      have h3 : (∑ l, ∑ j, cvec (B l (idx j))) i = ((∑ l, ∑ j, B l (idx j) i : ℝ) : ℂ) := by
        simp [cvec]
      rw [h3, h2]
      simp
    · obtain ⟨l, l', i, i', hl, h⟩ := heq
      exact ⟨l, l', i, i', hl, by rw [hn, h]⟩
    · rw [hn]
      exact hle l l' i i' h

end BasesSharp
