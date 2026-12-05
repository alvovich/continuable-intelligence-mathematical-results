import EightBound.Checks

/-! # The lines, the tight frame and vector strategies -/

set_option autoImplicit false

namespace EightBound

theorem inner_eq {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) : inner ℝ u w = ∑ c, u c * w c := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun c _ => by simp [mul_comm]

/-- The scale of the coordinates. -/
noncomputable def κ : ℝ := (2 * Real.sqrt 2)⁻¹

theorem κ_sq : κ * κ = 1 / 8 := by
  unfold κ
  rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem line_apply (l : Line) (c : Fin 8) : line l c = κ * root l c := by
  have h2 : (Real.sqrt 2)⁻¹ = κ * 2 := by
    unfold κ
    rw [mul_inv]
    ring
  rcases l with ⟨⟨⟨i, j⟩, hij⟩, s⟩ | n
  · have hne : i ≠ j := hij.ne
    simp only [line, root, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, smul_eq_mul,
      h2]
    by_cases hj : c = j
    · subst hj
      simp [hne.symm]
    · by_cases hi : c = i
      · subst hi
        cases s <;> simp [hj]
      · simp [hi, hj]
  · simp [line, root, κ]

/-- The numbers of the lines. -/
noncomputable def idxE : Fin 120 ≃ Line := by
  refine Equiv.ofBijective idx ((Fintype.bijective_iff_injective_and_card idx).2 ⟨?_, ?_⟩)
  · intro m n h
    have h1 := congrArg number h
    rw [number_idx, number_idx] at h1
    exact Fin.ext h1
  · decide +kernel

theorem idxE_apply (n : Fin 120) : idxE n = idx n := rfl

theorem sum_line {M : Type*} [AddCommMonoid M] (f : Line → M) : ∑ l, f l = ∑ n, f (idx n) :=
  (Equiv.sum_comp idxE f).symm

theorem card_line : (Fintype.card Line : ℝ) = 120 := by
  rw [← Fintype.card_congr idxE, Fintype.card_fin]
  norm_num

theorem frame_coord (c d : Fin 8) :
    ∑ l : Line, line l c * line l d = if c = d then 15 else 0 := by
  have h1 : ∀ l : Line, line l c * line l d = 1 / 8 * ((root l c * root l d : ℤ) : ℝ) := by
    intro l
    rw [line_apply, line_apply, Int.cast_mul, ← κ_sq]
    ring
  simp only [h1]
  rw [← Finset.mul_sum, sum_line, ← Int.cast_sum, root_frame]
  split_ifs <;> norm_num

/-- **The tight frame.** -/
theorem frame (s : EuclideanSpace ℝ (Fin 8)) :
    ∑ l : Line, inner ℝ (line l) s ^ 2 = 15 * inner ℝ s s := by
  have h1 : ∀ l : Line, inner ℝ (line l) s ^ 2 =
      ∑ c, ∑ d, s c * s d * (line l c * line l d) := by
    intro l
    rw [inner_eq, pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  simp only [h1]
  rw [Finset.sum_comm, inner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, frame_coord, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  ring

theorem root_norm : ∀ n, ∑ c, root (idx n) c * root (idx n) c = 8 := by decide +kernel

theorem inner_line_self (l : Line) : inner ℝ (line l) (line l) = (1 : ℝ) := by
  obtain ⟨n, rfl⟩ := idxE.surjective l
  rw [idxE_apply, inner_eq]
  have h1 : ∀ c, line (idx n) c * line (idx n) c =
      1 / 8 * ((root (idx n) c * root (idx n) c : ℤ) : ℝ) := by
    intro c
    rw [line_apply, Int.cast_mul, ← κ_sq]
    ring
  simp only [h1]
  rw [← Finset.mul_sum, ← Int.cast_sum, root_norm]
  norm_num

theorem norm_line (l : Line) : ‖line l‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_line_self, Real.sqrt_one]

/-- The combination of the lines. -/
noncomputable def comb (a : Line → ℝ) : EuclideanSpace ℝ (Fin 8) := ∑ l, a l • line l

theorem inner_comb (a : Line → ℝ) (s : EuclideanSpace ℝ (Fin 8)) :
    inner ℝ (comb a) s = ∑ l, a l * inner ℝ (line l) s := by
  rw [comb, sum_inner]
  exact Finset.sum_congr rfl fun l _ => real_inner_smul_left _ _ _

/-- The bilinear form of `P - t I`. -/
theorem bilin (t : ℝ) (a b : Line → ℝ) :
    ∑ l, ∑ m, F t l m * a l * b m = inner ℝ (comb a) (comb b) - t * ∑ l, a l * b l := by
  rw [inner_comb, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_comm, inner_comb, Finset.mul_sum]
  have h1 : ∀ m, F t l m * a l * b m =
      a l * (b m * inner ℝ (line m) (line l)) - if l = m then t * (a l * b m) else 0 := by
    intro m
    rw [F, Matrix.of_apply, real_inner_comm (line m) (line l)]
    split_ifs <;> ring
  simp only [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ l)]

/-- The Gram matrix has the norm `15`. -/
theorem comb_sq_le (a : Line → ℝ) : inner ℝ (comb a) (comb a) ≤ 15 * ∑ l, a l ^ 2 := by
  set s := comb a with hs
  set z : ℝ := inner ℝ s s with hz
  have hz0 : 0 ≤ z := real_inner_self_nonneg
  have h1 : z = ∑ l, a l * inner ℝ (line l) s := inner_comb a s
  have h2 : z ^ 2 ≤ (∑ l, a l ^ 2) * (15 * z) := by
    conv_lhs => rw [h1]
    rw [hz, ← frame s]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rcases eq_or_lt_of_le hz0 with h0 | h0
  · rw [← h0]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => sq_nonneg _)
  · have h3 : z * z ≤ (15 * ∑ l, a l ^ 2) * z := by
      linarith [h2, pow_two z]
    exact le_of_mul_le_mul_right h3 h0

/-- The spectral bound for a bilinear form of `P - t I`. -/
theorem bilin_le {t : ℝ} (ht : 2 * t ≤ 15) (u w : Line → ℝ) :
    ∑ l, ∑ m, F t l m * u l * w m ≤ (15 - t) * ((∑ l, u l ^ 2 + ∑ l, w l ^ 2) / 2) := by
  rw [bilin]
  have hc : ∀ (e : ℝ), comb (fun l => u l + e * w l) = comb u + e • comb w := by
    intro e
    rw [comb, comb, comb, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [add_smul, mul_smul]
  have h1 := comb_sq_le fun l => u l + 1 * w l
  have h2 : 0 ≤ inner ℝ (comb fun l => u l + (-1) * w l) (comb fun l => u l + (-1) * w l) :=
    real_inner_self_nonneg
  rw [hc] at h1 h2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (comb u) (comb w)] at h1 h2
  have h3 : ∑ l, (u l + 1 * w l) ^ 2 = ∑ l, u l ^ 2 + 2 * ∑ l, u l * w l + ∑ l, w l ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h3] at h1
  have h4 : 0 ≤ ∑ l, (u l - w l) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have h5 : ∑ l, (u l - w l) ^ 2 = ∑ l, u l ^ 2 - 2 * ∑ l, u l * w l + ∑ l, w l ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h5] at h4
  set A := ∑ l, u l ^ 2
  set A' := ∑ l, w l ^ 2
  set C := ∑ l, u l * w l
  set D := inner ℝ (comb u) (comb w)
  have h6 : 0 ≤ (15 - 2 * t) * (A - 2 * C + A') := mul_nonneg (by linarith) h4
  linarith

/-- **The upper bound for vector strategies.** -/
theorem vector_le {t : ℝ} (ht : 2 * t ≤ 15) {d : ℕ} (x y : Line → EuclideanSpace ℝ (Fin d))
    (hx : ∀ l, ‖x l‖ = 1) (hy : ∀ l, ‖y l‖ = 1) :
    ∑ l, ∑ m, F t l m * inner ℝ (x l) (y m) ≤ 120 * (15 - t) := by
  have h1 : ∑ l, ∑ m, F t l m * inner ℝ (x l) (y m) =
      ∑ c, ∑ l, ∑ m, F t l m * x l c * y m c := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hsq : ∀ z : Line → EuclideanSpace ℝ (Fin d), (∀ l, ‖z l‖ = 1) →
      ∑ c, ∑ l, z l c ^ 2 = 120 := by
    intro z hz
    rw [Finset.sum_comm, ← card_line, Fintype.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 : inner ℝ (z l) (z l) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hz, one_pow]
    rw [inner_eq] at h2
    rw [Nat.cast_one, ← h2]
    exact Finset.sum_congr rfl fun c _ => pow_two _
  rw [h1]
  refine (Finset.sum_le_sum fun c _ => bilin_le ht (fun l => x l c) fun l => y l c).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hsq x hx, hsq y hy]
  apply le_of_eq
  ring

/-- The value of the lines. -/
theorem vector_lines (t : ℝ) :
    ∑ l : Line, ∑ m, F t l m * inner ℝ (line l) (line m) = 120 * (15 - t) := by
  have h1 : ∀ l : Line, ∑ m, F t l m * inner ℝ (line l) (line m) = 15 - t := by
    intro l
    have h2 : ∀ m, F t l m * inner ℝ (line l) (line m) =
        inner ℝ (line m) (line l) ^ 2 - if l = m then t else 0 := by
      intro m
      rw [F, Matrix.of_apply, real_inner_comm (line l) (line m)]
      by_cases h : l = m
      · subst h
        rw [if_pos rfl, inner_line_self]
        ring
      · rw [if_neg h]
        ring
    simp only [h2]
    rw [Finset.sum_sub_distrib, frame, inner_line_self]
    simp
  simp only [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_line]

end EightBound
