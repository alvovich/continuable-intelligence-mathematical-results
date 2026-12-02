import PassiveProjectionProducts.Projections

/-!
# Compression of products by a rank-one projection, and families with `PQ = Q`

* Compressing the product `(U P)^n u` to `(P U P)^n u`, with `P` the orthogonal projection onto
  the line of a unit vector `u` and `U` a contraction, changes it by a vector of norm at most
  `‖(U - I) u‖`; a nonconvergent sequence of the first kind therefore gives a nonconvergent
  sequence of the second kind when `U(1/n) u → u` (paragraph "Earlier infinite-dimensional
  counterexample").
* For a family with `P_s P_t = P_t` for every pair, the reverse right-endpoint product over a
  partition collapses to its first factor (paragraph "Scope").
-/

open Filter Topology InnerProductSpace

namespace PassiveProjectionProducts

section Compression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Removing the component along a unit vector does not increase the norm. -/
theorem norm_sub_inner_smul_le {u : E} (hu : ‖u‖ = 1) (v : E) :
    ‖v - inner ℂ u v • u‖ ≤ ‖v‖ := by
  have horth : inner ℂ (v - inner ℂ u v • u) (inner ℂ u v • u) = 0 := by
    rw [inner_sub_left, inner_smul_right, inner_smul_right, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hu, inner_conj_symm]
    simp
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [sub_add_cancel] at h
  have hn : ‖v - inner ℂ u v • u‖ * ‖v - inner ℂ u v • u‖ ≤ ‖v‖ * ‖v‖ := by
    rw [h]
    nlinarith [norm_nonneg (inner ℂ u v • u)]
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 hn

/-- **Compression estimate.** For the orthogonal projection `P` onto the line of a unit
vector `u` and a contraction `U`, `‖(U P)^n u - (P U P)^n u‖ ≤ ‖U u - u‖` for `n ≥ 1`. -/
theorem norm_pow_sub_compressed_le {u : E} (hu : ‖u‖ = 1) {U : E →L[ℂ] E} (hU : ‖U‖ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖((U * rankOne ℂ u u) ^ n) u - ((rankOne ℂ u u * U * rankOne ℂ u u) ^ n) u‖ ≤
      ‖U u - u‖ := by
  obtain ⟨P, hPdef⟩ : ∃ P : E →L[ℂ] E, P = rankOne ℂ u u := ⟨_, rfl⟩
  rw [← hPdef]
  have hPx (x : E) : P x = inner ℂ u x • u := by rw [hPdef, rankOne_apply]
  have huu : inner ℂ u u = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hPu : P u = u := by rw [hPx, huu, one_smul]
  have hPP (y : E) : P (P y) = P y := by
    rw [hPx y, map_smul, hPu]
  have hT (x : E) : (P * U * P) x = P (U (P x)) := rfl
  have hmul (A B : E →L[ℂ] E) (x : E) : (A * B) x = A (B x) := rfl
  have hfix (k : ℕ) : P (((P * U * P) ^ k) u) = ((P * U * P) ^ k) u := by
    cases k with
    | zero => simpa using hPu
    | succ k => rw [pow_succ', hmul, hT, hPP]
  have hpow (k : ℕ) : ((U * P) ^ (k + 1)) u = U (((P * U * P) ^ k) u) := by
    induction k with
    | zero => simp [hPu]
    | succ k ih =>
      rw [pow_succ', hmul (U * P) ((U * P) ^ (k + 1)) u, ih, pow_succ' (P * U * P),
        hmul (P * U * P) ((P * U * P) ^ k) u, hT, hfix k, hmul U P]
  have hw (k : ℕ) : ‖((P * U * P) ^ k) u‖ ≤ 1 := by
    induction k with
    | zero => simp [hu]
    | succ k ih =>
      rw [pow_succ', hmul, hT]
      have hPn (y : E) : ‖P y‖ ≤ ‖y‖ := by
        rw [hPx, norm_smul, hu, mul_one]
        simpa [hu] using norm_inner_le_norm (𝕜 := ℂ) u y
      calc ‖P (U (P _))‖ ≤ ‖U (P (((P * U * P) ^ k) u))‖ := hPn _
        _ ≤ ‖U‖ * ‖P (((P * U * P) ^ k) u)‖ := U.le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hU ((hPn _).trans ih) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = ((P * U * P) ^ k) u := ⟨_, rfl⟩
  have hwu : w = inner ℂ u w • u := by
    rw [← hPx, hwdef, hfix k]
  have hTw : ((P * U * P) ^ (k + 1)) u = P (U w) := by
    rw [pow_succ', hmul, hT, hfix k, ← hwdef]
  rw [hpow k, hTw, ← hwdef]
  set c := inner ℂ u w
  have hdiff : U w - P (U w) = c • ((U u - u) - inner ℂ u (U u - u) • u) := by
    rw [hwu, map_smul, map_smul, hPx (U u), inner_sub_right, huu]
    simp only [smul_sub, sub_smul, smul_smul, one_smul]
    abel
  rw [hdiff, norm_smul]
  have hc : ‖c‖ ≤ 1 := by
    calc ‖c‖ ≤ ‖u‖ * ‖w‖ := norm_inner_le_norm u w
      _ ≤ 1 := by rw [hu, one_mul, hwdef]; exact hw k
  calc ‖c‖ * ‖(U u - u) - inner ℂ u (U u - u) • u‖ ≤ 1 * ‖U u - u‖ :=
        mul_le_mul hc (norm_sub_inner_smul_le hu _) (norm_nonneg _) zero_le_one
    _ = ‖U u - u‖ := one_mul _

/-- **Nonconvergence passes to the compressed sequence.** If `U_n u → u`, the contractions
`U_n` give a nonconvergent sequence `(U_n P)^n u`, and `V` has a continuous left inverse, then
`V (P U_n P)^n u` does not converge either. -/
theorem compressed_not_tendsto {u : E} (hu : ‖u‖ = 1) (U : ℕ → E →L[ℂ] E)
    (hU : ∀ n, ‖U n‖ ≤ 1) (hcont : Tendsto (fun n => U n u) atTop (𝓝 u))
    (hnot : ¬ ∃ L, Tendsto (fun n => ((U n * rankOne ℂ u u) ^ n) u) atTop (𝓝 L))
    (V W : E →L[ℂ] E) (hWV : ∀ x, W (V x) = x) :
    ¬ ∃ L, Tendsto (fun n => V (((rankOne ℂ u u * U n * rankOne ℂ u u) ^ n) u))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  apply hnot
  have hb : Tendsto (fun n => ((rankOne ℂ u u * U n * rankOne ℂ u u) ^ n) u) atTop (𝓝 (W L)) := by
    have := (W.continuous.tendsto L).comp hL
    simpa [Function.comp_def, hWV] using this
  refine ⟨W L, ?_⟩
  have hsmall : Tendsto (fun n => U n u - u) atTop (𝓝 0) := by
    simpa using hcont.sub_const u
  have hd : Tendsto (fun n => ((U n * rankOne ℂ u u) ^ n) u -
      ((rankOne ℂ u u * U n * rankOne ℂ u u) ^ n) u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp hsmall)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact norm_pow_sub_compressed_le hu (hU n) hn
  simpa using hd.add hb

end Compression

section Collapse

variable {M : Type*} [Monoid M]

/-- The reverse right-endpoint product `P_{t_m} ⋯ P_{t_1}` of a family over a partition. -/
noncomputable def rightProduct (P : ℝ → M) {a b : ℝ} (p : Partition a b) : M :=
  Partition.rec (motive := fun _ _ _ => M) (fun _ => 1)
    (fun {_ y _} _ _ tail => tail * P y) p

@[simp]
theorem rightProduct_point (P : ℝ → M) (a : ℝ) : rightProduct P (.point a) = 1 := rfl

@[simp]
theorem rightProduct_step (P : ℝ → M) {a b c : ℝ} (h : a < b) (p : Partition b c) :
    rightProduct P (.step h p) = rightProduct P p * P b := rfl

/-- The concrete product is the right-endpoint product of the concrete family. -/
theorem monitoring_eq_rightProduct {a b : ℝ} (p : Partition a b) :
    monitoring p = rightProduct projection p := by
  induction p with
  | point => rfl
  | step h tail ih =>
    rw [monitoring_step, rightProduct_step, ih]
    rfl

theorem rightProduct_mul_absorb {P : ℝ → M} (hP : ∀ s t, P s * P t = P t) {a b : ℝ}
    (p : Partition a b) (x : ℝ) : rightProduct P p * P x = P x := by
  induction p with
  | point => simp
  | step h tail ih => rw [rightProduct_step, mul_assoc, hP, ih]

/-- **Collapse.** If `P_s P_t = P_t` for every pair, the product over a partition with first
right endpoint `b` equals the first factor `P_b`. -/
theorem rightProduct_collapse {P : ℝ → M} (hP : ∀ s t, P s * P t = P t) {a b c : ℝ}
    (h : a < b) (p : Partition b c) : rightProduct P (.step h p) = P b := by
  rw [rightProduct_step, rightProduct_mul_absorb hP]

/-- The collapsed product applied to an input. -/
theorem rightProduct_collapse_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : ℝ → E →L[ℂ] E} (hP : ∀ s t, P s * P t = P t) {a b c : ℝ}
    (h : a < b) (p : Partition b c) (x : E) : rightProduct P (.step h p) x = P b x := by
  rw [rightProduct_collapse hP]

end Collapse

end PassiveProjectionProducts
