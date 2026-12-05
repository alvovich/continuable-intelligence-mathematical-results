import PentablockDilation.UnitBall

/-!
# The closed pentablock and its distinguished boundary

The distinguished boundary, defined in the statement by the words of the source, is computed:
`(a, s, p)` with `|a|² + |s|² / 4 = 1`, `|p| = 1`, `s = s̄ p` ([PT], Theorem 4.1).
-/

set_option autoImplicit false

open Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace PentablockDilation

/-- The explicit set `b ℙ`. -/
def bP : Set (Fin 3 → ℂ) :=
  {z | ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 / 4 = 1 ∧ ‖z 2‖ = 1 ∧ z 1 = conj (z 1) * z 2}

/-- The scaling `(a, s, p) ↦ (r a, r s, r² p)`. -/
def scale (r : ℂ) (z : Fin 3 → ℂ) : Fin 3 → ℂ := ![r * z 0, r * z 1, r ^ 2 * z 2]

theorem pentaMap_smul (r : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pentaMap (r • M) = scale r (pentaMap M) := by
  funext i
  fin_cases i
  · simp [pentaMap, scale]
  · simp [pentaMap, scale]
  · simp [pentaMap, scale]

theorem continuous_entry (i j : Fin 2) :
    Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j :=
  continuous_id.matrix_elem i j

theorem differentiable_pentaMap : Differentiable ℂ pentaMap := by
  have h : ∀ i j : Fin 2, Differentiable ℂ fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiable
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact h 1 0
  · simp only [pentaMap, Matrix.trace_fin_two]
    exact (h 0 0).add (h 1 1)
  · simp only [pentaMap, Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

theorem isCompact_unitBall : IsCompact {M : Matrix (Fin 2) (Fin 2) ℂ | ‖M‖ ≤ 1} := by
  have : ProperSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.proper ℂ _
  have h : {M : Matrix (Fin 2) (Fin 2) ℂ | ‖M‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext M; simp
  rw [h]
  exact isCompact_closedBall _ _

/-- Scaling a point of the image of the closed ball. -/
theorem scale_mem_pentablock {z : Fin 3 → ℂ} (hz : z ∈ pentaMap '' {M | ‖M‖ ≤ 1}) {r : ℂ}
    (hr : ‖r‖ < 1) : scale r z ∈ pentablock := by
  obtain ⟨M, hM, rfl⟩ := hz
  refine ⟨r • M, ?_, pentaMap_smul r M⟩
  change ‖r • M‖ < 1
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hM).trans_lt hr

set_option linter.flexible false in
-- the matrix entries are unfolded by `simp` before a polynomial identity is checked
theorem continuous_scale (z : Fin 3 → ℂ) : Continuous fun r : ℂ => scale r z := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [scale] <;> simp <;> fun_prop

/-- A sequence of radii increasing to one. -/
theorem tendsto_radius : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    ring_nf
  rw [sub_zero] at h
  exact (Complex.continuous_ofReal.tendsto 1).comp h

theorem norm_radius_lt (n : ℕ) : ‖((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le two_pos
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  constructor <;> linarith

/-- The closure of the pentablock is the image of the closed unit ball. -/
theorem closure_pentablock : closure pentablock = pentaMap '' {M | ‖M‖ ≤ 1} := by
  apply Subset.antisymm
  · refine closure_minimal (image_mono fun M (hM : ‖M‖ < 1) => hM.le) ?_
    exact (isCompact_unitBall.image differentiable_pentaMap.continuous).isClosed
  · intro z hz
    have h1 := ((continuous_scale z).tendsto 1).comp tendsto_radius
    have h2 : scale 1 z = z := by funext i; fin_cases i <;> simp [scale]
    rw [h2] at h1
    exact mem_closure_of_tendsto h1
      (Eventually.of_forall fun n => scale_mem_pentablock hz (norm_radius_lt n))

/-- On the closed pentablock `|a|² + |s|² / 4 ≤ 1` and `|p| ≤ 1`. -/
theorem bounds_of_mem {z : Fin 3 → ℂ} (hz : z ∈ closure pentablock) :
    ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 / 4 ≤ 1 ∧ ‖z 2‖ ≤ 1 := by
  rw [closure_pentablock] at hz
  obtain ⟨M, hM, rfl⟩ := hz
  have c0 := col_le hM 0
  have c1 := col_le hM 1
  have r1 := row_le hM 1
  simp only [pentaMap, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · have h := norm_add_le (M 0 0) (M 1 1)
    nlinarith [norm_nonneg (M 0 0 + M 1 1), sq_nonneg (‖M 0 0‖ - ‖M 1 1‖),
      norm_nonneg (M 0 0), norm_nonneg (M 1 1)]
  · have h := norm_sub_le (M 0 0 * M 1 1) (M 0 1 * M 1 0)
    rw [norm_mul, norm_mul] at h
    nlinarith [sq_nonneg (‖M 0 0‖ - ‖M 1 1‖), sq_nonneg (‖M 0 1‖ - ‖M 1 0‖)]

set_option linter.flexible false in
-- the matrix entries are unfolded by `simp` before a polynomial identity is checked
/-- Points with `|a|² + |s|² / 4 ≤ 1`, `|p| = 1`, `s = s̄ p` are images of unitary matrices. -/
theorem mem_closure_of_le {z : Fin 3 → ℂ} (h1 : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 / 4 ≤ 1) (h2 : ‖z 2‖ = 1)
    (h3 : z 1 = conj (z 1) * z 2) : z ∈ closure pentablock := by
  rw [closure_pentablock]
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (z 2) two_pos
  have hqn : ‖q‖ = 1 := by
    have : ‖q‖ ^ 2 = 1 := by rw [← norm_pow, hq, h2]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have e2 : conj q * q = 1 := by rw [Complex.conj_mul', hqn]; simp
  -- `s = 2 x q` with a real `x`
  obtain ⟨x, hx⟩ : ∃ x : ℝ, z 1 = 2 * x * q := by
    have hr : conj (z 1 * conj q) = z 1 * conj q := by
      rw [map_mul, Complex.conj_conj]
      linear_combination (-conj q) * h3 + (conj (z 1) * conj q) * hq - (conj (z 1) * q) * e2
    obtain ⟨y, hy⟩ := Complex.conj_eq_iff_real.1 hr
    refine ⟨y / 2, ?_⟩
    push_cast
    linear_combination q * hy - (z 1) * e2
  have hxn : ‖z 1‖ ^ 2 / 4 = x ^ 2 := by
    rw [hx, norm_mul, norm_mul, hqn, Complex.norm_real, Real.norm_eq_abs, mul_one, mul_pow, sq_abs]
    simp; ring
  rw [hxn] at h1
  let y : ℝ := √(1 - ‖z 0‖ ^ 2 - x ^ 2)
  have hy : y ^ 2 = 1 - ‖z 0‖ ^ 2 - x ^ 2 := Real.sq_sqrt (by linarith)
  have e1 : conj (z 0) * z 0 + (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by
    rw [Complex.conj_mul']
    have : ‖z 0‖ ^ 2 + x ^ 2 + y ^ 2 = 1 := by rw [hy]; ring
    exact_mod_cast this
  have eI := Complex.I_sq
  refine ⟨!![q * (x + y * Complex.I), - conj (z 0) * z 2; z 0, q * (x - y * Complex.I)],
    norm_le_one_of_unitary ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      linear_combination e1 + ((x : ℂ) ^ 2 - y ^ 2 * Complex.I ^ 2) * e2 - (y : ℂ) ^ 2 * eI
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      linear_combination (conj (z 0) * conj q * (x - y * Complex.I)) * hq -
        (conj (z 0) * q * (x - y * Complex.I)) * e2
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      rw [← hq, map_pow]
      linear_combination (- z 0 * conj q * (x + y * Complex.I)) * e2
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      rw [← hq, map_pow]
      linear_combination e1 + ((x : ℂ) ^ 2 - y ^ 2 * Complex.I ^ 2) * e2 - (y : ℂ) ^ 2 * eI +
        z 0 * conj (z 0) * (conj q * q + 1) * e2
  · funext i
    fin_cases i
    · simp [pentaMap]
    · simp [pentaMap, Matrix.trace_fin_two]
      rw [hx]; ring
    · simp [pentaMap, Matrix.det_fin_two]
      linear_combination (z 2) * e1 + ((x : ℂ) ^ 2 - y ^ 2 * Complex.I ^ 2) * hq -
        (z 2 * (y : ℂ) ^ 2) * eI

theorem bP_subset : bP ⊆ closure pentablock :=
  fun _ ⟨h1, h2, h3⟩ => mem_closure_of_le h1.le h2 h3

set_option linter.flexible false in
-- the matrix entries are unfolded by `simp` before a polynomial identity is checked
/-- The image of a unitary matrix. -/
theorem of_unitary {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.conjTranspose * M = 1) :
    ‖pentaMap M 2‖ = 1 ∧ pentaMap M 1 = conj (pentaMap M 1) * pentaMap M 2 := by
  have hM' : M * M.conjTranspose = 1 := mul_eq_one_comm.1 hM
  have hd : conj M.det * M.det = 1 := by
    have := congrArg Matrix.det hM
    rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
  have h00 := congrFun (congrFun hM 0) 0
  have h01 := congrFun (congrFun hM 0) 1
  have h10 := congrFun (congrFun hM 1) 0
  have h11 := congrFun (congrFun hM 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h00 h01 h10 h11
  simp only [pentaMap, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
  refine ⟨?_, ?_⟩
  · have := congrArg norm hd
    rw [norm_mul, RCLike.norm_conj, norm_one] at this
    nlinarith [norm_nonneg M.det]
  · rw [Matrix.trace_fin_two, Matrix.det_fin_two, map_add]
    linear_combination (-M 1 1) * h00 + (M 1 0) * h01 + (M 0 1) * h10 - (M 0 0) * h11

theorem isClosed_bP : IsClosed bP := by
  have e : ∀ i : Fin 3, Continuous fun z : Fin 3 → ℂ => z i := fun i => continuous_apply i
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_eq (((e 0).norm.pow 2).add (((e 1).norm.pow 2).div_const 4)) continuous_const
  · exact isClosed_eq (e 2).norm continuous_const
  · exact isClosed_eq (e 1) ((Complex.continuous_conj.comp (e 1)).mul (e 2))

theorem isCompact_closure_pentablock : IsCompact (closure pentablock) := by
  rw [closure_pentablock]
  exact isCompact_unitBall.image differentiable_pentaMap.continuous

theorem isCompact_bP : IsCompact bP :=
  isCompact_closure_pentablock.of_isClosed_subset isClosed_bP bP_subset

/-- The point `(1, 0, 1)`. -/
theorem point_mem_bP : (![1, 0, 1] : Fin 3 → ℂ) ∈ bP := by simp [bP]

/-- The squared Frobenius norm. -/
noncomputable def frob (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2

theorem continuous_frob : Continuous frob :=
  ((((continuous_entry 0 0).norm.pow 2).add ((continuous_entry 0 1).norm.pow 2)).add
    ((continuous_entry 1 0).norm.pow 2)).add ((continuous_entry 1 1).norm.pow 2)

theorem frob_add_sub (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    frob (M + N) + frob (M - N) = 2 * frob M + 2 * frob N := by
  have h : ∀ a b : ℂ, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have := parallelogram_law_with_norm ℝ a b
    nlinarith
  simp only [frob, Matrix.add_apply, Matrix.sub_apply]
  linarith [h (M 0 0) (N 0 0), h (M 0 1) (N 0 1), h (M 1 0) (N 1 0), h (M 1 1) (N 1 1)]

theorem frob_pos {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N ≠ 0) : 0 < frob N := by
  by_contra hcon
  apply hN
  have h : ∀ i j, 0 ≤ ‖N i j‖ ^ 2 := fun i j => sq_nonneg _
  simp only [frob] at hcon
  have z : ∀ i j, ‖N i j‖ ^ 2 = 0 → N i j = 0 := fun i j hh => by simpa using hh
  ext i j
  apply z
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    linarith [h 0 0, h 0 1, h 1 0, h 1 1]

/-- For `|r| < 1` the function `x ↦ f (r · x)` is dominated on the closed pentablock by a value on
`bP`. First the maximum over the unit ball of matrices is moved to a unitary matrix, then along the
disc of the first coordinate. -/
theorem exists_le_on_bP {f : (Fin 3 → ℂ) → ℂ} (hf : DiffContOnCl ℂ f pentablock) {r : ℂ}
    (hr : ‖r‖ < 1) {x : Fin 3 → ℂ} (hx : x ∈ closure pentablock) :
    ∃ w ∈ bP, ‖f (scale r x)‖ ≤ ‖f (scale r w)‖ := by
  rw [closure_pentablock] at hx
  obtain ⟨M, hM, rfl⟩ := hx
  let K : Set (Matrix (Fin 2) (Fin 2) ℂ) := {M | ‖M‖ ≤ 1}
  let F : Matrix (Fin 2) (Fin 2) ℂ → ℂ := fun M => f (scale r (pentaMap M))
  have hmap : ∀ M ∈ K, scale r (pentaMap M) ∈ pentablock := fun M hM =>
    scale_mem_pentablock ⟨M, hM, rfl⟩ hr
  have hscale : Differentiable ℂ fun M : Matrix (Fin 2) (Fin 2) ℂ => scale r (pentaMap M) := by
    have : (fun M : Matrix (Fin 2) (Fin 2) ℂ => scale r (pentaMap M)) =
        fun M => pentaMap (r • M) := by
      funext M; rw [pentaMap_smul]
    rw [this]
    exact differentiable_pentaMap.comp (differentiable_id.const_smul r)
  have hF : DifferentiableOn ℂ F K := hf.differentiableOn.comp hscale.differentiableOn hmap
  have hcont : ContinuousOn (fun M => ‖F M‖) K := hF.continuousOn.norm
  obtain ⟨M₀, hM₀, hmax⟩ := isCompact_unitBall.exists_isMaxOn ⟨M, hM⟩ hcont
  let K₂ : Set (Matrix (Fin 2) (Fin 2) ℂ) := K ∩ (fun M => ‖F M‖) ⁻¹' {‖F M₀‖}
  have hK₂ : IsCompact K₂ := isCompact_unitBall.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isCompact_unitBall.isClosed isClosed_singleton)
    inter_subset_left
  obtain ⟨M₁, hM₁, hmax₁⟩ := hK₂.exists_isMaxOn ⟨M₀, hM₀, rfl⟩ continuous_frob.continuousOn
  have hM₁F : ‖F M₁‖ = ‖F M₀‖ := hM₁.2
  have hunit : M₁.conjTranspose * M₁ = 1 := by
    by_contra hu
    obtain ⟨N, hN, hdisc⟩ := exists_disc hM₁.1 hu
    have hmem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, M₁ + z • N ∈ K := fun z hz =>
      hdisc z (by simpa using hz)
    have hg : DifferentiableOn ℂ (fun z : ℂ => F (M₁ + z • N)) (Metric.closedBall 0 1) :=
      hF.comp ((differentiable_const M₁).add
        (differentiable_id.smul_const N)).differentiableOn hmem
    have hg' : DiffContOnCl ℂ (fun z : ℂ => F (M₁ + z • N)) (Metric.ball 0 1) := by
      apply DifferentiableOn.diffContOnCl
      rwa [closure_ball _ one_ne_zero]
    have hm : IsMaxOn (norm ∘ fun z : ℂ => F (M₁ + z • N)) (Metric.ball 0 1) 0 := by
      intro z hz
      simp only [Function.comp, zero_smul, add_zero, mem_ofPred_eq]
      rw [hM₁F]
      exact hmax (hmem z (Metric.ball_subset_closedBall hz))
    have hconst := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
      (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hg'
      (Metric.mem_ball_self one_pos) hm
    rw [closure_ball _ one_ne_zero] at hconst
    have key : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, frob (M₁ + z • N) ≤ frob M₁ := fun z hz => by
      refine hmax₁ ⟨hmem z hz, ?_⟩
      have := hconst hz
      simp only [Function.comp, Function.const, zero_smul, add_zero] at this
      exact this.trans hM₁F
    have k1 := key 1 (by simp)
    have k2 := key (-1) (by simp)
    rw [one_smul] at k1
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at k2
    linarith [frob_add_sub M₁ N, frob_pos hN]
  have hle : ‖f (scale r (pentaMap M))‖ ≤ ‖f (scale r (pentaMap M₁))‖ :=
    (hmax hM : ‖F M‖ ≤ ‖F M₀‖).trans hM₁F.ge
  obtain ⟨hp, hs⟩ := of_unitary hunit
  have hb := (bounds_of_mem (closure_pentablock ▸ ⟨M₁, hM₁.1, rfl⟩ :
    pentaMap M₁ ∈ closure pentablock)).1
  set y := pentaMap M₁
  let R : ℝ := √(1 - ‖y 1‖ ^ 2 / 4)
  have hR2 : R ^ 2 = 1 - ‖y 1‖ ^ 2 / 4 := Real.sq_sqrt (by nlinarith [sq_nonneg ‖y 0‖])
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hy0 : ‖y 0‖ ≤ R := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hin : ∀ c ∈ Metric.closedBall (0 : ℂ) R, (![c, y 1, y 2] : Fin 3 → ℂ) ∈
      closure pentablock := fun c hc => by
    refine mem_closure_of_le ?_ hp hs
    have hc' : ‖c‖ ≤ R := by simpa using hc
    have : ‖c‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc' 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hbd : ∀ c : ℂ, ‖c‖ = R → (![c, y 1, y 2] : Fin 3 → ℂ) ∈ bP := fun c hc =>
    ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc, hR2]; ring, hp, hs⟩
  have hyv : (![y 0, y 1, y 2] : Fin 3 → ℂ) = y := by funext i; fin_cases i <;> rfl
  rcases hR0.eq_or_lt with h0 | h0
  · refine ⟨y, ?_, hle⟩
    rw [← hyv]
    exact hbd _ (le_antisymm hy0 (h0 ▸ norm_nonneg _))
  · have hg : DifferentiableOn ℂ (fun c : ℂ => f (scale r ![c, y 1, y 2]))
        (Metric.closedBall 0 R) := by
      refine hf.differentiableOn.comp (t := pentablock) ?_ fun c hc =>
        scale_mem_pentablock (closure_pentablock ▸ hin c hc) hr
      refine Differentiable.differentiableOn ?_
      rw [differentiable_pi]
      intro i
      fin_cases i
      · exact differentiable_id.const_mul r
      · simp [scale]
      · simp [scale]
    have hg' : DiffContOnCl ℂ (fun c : ℂ => f (scale r ![c, y 1, y 2])) (Metric.ball 0 R) := by
      apply DifferentiableOn.diffContOnCl
      rwa [closure_ball _ h0.ne']
    obtain ⟨c, hc, hcm⟩ := Complex.exists_mem_frontier_isMaxOn_norm Metric.isBounded_ball
      ⟨0, Metric.mem_ball_self h0⟩ hg'
    rw [frontier_ball _ h0.ne'] at hc
    rw [closure_ball _ h0.ne'] at hcm
    refine ⟨_, hbd c (by simpa using hc), hle.trans ?_⟩
    have := hcm (show y 0 ∈ Metric.closedBall (0 : ℂ) R by simpa using hy0)
    simp only [Function.comp, mem_ofPred_eq, hyv] at this
    exact this

set_option linter.flexible false in
-- the matrix entries are unfolded by `simp` before a polynomial identity is checked
/-- `bP` is a closed boundary of the pentablock. -/
theorem isClosedBoundary_bP : IsClosedBoundary pentablock bP := by
  refine ⟨isClosed_bP, bP_subset, fun f hf => ?_⟩
  obtain ⟨z, hz, hmax⟩ := isCompact_bP.exists_isMaxOn ⟨_, point_mem_bP⟩
    (hf.continuousOn.norm.mono bP_subset)
  refine ⟨z, hz, fun x hx => ?_⟩
  let ρ : ℕ → ℂ := fun n => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)
  choose w hw hle using fun n => exists_le_on_bP hf (norm_radius_lt n) hx
  obtain ⟨w₀, hw₀, φ, hφ, hlim⟩ := isCompact_bP.tendsto_subseq hw
  have hρ : Tendsto (fun n => ρ (φ n)) atTop (𝓝 1) := tendsto_radius.comp hφ.tendsto_atTop
  have hjoint : Continuous fun q : ℂ × (Fin 3 → ℂ) => scale q.1 q.2 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [scale] <;> fun_prop
  have hone : ∀ v : Fin 3 → ℂ, scale 1 v = v := fun v => by
    funext i; fin_cases i <;> simp [scale]
  have hmem : ∀ v ∈ closure pentablock, ∀ n, scale (ρ n) v ∈ closure pentablock := fun v hv n =>
    subset_closure (scale_mem_pentablock (closure_pentablock ▸ hv) (norm_radius_lt n))
  have lim : ∀ (v : ℕ → Fin 3 → ℂ) (v₀ : Fin 3 → ℂ), (∀ n, v n ∈ closure pentablock) →
      v₀ ∈ closure pentablock → Tendsto v atTop (𝓝 v₀) →
      Tendsto (fun n => ‖f (scale (ρ (φ n)) (v n))‖) atTop (𝓝 ‖f v₀‖) := by
    intro v v₀ hv hv₀ ht
    have h1 := (hjoint.tendsto (1, v₀)).comp (hρ.prodMk_nhds ht)
    simp only [hone] at h1
    have h2 : Tendsto (fun n => scale (ρ (φ n)) (v n)) atTop (𝓝[closure pentablock] v₀) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => hmem _ (hv n) _⟩
    exact ((hf.continuousOn v₀ hv₀).tendsto.comp h2).norm
  have l1 := lim (fun _ => x) x (fun _ => hx) hx tendsto_const_nhds
  have l2 := lim (fun n => w (φ n)) w₀ (fun n => bP_subset (hw _)) (bP_subset hw₀) hlim
  exact (le_of_tendsto_of_tendsto' l1 l2 fun n => hle (φ n)).trans (hmax hw₀)

/-- Every point of `bP` is a peak point of a polynomial, hence lies in every closed boundary. -/
theorem bP_subset_of_isClosedBoundary {B : Set (Fin 3 → ℂ)} (hB : IsClosedBoundary pentablock B) :
    bP ⊆ B := by
  intro w hw
  obtain ⟨h1, h2, h3⟩ := id hw
  let f : (Fin 3 → ℂ) → ℂ := fun x =>
    2 + (conj (w 0) * x 0 + conj (w 1) * x 1 / 4) + conj (w 2) * x 2
  have hfd : Differentiable ℂ f := by
    intro x; simp only [f]; fun_prop
  obtain ⟨z, hz, hmax⟩ := hB.2.2 f hfd.diffContOnCl
  have hzb := bounds_of_mem (hB.2.1 hz)
  have hfw : f w = 4 := by
    have e0 : conj (w 0) * w 0 + conj (w 1) * w 1 / 4 = 1 := by
      rw [Complex.conj_mul', Complex.conj_mul']; exact_mod_cast h1
    have e2 : conj (w 2) * w 2 = 1 := by rw [Complex.conj_mul', h2]; simp
    simp only [f]
    linear_combination e0 + e2
  have hge : 4 ≤ ‖f z‖ := by
    have := hmax w (bP_subset hw)
    rwa [hfw, Complex.norm_ofNat] at this
  -- real parts
  have hsq : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).re := fun a b => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  let g : ℂ := conj (w 0) * z 0 + conj (w 1) * z 1 / 4
  let k : ℂ := conj (w 2) * z 2
  have hgre : g.re = (conj (w 0) * z 0).re + (conj (w 1) * z 1).re / 4 := by
    simp only [g, Complex.add_re, Complex.div_ofNat_re]
  have hgn : ‖g‖ ≤ 1 := by
    have t := norm_add_le (conj (w 0) * z 0) (conj (w 1) * z 1 / 4)
    rw [norm_mul, norm_div, norm_mul, RCLike.norm_conj, RCLike.norm_conj, Complex.norm_ofNat] at t
    refine t.trans ?_
    nlinarith [sq_nonneg (‖w 0‖ - ‖z 0‖), sq_nonneg (‖w 1‖ - ‖z 1‖), hzb.1]
  have hkn : ‖k‖ ≤ 1 := by
    simp only [k, norm_mul, RCLike.norm_conj, h2, one_mul]; exact hzb.2
  have hfz : f z = 2 + (g + k) := by simp only [f, g, k]; ring
  have hgk : 2 ≤ (g + k).re := by
    have n1 : ‖g + k‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have n2 : ‖(2 : ℂ) + (g + k)‖ ^ 2 = 4 + 4 * (g + k).re + ‖g + k‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    rw [hfz] at hge
    nlinarith [norm_nonneg (g + k), norm_nonneg ((2 : ℂ) + (g + k))]
  rw [Complex.add_re] at hgk
  have hg1 : 1 ≤ g.re := by linarith [(Complex.re_le_norm k).trans hkn]
  have hk1 : 1 ≤ k.re := by linarith [(Complex.re_le_norm g).trans hgn]
  have d0 := hsq (w 0) (z 0)
  have d1 := hsq (w 1) (z 1)
  have d2 := hsq (w 2) (z 2)
  have hz2 : ‖z 2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hzb.2
  have a0 : ‖w 0 - z 0‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖w 0 - z 0‖, sq_nonneg ‖w 1 - z 1‖, hzb.1]
  have a1 : ‖w 1 - z 1‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖w 0 - z 0‖, sq_nonneg ‖w 1 - z 1‖, hzb.1]
  have a2 : ‖w 2 - z 2‖ ^ 2 = 0 := by
    have : ‖w 2‖ ^ 2 = 1 := by rw [h2]; norm_num
    have hk' : k.re = (conj (w 2) * z 2).re := rfl
    nlinarith [sq_nonneg ‖w 2 - z 2‖]
  have fin : ∀ a b : ℂ, ‖a - b‖ ^ 2 = 0 → a = b := fun a b h => by
    simpa [sub_eq_zero] using h
  have : w = z := by
    funext i
    fin_cases i
    · exact fin _ _ a0
    · exact fin _ _ a1
    · exact fin _ _ a2
  rw [this]; exact hz

/-- `bP` is the smallest closed boundary of the pentablock. -/
theorem isLeast_bP : IsLeast {B | IsClosedBoundary pentablock B} bP :=
  ⟨isClosedBoundary_bP, fun _ hB => bP_subset_of_isClosedBoundary hB⟩

/-- The distinguished boundary of the pentablock ([PT], Theorem 4.1). -/
theorem distinguishedBoundary_pentablock : distinguishedBoundary pentablock = bP :=
  (sInter_subset_of_mem isClosedBoundary_bP).antisymm
    (subset_sInter fun _ hB => bP_subset_of_isClosedBoundary hB)

/-- The distinguished boundary of the pentablock is the smallest closed boundary. -/
theorem isLeast_distinguishedBoundary_pentablock :
    IsLeast {B | IsClosedBoundary pentablock B} (distinguishedBoundary pentablock) := by
  rw [distinguishedBoundary_pentablock]; exact isLeast_bP

end PentablockDilation
