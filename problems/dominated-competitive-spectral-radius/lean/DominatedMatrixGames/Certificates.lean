import DominatedMatrixGames.Hausdorff

/-! # Attained product bounds and the competitive radius on the original scale -/

namespace DominatedMatrixGames

noncomputable section

open Set
open scoped Matrix Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable {K : Set (RealMatrix d)}

namespace ProductControl

/-- A compact family with the given invariant growth estimate supplies attained norm bounds. -/
theorem exists_of_compact_growth (hK : IsCompact K) (hKne : K.Nonempty)
    (hunit : ∀ M ∈ K, IsUnit M) (C : Set (EuclideanSpace ℝ d)) (hne : C.Nonempty)
    (hnz : ∀ x ∈ C, x ≠ 0) (hinv : ∀ M ∈ K, ∀ x ∈ C, act M x ∈ C)
    {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hgrow : ∀ w : List (RealMatrix d), (∀ M ∈ w, M ∈ K) →
      ∀ x ∈ C, κ * ‖w.prod‖ * ‖x‖ ≤ ‖act w.prod x‖) :
    ∃ G : ProductControl K, G.cone = C ∧ G.kappa = κ ∧
      (∃ M ∈ K, G.minNorm = ‖M‖) ∧ (∃ M ∈ K, G.maxNorm = ‖M‖) := by
  obtain ⟨lo, hlo, hmin⟩ := hK.exists_isMinOn hKne
    (continuous_norm.continuousOn : ContinuousOn (fun M : RealMatrix d => ‖M‖) K)
  obtain ⟨hi, hhi, hmax⟩ := hK.exists_isMaxOn hKne
    (continuous_norm.continuousOn : ContinuousOn (fun M : RealMatrix d => ‖M‖) K)
  let G : ProductControl K :=
    ⟨C, hne, hnz, hinv, κ, hκ, hκ₁, hgrow, ‖lo‖,
      norm_pos_iff.mpr (hunit lo hlo).ne_zero, ‖hi‖,
      norm_pos_iff.mpr (hunit hi hhi).ne_zero, hunit, fun M hM => ⟨hmin hM, hmax hM⟩⟩
  exact ⟨G, rfl, rfl, ⟨lo, hlo, rfl⟩, hi, hhi, rfl⟩

omit [Nonempty d] in
theorem logDefect_eq (G : ProductControl K) : G.logDefect = -2 * Real.log G.kappa := by
  rw [logDefect, alpha, Real.log_pow]
  norm_num

omit [Nonempty d] in
theorem replacementScale_eq (G : ProductControl K) :
    G.replacementScale = G.kappa ^ 4 * G.minNorm := by
  simp only [replacementScale, alpha, ← pow_mul]

end ProductControl

namespace ActionSets

variable (G : ProductControl K)

/-- Each normalized finite value is at most the logarithm of the largest round norm. -/
theorem mean_le_logMax (S : ActionSets d) (hS : ∀ a b, S.round a b ∈ K)
    {n : ℕ} (hn : n ≠ 0) :
    (S.payoff G hS).finiteValue n / n ≤ Real.log G.maxNorm := by
  let P := S.payoff G hS
  have hb : BoundedAt 1 P.score (-(P.cost * 1)) (Real.log G.maxNorm) := by
    intro w hw
    refine ⟨?_, ?_⟩
    · simpa only [Nat.cast_one] using (P.boundedAt 1 w hw).1
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hw
    change Real.log ‖([r].map fun q => S.round q.1 q.2).prod‖ ≤ Real.log G.maxNorm
    simp only [List.map_singleton, List.prod_singleton]
    obtain ⟨hlow, hupp⟩ := G.members_norm _ (hS r.1 r.2)
    exact Real.log_le_log (G.minNorm_pos.trans_le hlow) hupp
  have hOne : P.finiteValue 1 ≤ Real.log G.maxNorm := (value_bounds hb).2
  have hzero : P.finiteValue 0 = 0 := P.zero_score
  have hnVal := P.finiteValue_subadditive.apply_mul_add_le n 1 0
  simp only [Nat.mul_one, hzero, add_zero] at hnVal
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (div_le_iff₀ hnpos).2
  calc
    _ ≤ (n : ℝ) * P.finiteValue 1 := hnVal
    _ ≤ (n : ℝ) * Real.log G.maxNorm := mul_le_mul_of_nonneg_left hOne hnpos.le
    _ = Real.log G.maxNorm * n := mul_comm _ _

theorem rate_le_logMax (S : ActionSets d) (hS : ∀ a b, S.round a b ∈ K) :
    (S.payoff G hS).rate ≤ Real.log G.maxNorm :=
  ((S.payoff G hS).rate_enclosure (n := 1) (by decide)).2.trans
    (S.mean_le_logMax G hS (by decide))

private theorem exp_diff_le {C x y : ℝ} (hC : 0 < C) (hy : y ≤ Real.log C) (hxy : x ≤ y) :
    Real.exp y - Real.exp x ≤ C * (y - x) := by
  have hh : Real.exp y * Real.exp (x - y) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he : Real.exp y ≤ C := by
    rw [← Real.exp_log hC, Real.exp_le_exp]
    exact hy
  calc
    _ = Real.exp y * (1 - Real.exp (x - y)) := by rw [mul_sub, mul_one, hh]
    _ ≤ Real.exp y * (y - x) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x - y)]) (Real.exp_pos _).le
    _ ≤ C * (y - x) := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hxy)

private theorem abs_exp_diff_le {C x y : ℝ} (hC : 0 < C)
    (hx : x ≤ Real.log C) (hy : y ≤ Real.log C) :
    |Real.exp x - Real.exp y| ≤ C * |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm (Real.exp x) (Real.exp y), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_diff_le hC hy h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_diff_le hC hx h

/-- The same explicit Hausdorff bound after returning from log rate to spectral radius. -/
theorem radius_hausdorff (S T : ActionSets d) (hS : ∀ a b, S.round a b ∈ K)
    (hT : ∀ a b, T.round a b ∈ K) {Lmin Lmax : ℝ} (hLmin : 0 ≤ Lmin)
    (ha : ∀ a : T.minSet, ‖(a : RealMatrix d)‖ ≤ Lmin)
    (hb : ∀ b : S.maxSet, ‖(b : RealMatrix d)‖ ≤ Lmax) :
    |Real.exp (S.payoff G hS).rate - Real.exp (T.payoff G hT).rate| ≤ G.maxNorm *
      ((Lmax * Metric.hausdorffDist S.minSet T.minSet +
        Lmin * Metric.hausdorffDist S.maxSet T.maxSet) / G.replacementScale) :=
  (abs_exp_diff_le G.maxNorm_pos (S.rate_le_logMax G hS) (T.rate_le_logMax G hT)).trans
    (mul_le_mul_of_nonneg_left (S.log_rate_hausdorff G T hS hT hLmin ha hb) G.maxNorm_pos.le)

end ActionSets

end

end DominatedMatrixGames
