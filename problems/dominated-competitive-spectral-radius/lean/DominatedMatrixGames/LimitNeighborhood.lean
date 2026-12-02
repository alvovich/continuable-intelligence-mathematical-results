import DominatedMatrixGames.OutputDynamics

namespace DominatedMatrixGames

open Set Filter ContinuousLinearMap InnerProductSpace NormedSpace
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator Topology

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

private abbrev E (d : Type*) [Fintype d] := EuclideanSpace ℝ d

private abbrev op (A : RealMatrix d) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) A

/-- The right dominant covector of a sufficiently long word separates the entire output limit set
from its kernel. -/
theorem exists_outputLimitSet_separatingFunctional {K : Set (RealMatrix d)} (hne : K.Nonempty)
    (hunit : ∀ M ∈ K, IsUnit M) {D θ α : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hα : 0 < α)
    (hgap : ∀ w : List (RealMatrix d), w ≠ [] → (∀ M ∈ w, M ∈ K) →
      (op w.prod).toLinearMap.singularValues 1 ≤
        D * θ ^ w.length * (op w.prod).toLinearMap.singularValues 0)
    (hnorm : ∀ x ∈ outputLimitSet K D θ, ‖x‖ = 1)
    (hg : ∀ w : List (RealMatrix d), (∀ M ∈ w, M ∈ K) →
      ∀ x ∈ outputLimitSet K D θ, α * ‖w.prod‖ ≤ ‖act w.prod x‖) :
    ∃ l : E d →L[ℝ] ℝ, ‖l‖ = 1 ∧ ∀ x ∈ outputLimitSet K D θ, α / 2 ≤ |l x| := by
  have ht : Tendsto (fun n : ℕ ↦ D * θ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 _ (half_pos hα))
  obtain ⟨A, hA⟩ := hne
  let w := List.replicate (N + 1) A
  have hw : ∀ M ∈ w, M ∈ K := by
    intro M hM
    rw [List.eq_of_mem_replicate hM]
    exact hA
  obtain ⟨v, hv, e, he, _, herr⟩ :=
    exists_dominantOutput hunit D θ hgap (show w ≠ [] by simp [w]) hw
  have hvn : ‖v‖ = 1 := hv.1
  let l := innerSL ℝ e
  refine ⟨l, (innerSL_apply_norm ℝ e).trans he, fun x hx ↦ ?_⟩
  let T := ‖w.prod‖⁻¹ • op w.prod
  let R := rankOne ℝ v e
  have hTx : ‖T x - R x‖ ≤ D * θ ^ w.length := by
    have h := (T - R).le_opNorm x
    rw [hnorm x hx, mul_one] at h
    exact h.trans herr
  have hAx : α ≤ ‖T x‖ := by
    have hP : 0 < ‖w.prod‖ :=
      norm_pos_iff.mpr (List.prod_isUnit fun M hM ↦ hunit M (hw M hM)).ne_zero
    change α ≤ ‖‖w.prod‖⁻¹ • (op w.prod x)‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hP.le), inv_mul_eq_div]
    exact (le_div_iff₀ hP).mpr (hg w hw x hx)
  have hRx : ‖R x‖ = |l x| := by
    change ‖rankOne ℝ v e x‖ = |⟪e, x⟫_ℝ|
    rw [rankOne_apply, norm_smul, Real.norm_eq_abs, hvn, mul_one]
  have hsup : ‖T x‖ ≤ ‖T x - R x‖ + ‖R x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (T x - R x) (R x)
  have hε := hN w.length (by simp [w])
  linarith

/-- A fixed small neighborhood of the output limit set is attracted by all sufficiently long
words, uniformly over their unit inputs from that neighborhood. -/
theorem normalized_long_words_enter_limit_neighborhood
    {K : Set (RealMatrix d)} (hunit : ∀ M ∈ K, IsUnit M) {D θ α r : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) (hr : 0 ≤ r) (hαr : r < α)
    (hgap : ∀ w : List (RealMatrix d), w ≠ [] → (∀ M ∈ w, M ∈ K) →
      (op w.prod).toLinearMap.singularValues 1 ≤
        D * θ ^ w.length * (op w.prod).toLinearMap.singularValues 0)
    (hU : IsCompact (outputLimitSet K D θ))
    (hg : ∀ w : List (RealMatrix d), (∀ M ∈ w, M ∈ K) →
      ∀ x ∈ outputLimitSet K D θ, α * ‖w.prod‖ ≤ ‖act w.prod x‖)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ N > 0, ∀ w : List (RealMatrix d), N ≤ w.length → (∀ M ∈ w, M ∈ K) →
      ∀ x : E d, ‖x‖ = 1 → x ∈ Metric.cthickening r (outputLimitSet K D θ) →
        normalize (act w.prod x) ∈ Metric.thickening τ (outputLimitSet K D θ) := by
  let U := outputLimitSet K D θ
  obtain ⟨N₁, hN₁⟩ := eventually_dominantOutputs_subset_open
    (Metric.isOpen_thickening (δ := τ / 2) (E := U)) (Metric.self_subset_thickening (half_pos hτ) U)
  have ht : Tendsto (fun n : ℕ ↦ 2 * (D * θ ^ n) / (α - r)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁))).div_const (α - r)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 _ (half_pos hτ))
  let N := max (max N₁ N₂) 1
  refine ⟨N, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun w hwlen hw x hx hxU ↦ ?_⟩
  have hN₁' : N₁ ≤ w.length := (le_max_left _ _).trans ((le_max_left _ _).trans hwlen)
  have hN₂' : N₂ ≤ w.length := (le_max_right _ _).trans ((le_max_left _ _).trans hwlen)
  have hw₀ : w ≠ [] := by
    intro hz
    have h := (le_max_right (max N₁ N₂) 1).trans hwlen
    simp [hz] at h
  obtain ⟨v, hv, e, _, _, herr⟩ := exists_dominantOutput hunit D θ hgap hw₀ hw
  have hvn : ‖v‖ = 1 := hv.1
  have hPw : 0 < ‖w.prod‖ :=
    norm_pos_iff.mpr (List.prod_isUnit fun M hM ↦ hunit M (hw M hM)).ne_zero
  rw [hU.cthickening_eq_biUnion_closedBall hr] at hxU
  obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp hxU
  have hxu' : ‖x - u‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hxu
  have hG : (α - r) * ‖op w.prod‖ ≤ ‖op w.prod x‖ := by
    have h₁ := hg w hw u hu
    have h₂ := norm_sub_norm_le (op w.prod u) (op w.prod x)
    have h₃ : ‖op w.prod u - op w.prod x‖ ≤ ‖w.prod‖ * r := by
      rw [← map_sub]
      exact ((op w.prod).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_rev _ _).trans_le hxu') hPw.le)
    change α * ‖w.prod‖ ≤ ‖op w.prod u‖ at h₁
    change (α - r) * ‖w.prod‖ ≤ ‖op w.prod x‖
    linarith only [h₁, h₂, h₃]
  obtain ⟨s, hs, hnear⟩ :=
    normalized_image_near_output (norm_pos_iff.mp hPw) hvn hx (sub_pos.mpr hαr) hG herr
  have hdir : s • v ∈ dominantOutputs K D θ N₁ :=
    dominantOutputs_smul_sign (dominantOutputs_mono hN₁' hv) hs
  obtain ⟨u₀, hu₀, htail⟩ := Metric.mem_thickening_iff.mp (hN₁ hdir)
  have hstep : dist (normalize (act w.prod x)) (s • v) < τ / 2 := by
    rw [dist_eq_norm]
    change ‖normalize (act w.prod x) - s • v‖ ≤ _ at hnear
    exact hnear.trans_lt (hN₂ _ hN₂')
  exact Metric.mem_thickening_iff.mpr
    ⟨u₀, hu₀, (dist_triangle _ (s • v) _).trans_lt (by linarith)⟩

omit [Nonempty d] in
/-- Composition of normalized nonzero outputs agrees with the normalization of the composed
matrix action. -/
theorem normalize_act_comp {A B : RealMatrix d} {x : E d}
    (hx : act B x ≠ 0) :
    normalize (act A (normalize (act B x))) = normalize (act (A * B) x) := by
  have h : 0 < ‖act B x‖ := norm_pos_iff.mpr hx
  rw [show normalize (act B x) = ‖act B x‖⁻¹ • act B x by rfl,
    act_smul, normalize_smul_of_pos (inv_pos.mpr h), act_mul]

omit [Nonempty d] in
/-- Normalized products preserve any set of nonzero vectors invariant under each normalized
generator. -/
theorem normalize_prod_mapsTo {K : Set (RealMatrix d)} {U : Set (E d)}
    (hunit : ∀ M ∈ K, IsUnit M)
    (hunorm : ∀ x ∈ U, ‖x‖ = 1)
    (hgen : ∀ M ∈ K, MapsTo (fun x ↦ normalize (act M x)) U U)
    (w : List (RealMatrix d)) (hw : ∀ M ∈ w, M ∈ K) :
    MapsTo (fun x ↦ normalize (act w.prod x)) U U := by
  induction w with
  | nil =>
    intro x hx
    simpa [act, normalize_eq_self_of_norm_eq_one (hunorm x hx)] using hx
  | cons A w ih =>
    intro x hx
    have hw' : ∀ M ∈ w, M ∈ K := fun M hM ↦ hw M (List.mem_cons_of_mem _ hM)
    have hx₀ : x ≠ 0 := by
      intro he
      have h := hunorm x hx
      simp [he] at h
    have hp : IsUnit w.prod := List.prod_isUnit fun M hM ↦ hunit M (hw' M hM)
    have hab : act w.prod x ≠ 0 := by
      intro h
      exact hx₀ (act_injective_of_isUnit hp (h.trans (map_zero (op w.prod)).symm))
    change normalize (act ((A :: w).prod) x) ∈ U
    rw [List.prod_cons, ← normalize_act_comp hab]
    exact hgen A (hw A (by simp)) (ih hw' hx)

omit [Nonempty d] in
/-- Uniform growth on the invariant output directions bounds the distance of every normalized
image of a nearby unit vector to those directions, regardless of the word's length. -/
theorem normalized_image_near_compact_set {U : Set (E d)} (hU : IsCompact U)
    {M : RealMatrix d} (hM : M ≠ 0) {α r : ℝ} (hr : 0 ≤ r) (hrα : r < α)
    (hM₀ : ∀ u ∈ U, α * ‖M‖ ≤ ‖act M u‖)
    (hM₁ : MapsTo (fun u ↦ normalize (act M u)) U U)
    {x : E d} (hx : x ∈ Metric.cthickening r U) :
    normalize (act M x) ∈ Metric.cthickening (2 * r / (α - r)) U := by
  rw [hU.cthickening_eq_biUnion_closedBall hr] at hx
  obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp hx
  have hx' : ‖x - u‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hxu
  have hMpos : 0 < ‖M‖ := norm_pos_iff.mpr hM
  have hα : 0 < α := hr.trans_lt hrα
  have hpos : 0 < α - r := sub_pos.mpr hrα
  have hdist : ‖act M x - act M u‖ ≤ ‖M‖ * r := by
    change ‖op M x - op M u‖ ≤ _
    rw [← map_sub]
    exact ((op M).le_opNorm _).trans (mul_le_mul_of_nonneg_left hx' hMpos.le)
  have hlow : (α - r) * ‖M‖ ≤ ‖act M x‖ := by
    have h := norm_sub_norm_le (act M u) (act M x)
    rw [norm_sub_rev] at h
    linarith only [hdist, hM₀ u hu, h]
  have hAx : act M x ≠ 0 := norm_pos_iff.mp ((mul_pos hpos hMpos).trans_le hlow)
  have hAu : act M u ≠ 0 := norm_pos_iff.mp ((mul_pos hα hMpos).trans_le (hM₀ u hu))
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ (hM₁ hu)
  rw [dist_eq_norm]
  calc
    _ ≤ 2 * ‖act M x - act M u‖ / ‖act M x‖ := norm_normalize_sub_normalize_le hAx hAu
    _ ≤ (2 * (‖M‖ * r)) / ((α - r) * ‖M‖) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hlow
      exact mul_le_mul_of_nonneg_left hdist (by norm_num)
    _ = _ := by field_simp


end

end DominatedMatrixGames
