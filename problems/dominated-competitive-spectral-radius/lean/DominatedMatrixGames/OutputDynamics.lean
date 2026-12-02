import DominatedMatrixGames.OutputDirections

namespace DominatedMatrixGames

open Set Filter ContinuousLinearMap InnerProductSpace NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator Topology

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

private abbrev E (d : Type*) [Fintype d] := EuclideanSpace ℝ d

private abbrev op (A : RealMatrix d) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) A

omit [Nonempty d] in
theorem dominantOutputs_mono {K : Set (RealMatrix d)} {D θ : ℝ}
    {m n : ℕ} (h : m ≤ n) : dominantOutputs K D θ n ⊆ dominantOutputs K D θ m := by
  rintro v ⟨hv, w, hw, hw₀, hmem, e, he, huv, herr⟩
  exact ⟨hv, w, h.trans hw, hw₀, hmem, e, he, huv, herr⟩

omit [Nonempty d] in
private theorem dominantOutputs_neg {K : Set (RealMatrix d)} {D θ : ℝ}
    {n : ℕ} {v : E d} (hv : v ∈ dominantOutputs K D θ n) :
    -v ∈ dominantOutputs K D θ n := by
  obtain ⟨hnorm, w, hlen, hw₀, hw, e, he, huv, herr⟩ := hv
  refine ⟨by simp [hnorm], w, hlen, hw₀, hw, -e, by simp [he], ?_, ?_⟩
  · simp [huv]
  · have hh : rankOne ℝ (-v) (-e) = rankOne ℝ v e := by
      ext x
      simp
    rwa [hh]

omit [Nonempty d] in
theorem dominantOutputs_smul_sign {K : Set (RealMatrix d)} {D θ : ℝ}
    {n : ℕ} {v : E d} (hv : v ∈ dominantOutputs K D θ n) {s : ℝ} (hs : |s| = 1) :
    s • v ∈ dominantOutputs K D θ n := by
  by_cases h : 0 ≤ s
  · rw [abs_of_nonneg h] at hs
    simpa [hs] using hv
  · rw [abs_of_neg (lt_of_not_ge h)] at hs
    have hs' : s = -1 := by linarith
    simpa [hs'] using dominantOutputs_neg hv

omit [Nonempty d] in
/-- Long dominant output directions lie in every fixed neighborhood of their limit set. -/
theorem eventually_dominantOutputs_subset_open {K : Set (RealMatrix d)} {D θ : ℝ}
    {V : Set (E d)} (hV : IsOpen V) (hU : outputLimitSet K D θ ⊆ V) :
    ∃ n, dominantOutputs K D θ n ⊆ V := by
  by_contra! hn
  let S (n : ℕ) := closure (dominantOutputs K D θ n) ∩ Vᶜ
  have hSne (n : ℕ) : (S n).Nonempty := by
    obtain ⟨x, hx, hxV⟩ := Set.not_subset.mp (hn n)
    exact ⟨x, subset_closure hx, hxV⟩
  have hSa (n : ℕ) : S (n + 1) ⊆ S n :=
    inter_subset_inter (closure_mono (dominantOutputs_mono (Nat.le_succ n))) subset_rfl
  have hSc (n : ℕ) : IsClosed (S n) := isClosed_closure.inter hV.isClosed_compl
  have hS0 : IsCompact (S 0) := by
    refine (isCompact_sphere (0 : E d) 1).of_isClosed_subset (hSc 0) ?_
    intro x hx
    apply closure_minimal _ Metric.isClosed_sphere hx.1
    intro y hy
    simpa [Metric.mem_sphere, dist_zero_right] using hy.1
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hSa hSne hS0 hSc
  have hxU : x ∈ outputLimitSet K D θ :=
    Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hx n).1
  exact (Set.mem_iInter.mp hx 0).2 (hU hxU)

set_option maxHeartbeats 700000 in
-- The finite-dimensional norm conversions keep the same Euclidean operator norm throughout.
/-- The limit set of the dominant outputs is invariant under normalized generator action. -/
theorem outputLimitSet_mapsTo {K : Set (RealMatrix d)} (hK : IsCompact K) (hne : K.Nonempty)
    (hunit : ∀ M ∈ K, IsUnit M) {D θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hgap : ∀ w : List (RealMatrix d), w ≠ [] → (∀ M ∈ w, M ∈ K) →
      (op w.prod).toLinearMap.singularValues 1 ≤
        D * θ ^ w.length * (op w.prod).toLinearMap.singularValues 0)
    {A : RealMatrix d} (hA : A ∈ K) :
    MapsTo (fun v ↦ normalize (act A v)) (outputLimitSet K D θ) (outputLimitSet K D θ) := by
  obtain ⟨m, hm, hvec⟩ := exists_uniform_vector_growth hK hne hunit
  obtain ⟨L, hL⟩ := hK.isBounded.exists_norm_le
  have hLp : 0 < L := (norm_pos_iff.mpr (hunit A hA).ne_zero).trans_le (hL A hA)
  have hq : 0 < m / L := div_pos hm hLp
  intro u hu
  have hun : ‖u‖ = 1 := by
    have hu₀ := Set.mem_iInter.mp hu 0
    have h : u ∈ Metric.sphere (0 : E d) 1 := closure_minimal (fun v hv ↦ by
      simpa [Metric.mem_sphere, dist_zero_right] using hv.1) Metric.isClosed_sphere hu₀
    simpa [Metric.mem_sphere, dist_zero_right] using h
  have hun₀ : u ≠ 0 := by intro h; simp [h] at hun
  have huA : act A u ≠ 0 := fun h ↦ hun₀ (act_injective_of_isUnit (hunit A hA)
    (h.trans (map_zero (op A)).symm))
  refine Set.mem_iInter.mpr fun n ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have ht : Tendsto (fun j : ℕ ↦ 2 * (D * θ ^ j) / (m / L)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁
    simpa only [mul_zero, zero_div] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul h)).div_const (m / L)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 _ (half_pos hε))
  let δ := ε * m / (4 * L)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.mp (Set.mem_iInter.mp hu (max n N)) δ hδ
  obtain ⟨hvn, w, hwlen, hwne, hw, e, he, hwe, _⟩ := hv
  have hAw : ∀ M ∈ A :: w, M ∈ K := by
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact hA
    · exact hw M hM
  obtain ⟨f, hf, e', he', htop, herr⟩ :=
    exists_dominantOutput hunit D θ hgap (show A :: w ≠ [] by simp) hAw
  have hfn : ‖f‖ = 1 := hf.1
  have hpn : 0 < ‖w.prod‖ :=
    norm_pos_iff.mpr (List.prod_isUnit fun M hM ↦ hunit M (hw M hM)).ne_zero
  have hAwp : 0 < ‖(A :: w).prod‖ :=
    norm_pos_iff.mpr (List.prod_isUnit fun M hM ↦ hunit M (hAw M hM)).ne_zero
  have hvA : act A v ≠ 0 := by
    have hh := hvec A hA v
    rw [hvn, mul_one] at hh
    exact norm_pos_iff.mp (hm.trans_le hh)
  have hEq : op (A :: w).prod e = ‖w.prod‖ • act A v := by
    rw [List.prod_cons, show op (A * w.prod) e = act (A * w.prod) e by rfl,
      act_mul, show act w.prod e = op w.prod e by rfl, hwe, act_smul]
  have hfrac : (m / L) * ‖op (A :: w).prod‖ ≤ ‖op (A :: w).prod e‖ := by
    rw [hEq, norm_smul, Real.norm_of_nonneg hpn.le, ← Matrix.cstar_norm_def, List.prod_cons]
    have hleft := (norm_mul_le A w.prod).trans
      (mul_le_mul_of_nonneg_right (hL A hA) hpn.le)
    have hright := hvec A hA v
    rw [hvn, mul_one] at hright
    calc
      _ ≤ (m / L) * (L * ‖w.prod‖) := mul_le_mul_of_nonneg_left hleft hq.le
      _ = ‖w.prod‖ * m := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hright hpn.le
  obtain ⟨s, hs, hnear⟩ := normalized_image_near_output (norm_pos_iff.mp hAwp) hfn he hq
    hfrac herr
  change ‖normalize (op (A :: w).prod e) - s • f‖ ≤ _ at hnear
  rw [hEq, normalize_smul_of_pos hpn] at hnear
  have hn : n ≤ (A :: w).length := (le_max_left _ _).trans
    (hwlen.trans (by simp))
  have hN' : N ≤ (A :: w).length := (le_max_right _ _).trans
    (hwlen.trans (by simp))
  have hsnear : ‖normalize (act A v) - s • f‖ < ε / 2 := hnear.trans_lt (hN _ hN')
  have huAv : ‖normalize (act A u) - normalize (act A v)‖ < ε / 2 := by
    have h0 := norm_normalize_sub_normalize_le huA hvA
    have hav := hvec A hA u
    rw [hun, mul_one] at hav
    have he₀ : ‖act A u - act A v‖ ≤ L * ‖u - v‖ := by
      change ‖op A u - op A v‖ ≤ _
      rw [← map_sub]
      exact ((op A).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hL A hA) (norm_nonneg _))
    have huv' : ‖u - v‖ < δ := by simpa only [dist_eq_norm] using huv
    refine h0.trans_lt ((div_le_div_of_nonneg_left (by positivity) hm hav).trans_lt ?_)
    apply (div_lt_iff₀ hm).mpr
    have hl := mul_lt_mul_of_pos_left huv' hLp
    have hδ' : L * δ = ε * m / 4 := by dsimp [δ]; field_simp
    rw [hδ'] at hl
    linarith
  refine ⟨s • f, dominantOutputs_smul_sign (dominantOutputs_mono hn hf) hs, ?_⟩
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (normalize (act A v)) _).trans_lt
    (by linarith)

end

end DominatedMatrixGames
