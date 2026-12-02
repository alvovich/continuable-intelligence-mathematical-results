import DominatedMatrixGames.DominatedProduct

namespace DominatedMatrixGames

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator Topology

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

private abbrev E (d : Type*) [Fintype d] := EuclideanSpace ℝ d

private abbrev op (A : RealMatrix d) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) A

/-- Unit dominant output vectors of all words of at least the indicated length, with their
actual rank-one approximation guarantee. -/
def dominantOutputs (K : Set (RealMatrix d)) (D θ : ℝ) (n : ℕ) : Set (E d) :=
  {v | ‖v‖ = 1 ∧ ∃ w : List (RealMatrix d), n ≤ w.length ∧ w ≠ [] ∧ (∀ M ∈ w, M ∈ K) ∧
    ∃ e : E d, ‖e‖ = 1 ∧ op w.prod e = ‖w.prod‖ • v ∧
      ‖‖w.prod‖⁻¹ • op w.prod - rankOne ℝ v e‖ ≤ D * θ ^ w.length}

/-- The compact output-direction limit set of the original matrix family. -/
def outputLimitSet (K : Set (RealMatrix d)) (D θ : ℝ) : Set (E d) :=
  ⋂ n : ℕ, closure (dominantOutputs K D θ n)

omit [Nonempty d] in
private theorem dominantOutputs_subset_sphere (K : Set (RealMatrix d)) (D θ : ℝ) (n : ℕ) :
    dominantOutputs K D θ n ⊆ Metric.sphere (0 : E d) 1 := by
  intro v hv
  simpa [Metric.mem_sphere, dist_zero_right] using hv.1

private theorem norm_word_pos {K : Set (RealMatrix d)} (hu : ∀ M ∈ K, IsUnit M)
    (w : List (RealMatrix d)) (hw : ∀ M ∈ w, M ∈ K) : 0 < ‖w.prod‖ :=
  norm_pos_iff.mpr (List.prod_isUnit fun M hM ↦ hu M (hw M hM)).ne_zero

/-- Each word carrying the original gap supplies a genuine dominant output in the sense above. -/
theorem exists_dominantOutput {K : Set (RealMatrix d)} (hu : ∀ M ∈ K, IsUnit M)
    (D θ : ℝ)
    (hgap : ∀ w : List (RealMatrix d), w ≠ [] → (∀ M ∈ w, M ∈ K) →
      (op w.prod).toLinearMap.singularValues 1 ≤
        D * θ ^ w.length * (op w.prod).toLinearMap.singularValues 0)
    {w : List (RealMatrix d)} (hw₀ : w ≠ []) (hw : ∀ M ∈ w, M ∈ K) :
    ∃ v ∈ dominantOutputs K D θ w.length, ∃ e : E d, ‖e‖ = 1 ∧
      op w.prod e = ‖w.prod‖ • v ∧ ‖‖w.prod‖⁻¹ • op w.prod - rankOne ℝ v e‖ ≤
        D * θ ^ w.length := by
  have hE : 0 < Module.finrank ℝ (E d) := by
    simpa only [finrank_euclideanSpace] using (Fintype.card_pos (α := d))
  have hp := norm_word_pos hu w hw
  obtain ⟨e, v, he, hv, hev, herr⟩ :=
    normalized_opNorm_gap_rankOne (op w.prod) (norm_pos_iff.mp hp) hE (hgap w hw₀ hw)
  exact ⟨v, ⟨hv, w, le_rfl, hw₀, hw, e, he, hev, herr⟩, e, he, hev, herr⟩

/-- Quasi-multiplicativity gives uniform growth on the compact set of asymptotic dominant
output directions, for words of every length. -/
theorem outputLimitSet_uniform_growth {K : Set (RealMatrix d)} (hKne : K.Nonempty)
    (hunit : ∀ M ∈ K, IsUnit M) {D θ α : ℝ} (hD : 0 < D) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hgap : ∀ w : List (RealMatrix d), w ≠ [] → (∀ M ∈ w, M ∈ K) →
      (op w.prod).toLinearMap.singularValues 1 ≤
        D * θ ^ w.length * (op w.prod).toLinearMap.singularValues 0)
    (hquasi : ∀ p q : List (RealMatrix d), (∀ M ∈ p, M ∈ K) → (∀ M ∈ q, M ∈ K) →
      α * ‖p.prod‖ * ‖q.prod‖ ≤ ‖p.prod * q.prod‖) :
    let U := outputLimitSet K D θ
    IsCompact U ∧ U.Nonempty ∧ (∀ u ∈ U, ‖u‖ = 1) ∧
      ∀ p : List (RealMatrix d), (∀ M ∈ p, M ∈ K) →
        ∀ u ∈ U, α * ‖p.prod‖ ≤ ‖act p.prod u‖ := by
  let U := outputLimitSet K D θ
  let S (n : ℕ) := closure (dominantOutputs K D θ n)
  have hS (n : ℕ) : S n ⊆ Metric.sphere (0 : E d) 1 :=
    closure_minimal (dominantOutputs_subset_sphere K D θ n) Metric.isClosed_sphere
  have hSn (n : ℕ) : (S n).Nonempty := by
    obtain ⟨M, hM⟩ := hKne
    let w := List.replicate (n + 1) M
    have hw : ∀ A ∈ w, A ∈ K := by
      intro A hA
      rw [List.eq_of_mem_replicate hA]
      exact hM
    have hw₀ : w ≠ [] := by simp [w]
    obtain ⟨v, hv, _⟩ := exists_dominantOutput hunit D θ hgap hw₀ hw
    obtain ⟨hnorm, W, hlen, hW₀, hW, e, he, hev, herror⟩ := hv
    refine ⟨v, subset_closure ?_⟩
    exact ⟨hnorm, W, (by simp [w] : n ≤ w.length).trans hlen, hW₀, hW, e, he, hev, herror⟩
  have hSa (n : ℕ) : S (n + 1) ⊆ S n := by
    apply closure_mono
    rintro v ⟨hnorm, w, hlen, hw, hmem, e, he, hev, herror⟩
    exact ⟨hnorm, w, (Nat.le_succ n).trans hlen, hw, hmem, e, he, hev, herror⟩
  have hUeq : U = ⋂ n, S n := rfl
  have hUcompact : IsCompact U :=
    (isCompact_sphere _ _).of_isClosed_subset (isClosed_iInter fun _ ↦ isClosed_closure)
      fun u hu ↦ hS 0 (Set.mem_iInter.mp hu 0)
  have hUne : U.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hSa hSn
      ((isCompact_sphere _ _).of_isClosed_subset isClosed_closure (hS 0))
      (fun _ ↦ isClosed_closure)
  refine ⟨hUcompact, hUne, fun u hu ↦ ?_, fun p hp u hu ↦ ?_⟩
  · simpa [Metric.mem_sphere, dist_zero_right] using hS 0 (Set.mem_iInter.mp hu 0)
  · have hleft (n : ℕ) : α * ‖p.prod‖ - ‖p.prod‖ * (D * θ ^ n) ≤ ‖act p.prod u‖ := by
      let T : Set (E d) := {v | α * ‖p.prod‖ - ‖p.prod‖ * (D * θ ^ n) ≤ ‖act p.prod v‖}
      have hT : IsClosed T := isClosed_le continuous_const (op p.prod).continuous.norm
      suffices hs : dominantOutputs K D θ n ⊆ T from closure_minimal hs hT (Set.mem_iInter.mp hu n)
      rintro v ⟨_, w, hn, _, hw, e, he, _, herror⟩
      have hm := norm_word_pos hunit w hw
      have hnorm : op w.prod ≠ 0 := norm_pos_iff.mp hm
      have hinc := norm_increment_of_rankOne_approx hnorm (op p.prod) he herror
      have hinc' : |‖p.prod * w.prod‖ / ‖w.prod‖ - ‖act p.prod v‖| ≤
          ‖p.prod‖ * (D * θ ^ w.length) := by
        simpa only [← map_mul, ← Matrix.cstar_norm_def, act] using hinc
      have hmul := (le_div_iff₀ hm).mpr (hquasi p w hp hw)
      have hpow : θ ^ w.length ≤ θ ^ n := pow_le_pow_of_le_one hθ.le hθ₁.le hn
      have heps := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hD.le)
        (norm_nonneg p.prod)
      change α * ‖p.prod‖ - ‖p.prod‖ * (D * θ ^ n) ≤ ‖act p.prod v‖
      linarith [(abs_le.mp hinc').2]
    have hzero : Tendsto (fun n : ℕ ↦ θ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁
    have ht : Tendsto (fun n : ℕ ↦ α * ‖p.prod‖ - ‖p.prod‖ * (D * θ ^ n)) atTop
        (𝓝 (α * ‖p.prod‖)) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul hzero))
    exact le_of_tendsto_of_tendsto' ht tendsto_const_nhds hleft

end

end DominatedMatrixGames
