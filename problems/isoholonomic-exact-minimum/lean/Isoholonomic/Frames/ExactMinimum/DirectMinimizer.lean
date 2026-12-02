import Isoholonomic.Frames.ExactMinimum.WeakHilbert
import Isoholonomic.Frames.ExactMinimum.WeakIntegral

open Filter MeasureTheory
open scoped Topology

namespace IsoholonomicDirectMinimizer

variable {K E F : Type*}
variable [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
variable [SecondCountableTopology K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The curve and control satisfy an integral evolution equation. -/
def IsIntegralCurve {μ : Measure K} (B : F →L[ℝ] E →L[ℝ] F)
    (s : K → Set K) (t₀ : K) (Q : C(K, F)) (u : Lp E 2 μ) : Prop :=
  ∀ t, Q t = Q t₀ + ∫ z in s t, B (Q z) (u z) ∂μ


section Compactness

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace V]

/-- Arzelà–Ascoli for a sequence with a common compact range. -/
theorem trajectory_subsequence_of_equicontinuity
    (Q : ℕ → C(X, V)) (S : Set V) (hS : IsCompact S)
    (hIn : ∀ n t, Q n t ∈ S) (hEqui : Equicontinuous fun n t => Q n t) :
    ∃ q : C(X, V), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (Q ∘ ψ) atTop (𝓝 q) := by
  let P : Set (BoundedContinuousFunction X V) := Set.range (fun n =>
    BoundedContinuousFunction.mkOfCompact (Q n))
  let idx (f : P) : ℕ := Classical.choose f.property
  have hf (f : P) : BoundedContinuousFunction.mkOfCompact (Q (idx f)) = (f :
    BoundedContinuousFunction X V) :=
    Classical.choose_spec f.property
  have hFamily : (fun f : P => ((f : BoundedContinuousFunction X V) : X → V)) = (fun n t => Q n t) ∘
    idx := by
    funext f t
    rw [← hf f]
    rfl
  have hEquiP : Equicontinuous (fun f : P => ((f : BoundedContinuousFunction X V) : X → V)) := by
    rw [hFamily]
    exact hEqui.comp idx
  have hcompact := BoundedContinuousFunction.arzela_ascoli S hS P
    (fun f t hf' => by obtain ⟨n, rfl⟩ := hf'; exact hIn n t) hEquiP
  obtain ⟨q, _, ψ, hψ, hconv⟩ :=
    hcompact.isSeqCompact (x := fun n => BoundedContinuousFunction.mkOfCompact (Q n))
      (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨q.toContinuousMap, ψ, hψ, ?_⟩
  exact ((ContinuousMap.isometryEquivBoundedOfCompact X V).symm.isometry.continuous.tendsto q).comp
    hconv

omit [CompactSpace X] in
/-- Pointwise range restrictions and endpoint restrictions in closed sets are closed in the
uniform topology. -/
theorem isClosed_range_and_endpoint_constraints
    (S A₀ A₁ : Set V) (hS : IsClosed S) (hA₀ : IsClosed A₀) (hA₁ : IsClosed A₁)
    (t₀ t₁ : X) :
    IsClosed {Q : C(X, V) | (∀ t, Q t ∈ S) ∧ Q t₀ ∈ A₀ ∧ Q t₁ ∈ A₁} := by
  have hpoint : IsClosed {Q : C(X, V) | ∀ t, Q t ∈ S} := by
    have heq : {Q : C(X, V) | ∀ t, Q t ∈ S} = ⋂ t : X, (fun Q : C(X, V) => Q t) ⁻¹' S := by
      ext Q
      simp
    rw [heq]
    exact isClosed_iInter (fun t => hS.preimage (continuous_eval_const t))
  exact hpoint.inter ((hA₀.preimage (continuous_eval_const t₀)).inter
    (hA₁.preimage (continuous_eval_const t₁)))

end Compactness

section Minimize

variable {μ : Measure K} [IsFiniteMeasure μ] [TopologicalSpace.SeparableSpace (Lp E 2 μ)]
variable [FiniteDimensional ℝ F]

/-- The direct method for an integral evolution with closed trajectory constraints.
It requires uniform subsequential compactness for admissible trajectories whose controls
have uniformly bounded `L²` norm. -/
theorem exists_energy_minimizer_of_uniform_subsequence
    (B : F →L[ℝ] E →L[ℝ] F) (s : K → Set K) (hs : ∀ t, MeasurableSet (s t)) (t₀ : K)
    (A : Set C(K, F)) (hA : IsClosed A)
    (hne : ∃ Q ∈ A, ∃ u : Lp E 2 μ, IsIntegralCurve B s t₀ Q u)
    (hcompact : ∀ (Q : ℕ → C(K, F)) (u : ℕ → Lp E 2 μ) (R : ℝ),
      (∀ n, Q n ∈ A) → (∀ n, IsIntegralCurve B s t₀ (Q n) (u n)) →
      (∀ n, ‖u n‖ ≤ R) →
      ∃ q : C(K, F), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (Q ∘ ψ) atTop (𝓝 q)) :
    ∃ Q ∈ A, ∃ u : Lp E 2 μ, IsIntegralCurve B s t₀ Q u ∧
      ∀ (Q' : C(K, F)) (u' : Lp E 2 μ), Q' ∈ A → IsIntegralCurve B s t₀ Q' u' →
        ‖u‖ ^ 2 ≤ ‖u'‖ ^ 2 := by
  let J : Set ℝ := {r | ∃ Q ∈ A, ∃ u : Lp E 2 μ, IsIntegralCurve B s t₀ Q u ∧ r = ‖u‖}
  have hJ : J.Nonempty := by
    obtain ⟨Q, hQ, u, hu⟩ := hne
    exact ⟨‖u‖, Q, hQ, u, hu, rfl⟩
  have hJbelow : BddBelow J := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, u, _, rfl⟩
    exact norm_nonneg u
  obtain ⟨a, ha, hlim, hmem⟩ := exists_seq_tendsto_sInf hJ hJbelow
  have hchoices (n : ℕ) : ∃ Q ∈ A, ∃ u : Lp E 2 μ,
      IsIntegralCurve B s t₀ Q u ∧ a n = ‖u‖ := hmem n
  choose Q hQA u hcurve hnorm using hchoices
  let R := a 0
  have hbound (n : ℕ) : ‖u n‖ ≤ R := by
    rw [← hnorm n]
    exact ha (Nat.zero_le n)
  have hnormlim : Tendsto (fun n => ‖u n‖) atTop (𝓝 (sInf J)) := by
    simpa only [← hnorm] using hlim
  obtain ⟨x, φ, hφ, hweak, _, hle⟩ := IsoholonomicWeakHilbert.weakSubsequence_along_liminf u R
    hbound
  have hxnorm : ‖x‖ ≤ sInf J := hnormlim.liminf_eq ▸ hle
  obtain ⟨q, ψ, hψ, hq⟩ :=
    hcompact (Q ∘ φ) (u ∘ φ) R (fun n => hQA (φ n)) (fun n => hcurve (φ n))
      (fun n => hbound (φ n))
  let θ := φ ∘ ψ
  have hweak' : IsoholonomicWeakHilbert.WeaklyTendsto (u ∘ θ) x :=
    fun z => (hweak z).comp hψ.tendsto_atTop
  have hclosed : q ∈ A := hA.mem_of_tendsto hq (Eventually.of_forall fun n => hQA (θ n))
  have hcurve' : IsIntegralCurve B s t₀ q x :=
    IsoholonomicWeakIntegral.integralEquation_of_weakLimit B s hs t₀ (Q ∘ θ) q hq
      (u ∘ θ) x R (fun n => hbound (θ n)) hweak' (fun n => hcurve (θ n))
  refine ⟨q, hclosed, x, hcurve', ?_⟩
  intro Q' u' hQ' hu'
  have hnormle : ‖x‖ ≤ ‖u'‖ := hxnorm.trans (csInf_le hJbelow ⟨Q', hQ', u', hu', rfl⟩)
  exact pow_le_pow_left₀ (norm_nonneg x) hnormle 2


/-- Direct-method attainment when bounded-control families are equicontinuous and admissible
trajectories take values in a common compact set. -/
theorem exists_energy_minimizer_of_equicontinuity
    (B : F →L[ℝ] E →L[ℝ] F) (s : K → Set K) (hs : ∀ t, MeasurableSet (s t)) (t₀ : K)
    (A : Set C(K, F)) (hA : IsClosed A)
    (hne : ∃ Q ∈ A, ∃ u : Lp E 2 μ, IsIntegralCurve B s t₀ Q u)
    (S : Set F) (hS : IsCompact S) (hIn : ∀ Q ∈ A, ∀ t, Q t ∈ S)
    (hEqui : ∀ (Q : ℕ → C(K, F)) (u : ℕ → Lp E 2 μ) (R : ℝ),
      (∀ n, Q n ∈ A) → (∀ n, IsIntegralCurve B s t₀ (Q n) (u n)) →
      (∀ n, ‖u n‖ ≤ R) → Equicontinuous (fun n t => Q n t)) :
    ∃ Q ∈ A, ∃ u : Lp E 2 μ, IsIntegralCurve B s t₀ Q u ∧
      ∀ (Q' : C(K, F)) (u' : Lp E 2 μ), Q' ∈ A → IsIntegralCurve B s t₀ Q' u' →
        ‖u‖ ^ 2 ≤ ‖u'‖ ^ 2 := by
  apply exists_energy_minimizer_of_uniform_subsequence B s hs t₀ A hA hne
  intro Q u R hQA hQu hR
  exact trajectory_subsequence_of_equicontinuity Q S hS (fun n t => hIn (Q n) (hQA n) t)
    (hEqui Q u R hQA hQu hR)

end Minimize

end IsoholonomicDirectMinimizer

#print axioms IsoholonomicDirectMinimizer.exists_energy_minimizer_of_uniform_subsequence
#print axioms IsoholonomicDirectMinimizer.trajectory_subsequence_of_equicontinuity
#print axioms IsoholonomicDirectMinimizer.isClosed_range_and_endpoint_constraints
#print axioms IsoholonomicDirectMinimizer.exists_energy_minimizer_of_equicontinuity
