import EvolutionDilation.Evolution
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Exact factorization through continuous paths
-/

open ContinuousLinearMap Set

namespace EvolutionDilation

universe u v
variable {𝕜 : Type v} [RCLike 𝕜]
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Jointly strongly continuous contractive maps on the time triangle factor
exactly through the space of continuous paths. -/
theorem exists_path_factorization {b : ℝ} (hb : 0 ≤ b)
    (T : ℝ → ℝ → X →L[𝕜] X)
    (hdiag : ∀ t ∈ Set.Icc 0 b, T t t = 1)
    (hsot : ∀ x : X, ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2 x) (Delta b))
    (hcontract : ∀ p ∈ Delta b, ‖T p.1 p.2‖ ≤ 1) :
    ∃ (J : Set.Icc (0 : ℝ) b → X →L[𝕜] C(Set.Icc (0 : ℝ) b, X))
      (Q : Set.Icc (0 : ℝ) b → C(Set.Icc (0 : ℝ) b, X) →L[𝕜] X),
      (∀ s x, ‖J s x‖ = ‖x‖) ∧ (∀ x, Continuous (fun s => J s x)) ∧
      (∀ f, Continuous (fun t => Q t f)) ∧ (∀ t, ‖Q t‖ ≤ 1) ∧
      ∀ t s, s ≤ t → Q t ∘L J s = T t s := by
  let I := Set.Icc (0 : ℝ) b
  let _ : Nonempty I := ⟨⟨0, le_rfl, hb⟩⟩
  let γ (p : I × I) : ℝ × ℝ := (max (p.2 : ℝ) p.1, p.1)
  have hleft : Continuous (fun p : I × I => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hright : Continuous (fun p : I × I => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hγ : Continuous γ := (hright.max hleft).prodMk hleft
  have hγmem (p : I × I) : γ p ∈ Delta b :=
    ⟨p.1.2.1, le_max_right _ _, max_le p.2.2.2 p.1.2.2⟩
  have happ (x : X) : Continuous (fun p : I × I => T (γ p).1 (γ p).2 x) :=
    (hsot x).comp_continuous hγ hγmem
  let F (s : I) (x : X) : C(I, X) :=
    ⟨fun t => T (γ (s, t)).1 (γ (s, t)).2 x, (happ x).comp
      (continuous_const.prodMk continuous_id)⟩
  have hF (s : I) (x : X) : ‖F s x‖ ≤ ‖x‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖T (γ (s, t)).1 (γ (s, t)).2 x‖ ≤ ‖x‖
    simpa only [one_mul] using le_of_opNorm_le _ (hcontract _ (hγmem (s, t))) x
  let J (s : I) : X →L[𝕜] C(I, X) :=
    LinearMap.mkContinuous
      { toFun := F s
        map_add' := fun x y => by
          ext t
          simpa only [F, ContinuousMap.coe_mk, ContinuousMap.add_apply] using
            map_add (T (γ (s, t)).1 (γ (s, t)).2) x y
        map_smul' := fun c x => by
          ext t
          simpa only [F, ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply] using
            map_smul (T (γ (s, t)).1 (γ (s, t)).2) c x }
      1 (fun x => by simpa using hF s x)
  let Q (t : I) : C(I, X) →L[𝕜] X := ContinuousMap.evalCLM 𝕜 t
  refine ⟨J, Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro s x
    change ‖F s x‖ = ‖x‖
    refine le_antisymm (hF s x) ?_
    have hs := (F s x).norm_coe_le_norm s
    change ‖T (max (s : ℝ) s) s x‖ ≤ ‖F s x‖ at hs
    simpa [max_self, hdiag s s.2] using hs
  · intro x
    change Continuous (fun s => F s x)
    exact ContinuousMap.continuous_of_continuous_uncurry _ (happ x)
  · intro f
    exact f.continuous
  · intro t
    exact (Q t).opNorm_le_bound zero_le_one fun f => by
      change ‖f t‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using f.norm_coe_le_norm t
  · intro t s hst
    ext x
    change T (max (t : ℝ) s) s x = T t s x
    rw [max_eq_left (show (s : ℝ) ≤ t from hst)]

end EvolutionDilation
