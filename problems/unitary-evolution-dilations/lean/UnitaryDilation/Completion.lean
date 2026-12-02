import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A strongly continuous family of isometries and adjoints admits a unitary completion on
the Hilbert sum. -/

open ContinuousLinearMap Filter Topology

namespace UnitaryDilation

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The fixed isometric embedding into the first summand. -/
noncomputable def firstSummand : E →ₗᵢ[𝕜] WithLp 2 (E × F) where
  toLinearMap := (WithLp.linearEquiv 2 𝕜 (E × F)).symm.toLinearMap.comp (LinearMap.inl 𝕜 E F)
  norm_map' x := by
    change ‖WithLp.toLp 2 (x, (0 : F))‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp

@[simp] theorem firstSummand_adjoint_apply (x : WithLp 2 (E × F)) :
    (firstSummand (𝕜 := 𝕜) (E := E) (F := F)).toContinuousLinearMap.adjoint x = x.fst := by
  apply ext_inner_right 𝕜
  intro y
  rw [adjoint_inner_left]
  change inner 𝕜 x (WithLp.toLp 2 (y, (0 : F))) = inner 𝕜 x.fst y
  simp [WithLp.prod_inner_apply]

/-- The unitary completion of an isometry, in block form
`[[0, f†], [f, 1 - f f†]]`. -/
noncomputable def featureFlip (f : E →L[𝕜] F) : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap ∘L
    ((f.adjoint ∘L WithLp.sndL 2 𝕜 E F).prod
      ((f ∘L WithLp.fstL 2 𝕜 E F) + (1 - f ∘L f.adjoint) ∘L WithLp.sndL 2 𝕜 E F))

@[simp] theorem featureFlip_apply (f : E →L[𝕜] F) (x : WithLp 2 (E × F)) :
    featureFlip f x =
      WithLp.toLp 2 (f.adjoint x.snd, f x.fst + (x.snd - f (f.adjoint x.snd))) :=
  rfl

theorem featureFlip_star (f : E →L[𝕜] F) : star (featureFlip f) = featureFlip f := by
  rw [star_eq_adjoint]
  apply (eq_adjoint_iff _ _).mpr ?_ |>.symm
  intro x y
  simp only [featureFlip_apply, WithLp.prod_inner_apply, WithLp.fst, WithLp.snd,
    inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, adjoint_inner_left,
    adjoint_inner_right]
  rw [← adjoint_inner_right f (f.adjoint x.ofLp.2) y.ofLp.2,
    ← adjoint_inner_left f (f.adjoint y.ofLp.2) x.ofLp.2]
  abel

theorem featureFlip_mem_unitary (f : E →L[𝕜] F) (hf : f.adjoint ∘L f = 1) :
    featureFlip f ∈ unitary (WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F)) := by
  have hleft (x : E) : f.adjoint (f x) = x :=
    congrArg (fun A : E →L[𝕜] E => A x) hf
  have hsq : featureFlip f * featureFlip f = 1 := by
    ext x
    simp only [mul_apply_eq_comp, featureFlip_apply, WithLp.fst, WithLp.snd,
      map_add, map_sub, hleft, sub_self, add_zero, one_apply_eq_self]
    rw [show f (f.adjoint x.ofLp.2) +
      (f x.ofLp.1 + (x.ofLp.2 - f (f.adjoint x.ofLp.2)) - f x.ofLp.1) = x.ofLp.2 by abel]
  simp [Unitary.mem_iff, featureFlip_star, hsq]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Pointwise convergence of uniformly contractive maps persists on convergent inputs. -/
theorem tendsto_apply_of_contractions {X : Type*} {l : Filter X} {A : X → E →L[𝕜] F}
    {A₀ : E →L[𝕜] F} (hA : ∀ᶠ t in l, ‖A t‖ ≤ 1)
    (h : ∀ x, Tendsto (fun t => A t x) l (𝓝 (A₀ x)))
    {v : X → E} {v₀ : E} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun t => A t (v t)) l (𝓝 (A₀ v₀)) := by
  have hdiff : Tendsto (fun t => A t (v t - v₀)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun t => ‖v t - v₀‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hA] with t ht
      exact (A t).le_of_opNorm_le ht _ |>.trans_eq (one_mul _)
    · simpa using (hv.sub (tendsto_const_nhds (x := v₀))).norm
  simpa [map_sub] using hdiff.add (h v₀)

/-- Strong continuity of the two blocks implies strong continuity of the completion. -/
theorem continuous_featureFlip {X : Type*} [TopologicalSpace X] (f : X → E →L[𝕜] F)
    (hf : ∀ t, (f t).adjoint ∘L f t = 1)
    (h : ∀ x, Continuous (fun t => f t x))
    (ha : ∀ y, Continuous (fun t => (f t).adjoint y))
    (z : WithLp 2 (E × F)) :
    Continuous (fun t => featureFlip (f t) z) := by
  have hb : ∀ t, ‖f t‖ ≤ 1 := fun t =>
    (f t).opNorm_le_bound zero_le_one fun x => by
      simpa only [one_mul] using le_of_eq ((f t).norm_map_iff_adjoint_comp_self.mpr (hf t) x)
  have hc : Continuous (fun t => f t ((f t).adjoint z.snd)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact tendsto_apply_of_contractions (Eventually.of_forall hb)
      (fun x => (h x).continuousAt) (ha z.snd).continuousAt
  simp only [featureFlip_apply]
  exact (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.continuous.comp
    ((ha z.snd).prodMk ((h z.fst).add ((continuous_const (y := z.snd)).sub hc)))

end UnitaryDilation
