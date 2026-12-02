import UnitaryDilation.Evolution
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Connected

/-! The finite-dimensional target assertion of the evolution-dilation corollary. -/

open ContinuousLinearMap
open scoped InnerProductSpace

namespace UnitaryDilation

universe u v w

variable {𝕜 : Type v} [RCLike 𝕜]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private abbrev Times (b : ℝ) := Set.Icc (0 : ℝ) b

private theorem mem_unitary_of_adjoint_comp_eq_one [FiniteDimensional 𝕜 H]
    (A : H →L[𝕜] H) (hA : A.adjoint ∘L A = 1) :
    A ∈ unitary (H →L[𝕜] H) := by
  have hinj := (A.isometry_iff_adjoint_comp_self.mpr hA).injective
  have hsurj : Function.Surjective A :=
    LinearMap.surjective_of_injective (f := A.toLinearMap) hinj
  refine Unitary.mem_iff.mpr ⟨hA, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := hsurj x
  change A (A.adjoint (A y)) = A y
  have hy : A.adjoint (A y) = y := congrArg (fun M : H →L[𝕜] H => M y) hA
  rw [hy]

/-- Equal past spans leave no room for the residual orthogonal to the earlier span. -/
private theorem unitary_of_equal_past_spans [FiniteDimensional 𝕜 H]
    {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H} (hT : IsEvolutionFamily b T)
    (f : Times b → H →L[𝕜] F)
    (hgram : ∀ t s, s ≤ t → (f t).adjoint ∘L f s = T t s)
    (E : Times b → Submodule 𝕜 F)
    (hE : ∀ t, E t = Submodule.span 𝕜 {z | ∃ q ≤ t, ∃ x, f q x = z})
    {s t : Times b} (hst : s ≤ t) (heq : E s = E t) :
    T t s ∈ unitary (H →L[𝕜] H) := by
  have hrev (q r : Times b) (hqr : q ≤ r) :
      (f q).adjoint ∘L f r = (T r q).adjoint := by
    rw [← hgram r q hqr, adjoint_comp, adjoint_adjoint]
  have hf_eq (x : H) : f t x = f s ((T t s).adjoint x) := by
    let z := f t x - f s ((T t s).adjoint x)
    have hzt : z ∈ E t := by
      rw [hE]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨t, le_rfl, x, rfl⟩)
        (Submodule.subset_span ⟨s, hst, (T t s).adjoint x, rfl⟩)
    have hzorth : z ∈ (E s)ᗮ := by
      rw [Submodule.mem_orthogonal]
      have hle : E s ≤ (𝕜 ∙ z)ᗮ := by
        rw [hE]
        apply Submodule.span_le.mpr
        rintro _ ⟨q, hqs, y, rfl⟩
        apply (Submodule.mem_orthogonal_singleton_iff_inner_left (u := z)).mpr
        rw [← adjoint_inner_right (f q), show (f q).adjoint z =
            ((f q).adjoint ∘L f t) x - ((f q).adjoint ∘L f s) ((T t s).adjoint x) by
              exact map_sub _ _ _,
          hrev q t (hqs.trans hst), hrev q s hqs,
          ← hT.comp t s q q.2.1 hqs hst t.2.2, adjoint_comp, comp_apply, sub_self, inner_zero_right]
      exact fun y hy => (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hy))
    have hz : z ∈ E s ⊓ (E s)ᗮ := ⟨heq ▸ hzt, hzorth⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hz
    exact sub_eq_zero.mp hz
  have hcoiso : (T t s).adjoint.adjoint ∘L (T t s).adjoint = 1 := by
    rw [adjoint_adjoint]
    ext x
    change (T t s) ((T t s).adjoint x) = x
    calc
      T t s ((T t s).adjoint x) = (f t).adjoint (f s ((T t s).adjoint x)) :=
        congrArg (fun A : H →L[𝕜] H => A ((T t s).adjoint x)) (hgram t s hst).symm
      _ = (f t).adjoint (f t x) := congrArg ((f t).adjoint) (hf_eq x).symm
      _ = x := by rw [← comp_apply, hgram t t le_rfl, hT.diag t t.2, one_apply_eq_self]
  exact Unitary.star_mem_iff.mp (mem_unitary_of_adjoint_comp_eq_one _ hcoiso)

/-- On a finite target the past-span ranks are finite in number. Strong continuity then
rules out loss of norm, because the norm path is constant on each rank fiber. -/
private theorem unitary_of_finite_gram_realization
    [FiniteDimensional 𝕜 H] [FiniteDimensional 𝕜 F]
    {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H} (hT : IsEvolutionFamily b T)
    (f : Times b → H →L[𝕜] F)
    (hgram : ∀ t s, s ≤ t → (f t).adjoint ∘L f s = T t s) :
    ∀ p ∈ Delta b, T p.1 p.2 ∈ unitary (H →L[𝕜] H) := by
  classical
  intro p hp
  let zero : Times b := ⟨0, le_rfl, hp.1.trans (hp.2.1.trans hp.2.2)⟩
  let E (t : Times b) : Submodule 𝕜 F := Submodule.span 𝕜 {z | ∃ q ≤ t, ∃ x, f q x = z}
  have hmono : Monotone E := fun _ _ hst => Submodule.span_mono <| by
    rintro _ ⟨r, hr, x, rfl⟩
    exact ⟨r, hr.trans hst, x, rfl⟩
  have hnorm (x : H) (s t : Times b) (hst : s ≤ t)
      (hd : Module.finrank 𝕜 (E s) = Module.finrank 𝕜 (E t)) :
      ‖T t 0 x‖ = ‖T s 0 x‖ := by
    have he := Submodule.eq_of_le_of_finrank_le (hmono hst) hd.ge
    have hu := unitary_of_equal_past_spans hT f hgram E (fun _ => rfl) hst he
    rw [← hT.comp t s 0 le_rfl s.2.1 hst t.2.2, comp_apply]
    exact norm_map_of_mem_unitary hu _
  have hconstant (x : H) (t : Times b) : ‖T t 0 x‖ = ‖x‖ := by
    let g (s : Times b) := ‖T s 0 x‖
    have hg : Continuous g :=
      ((hT.sot x).comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun s => ⟨le_rfl, s.2.1, s.2.2⟩).norm
    let pick (y : Set.range g) : Times b := Classical.choose y.2
    let rank (y : Set.range g) : Fin (Module.finrank 𝕜 F + 1) :=
      ⟨Module.finrank 𝕜 (E (pick y)), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩
    have hinj : Function.Injective rank := by
      intro a b hab
      apply Subtype.ext
      have hd := congrArg Fin.val hab
      have he : g (pick a) = g (pick b) := by
        rcases le_total (pick a) (pick b) with h | h
        · exact (hnorm x _ _ h hd).symm
        · exact hnorm x _ _ h hd.symm
      exact (Classical.choose_spec a.2).symm.trans (he.trans (Classical.choose_spec b.2))
    let : Finite (Set.range g) := Finite.of_injective rank hinj
    have hf : (Set.range g).Finite := Set.toFinite _
    let : PreconnectedSpace (Times b) := Subtype.preconnectedSpace isPreconnected_Icc
    have hcon : IsPreconnected (Set.range g) := isPreconnected_range hg
    have hsub : (Set.range g).Subsingleton :=
      ((Set.range g).subsingleton_or_nontrivial).resolve_right
        (fun hn => (hcon.infinite_of_nontrivial hn) hf)
    have he := hsub (Set.mem_range_self t) (Set.mem_range_self zero)
    change ‖T t 0 x‖ = ‖T 0 0 x‖ at he
    simpa only [hT.diag 0 zero.2, one_apply_eq_self] using he
  have hbase (t : Times b) : T t 0 ∈ unitary (H →L[𝕜] H) :=
    mem_unitary_of_adjoint_comp_eq_one _ ((T t 0).norm_map_iff_adjoint_comp_self.mp
      (fun x => hconstant x t))
  let t : Times b := ⟨p.1, hp.1.trans hp.2.1, hp.2.2⟩
  let s : Times b := ⟨p.2, hp.1, hp.2.1.trans hp.2.2⟩
  have hc := hT.comp t s 0 le_rfl s.2.1 hp.2.1 t.2.2
  have hU : T t 0 * star (T s 0) ∈ unitary (H →L[𝕜] H) :=
    (unitary _).mul_mem (hbase t) (Unitary.star_mem (hbase s))
  have heq : T t 0 * star (T s 0) = T t s := by
    change T t s * T s 0 = T t 0 at hc
    rw [← hc, mul_assoc, Unitary.mul_star_self_of_mem (hbase s), mul_one]
  exact heq ▸ hU

/-- A finite-dimensional ambient unitary compression forces every transition to be unitary. -/
theorem unitary_of_finiteDimensional_dilation [FiniteDimensional 𝕜 F]
    {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H} (hT : IsEvolutionFamily b T)
    (r : H →ₗᵢ[𝕜] F) (U : ℝ → ℝ → F →L[𝕜] F) (hU : IsEvolutionFamily b U)
    (hunitary : ∀ p ∈ Delta b, U p.1 p.2 ∈ unitary (F →L[𝕜] F))
    (hcompression : ∀ p ∈ Delta b,
      T p.1 p.2 = r.toContinuousLinearMap.adjoint ∘L U p.1 p.2 ∘L r.toContinuousLinearMap) :
    ∀ p ∈ Delta b, T p.1 p.2 ∈ unitary (H →L[𝕜] H) := by
  let : FiniteDimensional 𝕜 H := FiniteDimensional.of_injective r.toLinearMap r.injective
  let f (t : Times b) := (U t 0).adjoint ∘L r.toContinuousLinearMap
  refine unitary_of_finite_gram_realization hT f fun t s hst => ?_
  have hsU := Unitary.mul_star_self_of_mem (hunitary (s, 0) ⟨le_rfl, s.2.1, s.2.2⟩)
  change U s 0 ∘L (U s 0).adjoint = 1 at hsU
  have hc := hU.comp t s 0 le_rfl s.2.1 hst t.2.2
  dsimp only [f]
  rw [adjoint_comp, adjoint_adjoint, hcompression (t, s) ⟨s.2.1, hst, t.2.2⟩]
  simp only [comp_assoc]
  rw [← hc]
  simp only [comp_assoc, ← comp_assoc (U s 0), hsU, one_def, id_comp]

/-- A finite-dimensional evolution has a finite-dimensional unitary dilation precisely
when its own transitions are unitary. -/
theorem exists_finiteDimensional_unitaryDilation_iff [FiniteDimensional 𝕜 H]
    {b : ℝ} {T : ℝ → ℝ → H →L[𝕜] H} (hT : IsEvolutionFamily b T) :
    (∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace 𝕜 F) (_ : CompleteSpace F)
      (_ : FiniteDimensional 𝕜 F) (r : H →ₗᵢ[𝕜] F) (U : ℝ → ℝ → F →L[𝕜] F),
      IsEvolutionFamily b U ∧ (∀ p ∈ Delta b, U p.1 p.2 ∈ unitary (F →L[𝕜] F)) ∧
      ∀ p ∈ Delta b,
        T p.1 p.2 = r.toContinuousLinearMap.adjoint ∘L U p.1 p.2 ∘L r.toContinuousLinearMap) ↔
    ∀ p ∈ Delta b, T p.1 p.2 ∈ unitary (H →L[𝕜] H) := by
  constructor
  · rintro ⟨F, _, _, _, _, r, U, hU, hu, hc⟩
    exact unitary_of_finiteDimensional_dilation hT r U hU hu hc
  · intro hu
    refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
      LinearIsometry.id, T, hT, hu, ?_⟩
    intro p _
    change T p.1 p.2 = (1 : H →L[𝕜] H).adjoint ∘L T p.1 p.2 ∘L 1
    rw [adjoint_one]
    simp [one_def]

end UnitaryDilation
