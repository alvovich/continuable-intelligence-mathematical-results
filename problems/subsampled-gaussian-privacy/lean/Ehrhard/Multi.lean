import Ehrhard.Cone

/-!
# The Ehrhard inequality for convex families in all dimensions
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Ehrhard

universe u

/-- The standard Gaussian measure on `Fin k → ℝ`. -/
noncomputable abbrev γn (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ => γ

lemma γn_succ {k : ℕ} {S : Set (Fin (k + 1) → ℝ)} (hS : MeasurableSet S) :
    (γn (k + 1)).real S = ∫ x, (γn k).real {y | Fin.cons x y ∈ S} ∂γ := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => γ) 0).symm
  have hm := MeasurableEquiv.measurable
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
  rw [measureReal_def, ← hp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply (hm hS),
    ← integral_toReal]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : Prod.mk x ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm ⁻¹' S) =
        {y | (Fin.cons x y : Fin (k + 1) → ℝ) ∈ S} := by
      ext y
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    change (γn k).real (Prod.mk x ⁻¹' _) = (γn k).real _
    rw [e]
  · exact (measurable_measure_prodMk_left (hm hS)).aemeasurable
  · exact Eventually.of_forall fun x => measure_lt_top _ _

lemma measurable_cons {k : ℕ} : Measurable fun q : ℝ × (Fin k → ℝ) =>
    (Fin.cons q.1 q.2 : Fin (k + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

/-- **The Ehrhard inequality for convex families.** If `C ⊆ F × ℝᵏ` is convex with measurable
sections, then `p ↦ Φ⁻¹(γ_k(C_p))` is concave, that is, `{(p, a) | Φ a ≤ γ_k(C_p)}` is convex. -/
theorem ehrhard_family (k : ℕ) : ∀ (F : Type u) [AddCommGroup F] [Module ℝ F]
    (C : Set (F × (Fin k → ℝ))), Convex ℝ C → (∀ p, MeasurableSet (Prod.mk p ⁻¹' C)) →
    Convex ℝ {q : F × ℝ | Φ q.2 ≤ (γn k).real (Prod.mk q.1 ⁻¹' C)} := by
  induction k with
  | zero =>
    intro F _ _ C hC _
    have key : ∀ (p : F) (a : ℝ), Φ a ≤ (γn 0).real (Prod.mk p ⁻¹' C) ↔
        (p, (0 : Fin 0 → ℝ)) ∈ C := fun p a => by
      by_cases hp : (p, (0 : Fin 0 → ℝ)) ∈ C
      · have : Prod.mk p ⁻¹' C = univ := eq_univ_of_forall fun y => by
          rw [mem_preimage, Subsingleton.elim y 0]; exact hp
        simp only [this, probReal_univ, hp, (Φ_lt_one a).le]
      · have : Prod.mk p ⁻¹' C = ∅ := eq_empty_of_forall_notMem fun y hy => by
          rw [mem_preimage, Subsingleton.elim y 0] at hy; exact hp hy
        simp only [this, measureReal_empty, hp, (Φ_pos a).not_ge]
    intro q₀ h₀ q₁ h₁ a b ha hb hab
    have h₀' := (key _ _).1 h₀
    have h₁' := (key _ _).1 h₁
    refine (key _ _).2 ?_
    have := hC h₀' h₁' ha hb hab
    rwa [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_zero, add_zero] at this
  | succ k ih =>
    intro F _ _ C hC hm
    -- the sections over `(p, x)`
    let C' : Set ((F × ℝ) × (Fin k → ℝ)) :=
      {q | (q.1.1, (Fin.cons q.1.2 q.2 : Fin (k + 1) → ℝ)) ∈ C}
    have hC' : Convex ℝ C' := by
      intro q₀ h₀ q₁ h₁ a b ha hb hab
      have := hC h₀ h₁ ha hb hab
      change (a • q₀.1.1 + b • q₁.1.1, (Fin.cons (a * q₀.1.2 + b * q₁.1.2)
        (a • q₀.2 + b • q₁.2) : Fin (k + 1) → ℝ)) ∈ C
      convert! this using 2
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have hm' : ∀ q, MeasurableSet (Prod.mk q ⁻¹' C') := fun q =>
      (measurable_cons.comp (measurable_prodMk_left (x := q.2))) (hm q.1)
    have h := ih (F × ℝ) C' hC' hm'
    have hmv : ∀ p, Measurable fun x => (γn k).real (Prod.mk (p, x) ⁻¹' C') := fun p =>
      (measurable_measure_prodMk_left (measurable_cons (hm p))).ennreal_toReal
    have := functional_ehrhard (v := fun p x => (γn k).real (Prod.mk (p, x) ⁻¹' C')) hmv
      (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one) h
    convert! this using 4 with q
    exact γn_succ (hm q.1)

/-- The sublevel form: for a jointly convex measurable function `f`, the map
`s ↦ Φ⁻¹(γ_k(f ≤ s))` is concave. -/
theorem ehrhard_sublevel {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : ConvexOn ℝ univ f)
    (hm : Measurable f) {s t u v p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : Φ u ≤ (γn k).real {x | f x ≤ s}) (hv : Φ v ≤ (γn k).real {x | f x ≤ t}) :
    Φ ((1 - p) * u + p * v) ≤ (γn k).real {x | f x ≤ (1 - p) * s + p * t} := by
  have hC : Convex ℝ {q : ℝ × (Fin k → ℝ) | f q.2 ≤ q.1} := by
    intro q₀ h₀ q₁ h₁ a b ha hb hab
    have h₀' : f q₀.2 ≤ q₀.1 := h₀
    have h₁' : f q₁.2 ≤ q₁.1 := h₁
    exact (hf.2 (mem_univ q₀.2) (mem_univ q₁.2) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left h₀' ha) (mul_le_mul_of_nonneg_left h₁' hb))
  have h := ehrhard_family k ℝ _ hC fun s => hm measurableSet_Iic
  exact h (x := (s, u)) hu (y := (t, v)) hv (sub_nonneg.2 hp1) hp0 (by ring)

end Ehrhard
