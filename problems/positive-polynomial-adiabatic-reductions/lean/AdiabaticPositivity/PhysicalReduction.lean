import AdiabaticPositivity.ChannelJets
import AdiabaticPositivity.GeneratorJets
import AdiabaticPositivity.JetInjectivity

/-! # Positive polynomial representatives with the original physical conditions -/

namespace AdiabaticPositivity

open Filter
open scoped Matrix.Norms.L2Operator Topology

/-- A prescribed finite jet with a specified physical constraint on its analytic germ. -/
def AnalyticRepresentative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (c : ℕ → E) (Physical : E → Prop) : Prop :=
  ∃ F : ℝ → E, ∃ P : FormalMultilinearSeries ℝ ℝ E,
    HasFPowerSeriesAt F P 0 ∧ SameJet p P.coeff c ∧
      ∀ᶠ t in 𝓝[Set.Ici 0] 0, Physical (F t)

theorem polynomial_analyticRepresentative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {c x : ℕ → E} {Physical : E → Prop} (hJet : SameJet p x c)
    (hDegree : ∀ k, p + 1 < k → x k = 0)
    (hPhysical : ∀ᶠ t in 𝓝[Set.Ici 0] 0, Physical (jet x (p + 1) t)) :
    AnalyticRepresentative p c Physical := by
  refine ⟨_, _, (jet_hasFiniteSeries x (p + 1) hDegree).hasFPowerSeriesAt, ?_, hPhysical⟩
  intro k hk
  simpa [FormalMultilinearSeries.coeff] using hJet k hk

/-- The physical factorization equations, with an optional prescribed projection. -/
def ReducesWithProjection {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module ℂ A] [Module ℂ B] (p : ℕ)
    (L : ℕ → (B →ₗ[ℂ] B)) (J : ℕ → (A →ₗ[ℂ] B)) (G : ℕ → (A →ₗ[ℂ] A))
    (R : ℕ → (B →ₗ[ℂ] A)) (P : Option (ℕ → B →ₗ[ℂ] B)) : Prop :=
  ∃ pJet, (∀ v, P = some v → pJet = v) ∧ ReducesToOrder p L J G R pJet

theorem ReducesWithProjection.congr {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module ℂ A] [Module ℂ B] {p : ℕ}
    {L : ℕ → (B →ₗ[ℂ] B)} {J J' : ℕ → (A →ₗ[ℂ] B)} {G G' : ℕ → (A →ₗ[ℂ] A)}
    {R R' : ℕ → (B →ₗ[ℂ] A)} {P : Option (ℕ → B →ₗ[ℂ] B)}
    (h : ReducesWithProjection p L J G R P)
    (hJ : SameJet p J' J) (hG : SameJet p G' G) (hR : SameJet p R' R) :
    ReducesWithProjection p L J' G' R' P := by
  obtain ⟨P', hP', h⟩ := h
  exact ⟨P', hP', h.congr hJ hG hR⟩

private theorem zero_tail {E : Type*} [Zero E] (p : ℕ) (c : ℕ → E) (k : ℕ)
    (hk : p < k) : complete p c (0 : E) k = 0 := by
  simp [complete, not_le.mpr hk]

variable {I O : Type*} {d : I → Type*} {e : O → Type*}
variable [Fintype I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
variable [Fintype O] [∀ i, Fintype (e i)] [∀ i, DecidableEq (e i)]

set_option maxHeartbeats 1200000 in
-- The theorem transports heterogeneous continuous linear maps and three formal series.
/-- The fixed adiabatic jets with actual CPTP injection and actual CPTP reduced semigroup
have degree-p+1 representatives. A CPTP reduction has the same bound, and a free reduction
has degree at most p. All required factorization coefficients are preserved. -/
theorem positive_polynomial_adiabatic_jets (p : ℕ) (protectR : Bool)
    (L : ℕ → BlockEnd e) (J : ℕ → BlockMap d e) (G : ℕ → BlockEnd d) (R : ℕ → BlockMap e d)
    (P : Option (ℕ → BlockEnd e))
    (h : ReducesWithProjection p (fun k => (L k).toLinearMap) (fun k => (J k).toLinearMap)
      (fun k => (G k).toLinearMap) (fun k => (R k).toLinearMap)
      (P.map fun pJet k => (pJet k).toLinearMap)) :
    (AnalyticRepresentative p J IsCPTP ∧
      AnalyticRepresentative p G IsCPTPSemigroupGenerator ∧
      AnalyticRepresentative p R (fun x => protectR = true → IsCPTP x)) ↔
    (∃ j : ℕ → BlockMap d e, ∃ g : ℕ → BlockEnd d, ∃ r : ℕ → BlockMap e d,
      SameJet p j J ∧ SameJet p g G ∧ SameJet p r R ∧
      (∀ k, p + 1 < k → j k = 0) ∧ (∀ k, p + 1 < k → g k = 0) ∧
      (∀ k, (if protectR then p + 1 else p) < k → r k = 0) ∧
      ReducesWithProjection p (fun k => (L k).toLinearMap) (fun k => (j k).toLinearMap)
        (fun k => (g k).toLinearMap) (fun k => (r k).toLinearMap)
        (P.map fun pJet k => (pJet k).toLinearMap) ∧
      ∀ᶠ t in 𝓝[Set.Ici 0] 0, IsCPTP (jet j (p + 1) t) ∧
        IsCPTPSemigroupGenerator (jet g (p + 1) t) ∧
          (protectR = true → IsCPTP (jet r (p + 1) t)) ∧
            Function.Injective (fun x : BlockAlg d => jet j (p + 1) t x)) := by
  constructor
  · rintro ⟨hJ, hG, hR⟩
    obtain ⟨j, hj, hjdeg, hjpos⟩ := cptp_analytic_imp_polynomial hJ
    obtain ⟨g, hg, hgdeg, hgpos⟩ := cptp_generator_analytic_imp_polynomial hG
    have hrps : ∃ r : ℕ → BlockMap e d, SameJet p r R ∧
        (∀ k, (if protectR then p + 1 else p) < k → r k = 0) ∧
        ∀ᶠ t in 𝓝[Set.Ici 0] 0, protectR = true → IsCPTP (jet r (p + 1) t) := by
      cases protectR
      · exact ⟨complete p R 0, complete_sameJet p R 0, zero_tail p R, by simp⟩
      · obtain ⟨F, S, hFS, hjS, hF⟩ := hR
        obtain ⟨r, hr, hrdeg, hrpos⟩ := cptp_analytic_imp_polynomial
          ⟨F, S, hFS, hjS, hF.mono fun _ ht => ht rfl⟩
        exact ⟨r, hr, hrdeg, hrpos.mono (fun _ ht _ => ht)⟩
    obtain ⟨r, hr, hrdeg, hrpos⟩ := hrps
    have hnew := h.congr (fun k hk => congrArg ContinuousLinearMap.toLinearMap (hj k hk))
      (fun k hk => congrArg ContinuousLinearMap.toLinearMap (hg k hk))
      (fun k hk => congrArg ContinuousLinearMap.toLinearMap (hr k hk))
    have hjr : (r 0).toLinearMap.comp (j 0).toLinearMap = LinearMap.id := by
      obtain ⟨_, _, hR'⟩ := hnew
      simpa [convolution] using hR'.2.1 0 (Nat.zero_le p)
    have hjin := eventually_injective_of_leftInverse (jet j (p + 1))
      (jet_analyticAt j (p + 1) 0).continuousAt (r 0) (fun x => by
        rw [jet_zero]
        exact congrArg (fun f : BlockAlg d →ₗ[ℂ] BlockAlg d => f x) hjr)
    refine ⟨j, g, r, hj, hg, hr, hjdeg, hgdeg, hrdeg, hnew, ?_⟩
    exact hjpos.and (hgpos.and (hrpos.and (hjin.filter_mono nhdsWithin_le_nhds)))
  · rintro ⟨j, g, r, hj, hg, hr, hjdeg, hgdeg, hrdeg, _, hpos⟩
    refine ⟨polynomial_analyticRepresentative hj hjdeg (hpos.mono (fun _ ht => ht.1)),
      polynomial_analyticRepresentative hg hgdeg (hpos.mono (fun _ ht => ht.2.1)),
      polynomial_analyticRepresentative hr ?_ (hpos.mono (fun _ ht => ht.2.2.1))⟩
    intro k hk
    apply hrdeg
    cases protectR <;> simp <;> omega

end AdiabaticPositivity
