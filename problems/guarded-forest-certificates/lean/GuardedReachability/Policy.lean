import GuardedReachability.RankLimits
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

namespace GuardedReachability

open scoped BigOperators Topology
open Filter

variable {V A : Type*} [Fintype V] [Fintype A]

noncomputable instance Selection.instFintype : Fintype (Selection V A) := by
  classical
  exact Fintype.ofEquiv ((V → V) × (V → Option A))
    { toFun := fun pair => ⟨pair.1, pair.2⟩
      invFun := fun F => (F.next, F.label)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Positive coefficients of the action-labelled forest expansion. -/
noncomputable def Selection.coefficient (C : Context V A) (F : Selection V A) : ℝ :=
  ∏ v, if C.root v = none then
    (F.label v).elim 0 (fun a => C.transition v a (F.next v))
  else 1

omit [Fintype A] in
theorem Selection.coefficient_pos {C : Context V A} {F : Selection V A}
    (hF : F.Valid C) : 0 < F.coefficient C := by
  classical
  apply Finset.prod_pos
  intro v _
  by_cases hv : C.root v = none
  · obtain ⟨a, ha, _, hp⟩ := (if_pos hv) ▸ hF.1 v
    simpa [hv, ha] using hp
  · simp [hv]

/-- Integer rank polynomial exponent. -/
noncomputable def Selection.exponent (C : Context V A) (F : Selection V A)
    (r : A → ℕ) : ℕ := ∑ a, F.count C a * r a

theorem Selection.exponent_cast (C : Context V A) (F : Selection V A) (r : A → ℕ) :
    (F.exponent C r : ℝ) = F.cost C (fun a => r a) := by
  simp [Selection.exponent, Selection.cost, Nat.cast_sum]

noncomputable def forests (C : Context V A) : Finset (Selection V A) := by
  classical
  exact Finset.univ.filter (Selection.Valid C)

noncomputable def badForests (C : Context V A) (s : V) : Finset (Selection V A) := by
  classical
  exact (forests C).filter (fun F => F.Drains C s false)

theorem mem_forests {C : Context V A} {F : Selection V A} :
    F ∈ forests C ↔ F.Valid C := by
  classical
  simp [forests]

theorem mem_badForests {C : Context V A} {s : V} {F : Selection V A} :
    F ∈ badForests C s ↔ F.Valid C ∧ F.Drains C s false := by
  classical
  simp [badForests, mem_forests]

noncomputable def failureRatio (C : Context V A) (s : V) (r : A → ℕ) (x : ℝ) : ℝ :=
  rankSum (badForests C s) (Selection.coefficient C) (fun F => F.exponent C r) x /
    rankSum (forests C) (Selection.coefficient C) (fun F => F.exponent C r) x

/-- A good forest and a certified integer rank gap control failure
at every positive parameter at most one. -/
theorem failureRatio_le_of_gap {C : Context V A} {s : V} {G : Selection V A}
    {r : A → ℕ} (hv : G.Valid C) (gap : ℕ)
    (hgap : ∀ B : Selection V A, B.Valid C → B.Drains C s false →
      G.exponent C r + gap ≤ B.exponent C r)
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    failureRatio C s r x ≤
      ((∑ B ∈ badForests C s, B.coefficient C) / G.coefficient C) * x ^ gap := by
  unfold failureRatio
  apply rankSum_ratio_le (d := G.exponent C r) (gap := gap) (j₀ := G)
  · exact mem_forests.mpr hv
  · rfl
  · intro B hB
    obtain ⟨hvalid, hbad⟩ := mem_badForests.mp hB
    exact hgap B hvalid hbad
  · exact fun B hB => (Selection.coefficient_pos (mem_badForests.mp hB).1).le
  · exact fun F hF => (Selection.coefficient_pos (mem_forests.mp hF)).le
  · exact Selection.coefficient_pos hv
  · exact hx
  · exact hx₁

/-- A solver can return independent bounds on the numerator coefficient
mass and the chosen denominator coefficient. -/
theorem failureRatio_le_of_certificate {C : Context V A} {s : V} {G : Selection V A}
    {r : A → ℕ} (hv : G.Valid C) (gap : ℕ)
    (hgap : ∀ B : Selection V A, B.Valid C → B.Drains C s false →
      G.exponent C r + gap ≤ B.exponent C r)
    (upper lower : ℝ) (hu : (∑ B ∈ badForests C s, B.coefficient C) ≤ upper)
    (hl : lower ≤ G.coefficient C) (hlpos : 0 < lower)
    {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    failureRatio C s r x ≤ (upper / lower) * x ^ gap := by
  have hnonneg : 0 ≤ upper :=
    (Finset.sum_nonneg fun F hF =>
      (Selection.coefficient_pos (mem_badForests.mp hF).1).le).trans hu
  exact (failureRatio_le_of_gap hv gap hgap hx hx₁).trans
    (mul_le_mul_of_nonneg_right (div_le_div₀ hnonneg hu hlpos hl) (pow_nonneg hx.le _))

/-- A feasible integer branch provides the unit-gap bound. -/
theorem failureRatio_le_of_branch {C : Context V A} {s : V} {G : Selection V A}
    {r : A → ℕ} (hr : Feasible C s G (fun a => r a)) {x : ℝ}
    (hx : 0 < x) (hx₁ : x ≤ 1) :
    failureRatio C s r x ≤
      ((∑ B ∈ badForests C s, B.coefficient C) / G.coefficient C) * x := by
  have hgap (B : Selection V A) (hvalid : B.Valid C) (hbad : B.Drains C s false) :
      G.exponent C r + 1 ≤ B.exponent C r := by
    have hg := hr.2.2.2 B hvalid hbad
    rw [← Selection.exponent_cast, ← Selection.exponent_cast] at hg
    rw [add_comm]
    exact_mod_cast le_sub_iff_add_le.mp hg
  simpa only [pow_one] using failureRatio_le_of_gap hr.1 1 hgap hx hx₁

theorem leadingWeight_pos_of_min {S : Finset (Selection V A)} {C : Context V A}
    {r : A → ℕ} {F : Selection V A} (hF : F ∈ S)
    (hS : ∀ D ∈ S, D.Valid C) :
    0 < leadingWeight S (Selection.coefficient C) (fun D => D.exponent C r)
      (F.exponent C r) := by
  apply Finset.sum_pos
  · intro D hD
    exact Selection.coefficient_pos (hS D (Finset.mem_filter.mp hD).1)
  · exact ⟨F, Finset.mem_filter.mpr ⟨hF, rfl⟩⟩

theorem failureRatio_nonneg (C : Context V A) (s : V) (r : A → ℕ) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ failureRatio C s r x := by
  apply div_nonneg
  · exact rankSum_nonneg _ _ _
      (fun _ h => (Selection.coefficient_pos (mem_badForests.mp h).1).le) hx
  · exact rankSum_nonneg _ _ _ (fun _ h => (Selection.coefficient_pos (mem_forests.mp h)).le) hx

/-- For a fixed support with at least one forest, the branch rows are
equivalent to vanishing failure of the labelled forest quotient. -/
theorem tendsto_failureRatio_iff (C : Context V A) (s : V) (r : A → ℕ)
    (hD : (forests C).Nonempty) :
    Tendsto (failureRatio C s r) (𝓝[>] 0) (𝓝 0) ↔
      ∃ G, Feasible C s G (fun a => r a) := by
  constructor
  · intro hlim
    obtain ⟨G, hG, hleast⟩ :=
      Finset.exists_min_image (forests C) (fun F => F.exponent C r) hD
    have hv := mem_forests.mp hG
    have hn : ∀ B : Selection V A, B.Valid C → B.Drains C s false →
        G.exponent C r < B.exponent C r := by
      intro B hB hbad
      have hb : B ∈ badForests C s := mem_badForests.mpr ⟨hB, hbad⟩
      have he := hleast B (mem_forests.mpr hB)
      by_contra! hle
      have heq := le_antisymm hle he
      have hbpos := leadingWeight_pos_of_min (r := r) hb
        (fun _ h => (mem_badForests.mp h).1)
      have hdpos := leadingWeight_pos_of_min (r := r) hG (fun _ h => mem_forests.mp h)
      have h := scaled_rankSum_ratio_limit (badForests C s) (forests C)
        (Selection.coefficient C) (Selection.coefficient C)
        (fun F => F.exponent C r) (fun F => F.exponent C r)
        (G.exponent C r) (G.exponent C r) le_rfl
        (fun F hF => hleast F (mem_forests.mpr (mem_badForests.mp hF).1)) hleast hdpos.ne'
      rw [heq] at hbpos
      simp only [Nat.sub_self, pow_zero, div_one] at h
      have hEq := tendsto_nhds_unique hlim h
      exact (ne_of_gt (div_pos hbpos hdpos)) hEq.symm
    have hgood : G.Drains C s true := by
      rcases Selection.drains_one hv s with hgood | hbad
      · exact hgood
      · exact (lt_irrefl _ (hn G hv hbad)).elim
    refine ⟨G, hv, hgood, fun a => Nat.cast_nonneg (r a), ?_⟩
    intro B hB hbad
    have hh : G.exponent C r + 1 ≤ B.exponent C r := hn B hB hbad
    rw [← Selection.exponent_cast, ← Selection.exponent_cast, le_sub_iff_add_le, add_comm]
    exact_mod_cast hh
  · rintro ⟨G, hG⟩
    have upper : Tendsto
        (fun x : ℝ => ((∑ B ∈ badForests C s, B.coefficient C) / G.coefficient C) * x)
        (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hid.const_mul ((∑ B ∈ badForests C s, B.coefficient C) / G.coefficient C)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact failureRatio_nonneg C s r (Set.mem_Ioi.mp hx).le
    · have hl : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, hl] with x hx hx₁
      exact failureRatio_le_of_branch hG (Set.mem_Ioi.mp hx) hx₁.le

end GuardedReachability
