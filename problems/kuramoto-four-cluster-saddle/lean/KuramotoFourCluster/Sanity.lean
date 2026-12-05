import KuramotoFourCluster.Main

set_option autoImplicit false

/-!
# Checks of the definitions

* `const_isEquilibrium`, `const_isSecondOrder`, `const_rigid`: the synchronized configuration
  (one cluster) satisfies both conditions; there `m = 0` and the energy vanishes on the whole torus
  of rigid rotations (degenerate case).
* `cycle_isEquilibrium`, `cycle_isSecondOrder`, `cycle_pairCount`: the four-cycle with one vertex
  in each cluster satisfies both conditions with `m = 1` (a fixed instance; a regression guard).
* `cycle_escape`: on the four-cycle, the rigid rotation of the source's Lemma 11 has energy
  `4 + 2 sin t (1 - cos t)`.
* `sphere_witness`: the hypotheses of clause 4 are satisfiable.
-/

namespace KuramotoFourCluster

open Real

variable {n : ℕ}

theorem const_isEquilibrium (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsEquilibrium G (quarterTurn fun _ => (0 : ZMod 4)) := by
  intro u; simp [quarterTurn]

theorem const_isSecondOrder (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsSecondOrder G (quarterTurn fun _ => (0 : ZMod 4)) := by
  intro F
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  simp only [quarterTurn, sub_self, Real.cos_zero, mul_one]
  exact mul_nonneg (by rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num) (by positivity)

theorem const_pairCount (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    pairCount G (fun _ => (0 : ZMod 4)) 0 1 = 0 := by
  rw [pairCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  exact absurd h.2.2 (by decide)

theorem const_rigid (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : ZMod 4 → ℝ) :
    energy G (rigid (fun _ => (0 : ZMod 4)) s) = 0 := by
  have := (main.1 n G (fun _ => 0) (const_isEquilibrium G) (const_isSecondOrder G)).2.2 s
  rw [this, const_pairCount]; simp

/-- The four-cycle `0 - 1 - 2 - 3 - 0`. -/
def cycle4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun u v => v = u + 1

instance : DecidableRel cycle4.Adj := fun u v => by
  unfold cycle4; infer_instance

/-- One vertex in each cluster. -/
def cycleB : Fin 4 → ZMod 4 := fun v => (v.val : ZMod 4)

theorem cycle_adj_iff (u v : Fin 4) : cycle4.Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  unfold cycle4
  rw [SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    revert u
    decide

theorem cycle_pairCount : pairCount cycle4 cycleB 0 1 = 1 := by
  decide

theorem cycle_term (u v : Fin 4) (huv : cycle4.Adj u v) :
    cq (cycleB u) * cq (cycleB v) + sq (cycleB u) * sq (cycleB v) = 0 := by
  obtain ⟨c0, c1, c2, c3⟩ := cq_vals
  obtain ⟨s0, s1, s2, s3⟩ := sq_vals
  rw [cycle_adj_iff] at huv
  fin_cases u <;> fin_cases v <;> simp_all [cycleB]

theorem cycle_isSecondOrder : IsSecondOrder cycle4 (quarterTurn cycleB) := by
  intro F
  refine le_of_eq (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_).symm
  rw [quarterTurn_cos]
  by_cases h : cycle4.Adj u v
  · rw [cycle_term u v h]; ring
  · simp [SimpleGraph.adjMatrix_apply, h]

theorem cycle_isEquilibrium : IsEquilibrium cycle4 (quarterTurn cycleB) := by
  obtain ⟨c0, c1, c2, c3⟩ := cq_vals
  obtain ⟨s0, s1, s2, s3⟩ := sq_vals
  intro u
  simp only [quarterTurn_sin, Fin.sum_univ_four, SimpleGraph.adjMatrix_apply, cycle_adj_iff]
  fin_cases u <;> simp_all [cycleB]

/-- The rotation of the source's Lemma 11: `B₀` by `t`, `B₁` by `-t`. -/
def escape (t : ℝ) : ZMod 4 → ℝ := fun j => if j = 0 then t else if j = 1 then -t else 0

/-- The energy along the rotation of the source's Lemma 11 on the four-cycle. -/
theorem cycle_escape (t : ℝ) :
    energy cycle4 (rigid cycleB (escape t)) = 4 + 2 * Real.sin t * (1 - Real.cos t) := by
  rw [(main.1 4 cycle4 cycleB cycle_isEquilibrium cycle_isSecondOrder).2.2, cycle_pairCount,
    formA_apply, formC_apply, formD_apply]
  have v0 : escape t 0 = t := by rw [escape, if_pos rfl]
  have v1 : escape t 1 = -t := by rw [escape, if_neg (by decide), if_pos rfl]
  have v2 : escape t 2 = 0 := by rw [escape, if_neg (by decide), if_neg (by decide)]
  have v3 : escape t 3 = 0 := by rw [escape, if_neg (by decide), if_neg (by decide)]
  have hc : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    rw [this]; linarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [v0, v1, v2, v3, show (0 - t) / 2 = -(t / 2) by ring, show (-t - 0) / 2 = -(t / 2) by ring,
    show (t + 0 - -t - 0) / 2 = t by ring, Real.sin_neg, hc]
  push_cast
  ring

theorem sphere_witness :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      LinearIndependent ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.dualBasis :=
  ⟨finrank_euclideanSpace_fin,
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.dualBasis.linearIndependent⟩

/-- The coordinate forms of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def coordForms : Fin 3 → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  fun i => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.dualBasis i

theorem coordForms_apply (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) : coordForms i v = v i := by
  simp [coordForms]

/-- The first unit vector is a critical point of `p = x₀ x₁ x₂` on the sphere, with `p = 0`. -/
theorem single_mem_sphereCrit :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ sphereCrit coordForms := by
  refine ⟨by simp, fun z _ _ => ?_⟩
  rw [deriv_alongCircle_zero]
  simp [dP, coordForms_apply]

theorem single_cubic : cubic coordForms (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
  simp [cubic, coordForms_apply]

/-- Satisfiability of the hypotheses of `Statement`: the four-cycle for clauses 1 and 2; the
coordinate forms of `ℝ³` and the critical point `(1, 0, 0)` for clause 4. -/
theorem main_witness :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (B : Fin n → ZMod 4)
      (_ : IsEquilibrium G (quarterTurn B)) (_ : IsSecondOrder G (quarterTurn B)),
        (∃ _ : ZMod 4, True) ∧ (∃ _ : ZMod 4, True) ∧ ∃ _ : ZMod 4 → ℝ, True) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (B : Fin n → ZMod 4)
      (_ : IsEquilibrium G (quarterTurn B)) (_ : IsSecondOrder G (quarterTurn B)), True) ∧
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : Module.finrank ℝ E = 3) (l : Fin 3 → E →ₗ[ℝ] ℝ) (_ : LinearIndependent ℝ l),
      (∃ (u : E) (_ : u ∈ sphereCrit l) (_ : 0 ≤ cubic l u), True) ∧
        ∃ (u : E) (_ : u ∈ sphereCrit l), True :=
  ⟨⟨4, cycle4, inferInstance, cycleB, cycle_isEquilibrium, cycle_isSecondOrder,
      ⟨0, trivial⟩, ⟨0, trivial⟩, ⟨0, trivial⟩⟩,
    ⟨4, cycle4, inferInstance, cycleB, cycle_isEquilibrium, cycle_isSecondOrder, trivial⟩,
    EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, finrank_euclideanSpace_fin, coordForms,
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.dualBasis.linearIndependent,
    ⟨_, single_mem_sphereCrit, single_cubic.symm.le, trivial⟩, ⟨_, single_mem_sphereCrit, trivial⟩⟩

end KuramotoFourCluster
