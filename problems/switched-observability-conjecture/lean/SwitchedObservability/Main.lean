import SwitchedObservability.Basic

set_option autoImplicit false

/-!
# The two counterexamples
-/

namespace SwitchedObservability

open Filter Topology MeasureTheory

/-- The switching times `t k = k - 1`: the modes are active on `(-∞, 0)`, `[0, 1)` and `[1, ∞)`. -/
def times (k : ℕ) : ℝ := (k : ℝ) - 1

theorem times_strictMono : StrictMono times := fun a b h => by
  have : (a : ℝ) < b := Nat.cast_lt.2 h
  unfold times
  linarith

theorem times_one : times 1 = 0 := by simp [times]

theorem times_two : times 2 = 1 := by norm_num [times]

/-! ### A minimal realization with an unobservable tail -/

/-- The dimensions `0, 2, 1`. -/
def dimA : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | _ + 2 => 1

/-- The nilpotent map `(x₀, x₁) ↦ (x₁, 0)`. -/
noncomputable def nil : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![0, 1; 0, 0])

theorem nil_apply (x : Fin 2 → ℝ) : nil x = ![x 1, 0] := by
  funext i
  fin_cases i <;> simp [nil, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem nil_mul_nil : nil * nil = 0 := by
  ext x i
  change nil (nil x) i = 0
  rw [nil_apply, nil_apply]
  fin_cases i <;> simp

theorem exp_nil (s : ℝ) (x : Fin 2 → ℝ) : NormedSpace.exp (s • nil) x = ![x 0 + s * x 1, x 1] := by
  have h : (s • nil) * (s • nil) = 0 := by rw [smul_mul_smul_comm, nil_mul_nil, smul_zero]
  rw [exp_of_sq_eq_zero h]
  funext i
  change x i + s * nil x i = _
  rw [nil_apply]
  fin_cases i <;> simp

/-- The input map `v ↦ (0, v)`. -/
noncomputable def inMap : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![0; 1])

theorem inMap_apply (v : Fin 1 → ℝ) : inMap v = ![0, v 0] := by
  funext i
  fin_cases i <;> simp [inMap, Matrix.mulVec, dotProduct]

/-- The jump map `x ↦ x₀`. -/
noncomputable def outMap : (Fin 2 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![1, 0])

theorem outMap_apply (x : Fin 2 → ℝ) : outMap x = fun _ => x 0 := by
  funext i
  simp [outMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Mode `0` has dimension zero, mode `1` is `x₀' = x₁, x₁' = u, y = 0`, mode `2` is `x' = 0`,
`y = x`, and the jump into mode `2` is `x ↦ x₀`. -/
noncomputable def sysA : System 1 1 where
  n := dimA
  A | 0 => 0
    | 1 => nil
    | _ + 2 => 0
  B | 0 => 0
    | 1 => inMap
    | _ + 2 => 0
  C | 0 => 0
    | 1 => 0
    | _ + 2 => ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
  D _ := 0
  J | 0 => 0
    | 1 => outMap
    | _ + 2 => ContinuousLinearMap.id ℝ (Fin 1 → ℝ)

/-- The free response of a system with two switches, from the state `ξ` at time `-1`. -/
noncomputable def freeState (S : System 1 1) (ξ : Fin (S.n 0) → ℝ) : ∀ k, ℝ → Fin (S.n k) → ℝ
  | 0, r => NormedSpace.exp ((r + 1) • S.A 0) ξ
  | 1, r => NormedSpace.exp (r • S.A 1) (S.J 0 (NormedSpace.exp ((1 : ℝ) • S.A 0) ξ))
  | 2, r => NormedSpace.exp ((r - 1) • S.A 2) (S.J 1 (NormedSpace.exp ((1 : ℝ) • S.A 1)
      (S.J 0 (NormedSpace.exp ((1 : ℝ) • S.A 0) ξ))))
  | _ + 3, _ => 0

/-- The output of the free response. -/
noncomputable def freeOutput (S : System 1 1) (ξ : Fin (S.n 0) → ℝ) (r : ℝ) : Fin 1 → ℝ :=
  if r < 0 then S.C 0 (freeState S ξ 0 r) else
    if r < 1 then S.C 1 (freeState S ξ 1 r) else S.C 2 (freeState S ξ 2 r)

theorem mem_active_zero {r : ℝ} : r ∈ active 2 times 0 ↔ r < 0 := by
  simp [active, times_one]

theorem mem_active_one {r : ℝ} : r ∈ active 2 times 1 ↔ 0 ≤ r ∧ r < 1 := by
  simp [active, times_one, times_two]

theorem mem_active_two {r : ℝ} : r ∈ active 2 times 2 ↔ 1 ≤ r := by
  simp [active, times_two]

theorem free_isSolution (S : System 1 1) (ξ : Fin (S.n 0) → ℝ) :
    S.IsSolution 2 times 0 (freeState S ξ) (freeOutput S ξ) := by
  refine ⟨piecewiseContinuous_zero, ?_, ?_, ?_⟩
  · intro k hk a _ b _ _
    rw [S.flow_zero]
    interval_cases k
    · change NormedSpace.exp ((b + 1) • S.A 0) ξ =
        NormedSpace.exp ((b - a) • S.A 0) (NormedSpace.exp ((a + 1) • S.A 0) ξ)
      rw [exp_smul_add]; congr 2; ring_nf
    · change NormedSpace.exp (b • S.A 1) _ =
        NormedSpace.exp ((b - a) • S.A 1) (NormedSpace.exp (a • S.A 1) _)
      rw [exp_smul_add]; congr 2; ring_nf
    · change NormedSpace.exp ((b - 1) • S.A 2) _ =
        NormedSpace.exp ((b - a) • S.A 2) (NormedSpace.exp ((a - 1) • S.A 2) _)
      rw [exp_smul_add]; congr 2; ring_nf
  · intro k hk a _
    rw [S.flow_zero]
    interval_cases k
    · rw [times_one]
      change NormedSpace.exp ((0 : ℝ) • S.A 1) _ =
        S.J 0 (NormedSpace.exp ((0 - a) • S.A 0) (NormedSpace.exp ((a + 1) • S.A 0) ξ))
      rw [exp_smul_add, zero_smul, NormedSpace.exp_zero]
      have : 0 - a + (a + 1) = 1 := by ring
      rw [this]
      rfl
    · rw [times_two]
      change NormedSpace.exp (((1 : ℝ) - 1) • S.A 2) _ =
        S.J 1 (NormedSpace.exp ((1 - a) • S.A 1) (NormedSpace.exp (a • S.A 1) _))
      rw [exp_smul_add, sub_self, zero_smul, NormedSpace.exp_zero]
      have : 1 - a + a = 1 := by ring
      rw [this]
      rfl
  · intro k hk r hr
    have h0 : S.D k ((0 : ℝ → Fin 1 → ℝ) r) = 0 := by simp
    rw [h0, add_zero]
    interval_cases k
    · rw [mem_active_zero] at hr
      rw [freeOutput, if_pos hr]
    · rw [mem_active_one] at hr
      rw [freeOutput, if_neg (not_lt.2 hr.1), if_pos hr.2]
    · rw [mem_active_two] at hr
      rw [freeOutput, if_neg (by linarith), if_neg (not_lt.2 hr)]

/-- In every solution of `sysA` the output at time `1` is the second integral of the input. -/
theorem sysA_output {u : ℝ → Fin 1 → ℝ} {x : ∀ k, ℝ → Fin (sysA.n k) → ℝ} {y : ℝ → Fin 1 → ℝ}
    (h : sysA.IsSolution 2 times u x y) :
    y 1 = outMap (∫ r in (0 : ℝ)..1, NormedSpace.exp ((1 - r) • nil) (inMap (u r))) := by
  obtain ⟨-, -, hjump, hout⟩ := h
  have h0 : (0 : ℝ) ∈ active 2 times 1 := mem_active_one.2 ⟨le_rfl, one_pos⟩
  have hm : (-1 : ℝ) ∈ active 2 times 0 := mem_active_zero.2 (by norm_num)
  have e1 : x 1 0 = 0 := by
    have := hjump 0 (by norm_num) (-1) hm
    rw [times_one] at this
    rw [this]
    rfl
  have e2 := hjump 1 (by norm_num) 0 h0
  rw [times_two, e1] at e2
  have e3 := hout 2 le_rfl 1 (mem_active_two.2 le_rfl)
  have e4 : y 1 = x 2 1 := e3.trans (add_zero (M := Fin 1 → ℝ) (x 2 1))
  rw [e4]
  change x 2 1 = _
  rw [e2]
  change outMap (NormedSpace.exp ((1 - 0 : ℝ) • nil) 0 +
    ∫ r in (0 : ℝ)..1, NormedSpace.exp ((1 - r) • nil) (inMap (u r))) = _
  rw [map_zero, zero_add]

section Step

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem apply_step (f : ℝ → (Fin 1 → ℝ) →L[ℝ] E) (a b s : ℝ) :
    f s (step a b s) = Set.indicator (Set.Ico a b) (fun s => f s fun _ => 1) s := by
  by_cases hs : s ∈ Set.Ico a b
  · rw [step_of_mem hs, Set.indicator_of_mem hs]
  · rw [step_of_notMem hs, Set.indicator_of_notMem hs, map_zero]

omit [NormedSpace ℝ E] in
theorem intervalIntegrable_indicator {g : ℝ → E} (hg : Continuous g) (a b c d : ℝ) :
    IntervalIntegrable (Set.indicator (Set.Ico a b) g) volume c d := by
  rw [intervalIntegrable_iff]
  exact (hg.integrableOn_uIoc).indicator measurableSet_Ico

theorem integral_indicator_step (g : ℝ → E) {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b) :
    ∫ s in (0 : ℝ)..1, Set.indicator (Set.Ico a b) g s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab,
    setIntegral_indicator measurableSet_Ico, ← integral_Ico_eq_integral_Ioc]
  congr 2
  ext s
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨ha.trans_le h.1, h.2.le.trans hb⟩, h⟩

end Step

/-- The forced state of mode `1` of `sysA`. -/
noncomputable def forced (u : ℝ → Fin 1 → ℝ) (r : ℝ) : Fin 2 → ℝ :=
  ∫ s in (0 : ℝ)..r, NormedSpace.exp ((r - s) • nil) (inMap (u s))

/-- The solution of `sysA` for a step input. -/
noncomputable def stepState (u : ℝ → Fin 1 → ℝ) : ∀ k, ℝ → Fin (sysA.n k) → ℝ
  | 0, _ => 0
  | 1, r => forced u r
  | 2, _ => outMap (forced u 1)
  | _ + 3, _ => 0

theorem continuous_kernel (r : ℝ) (w : Fin 2 → ℝ) :
    Continuous fun s : ℝ => NormedSpace.exp ((r - s) • nil) w :=
  (continuous_exp_smul nil w).comp (continuous_const.sub continuous_id)

theorem integrable_step (a b r c d : ℝ) :
    IntervalIntegrable (fun s => NormedSpace.exp ((r - s) • nil) (inMap (step a b s)))
      volume c d := by
  have e : (fun s => NormedSpace.exp ((r - s) • nil) (inMap (step a b s))) =
      Set.indicator (Set.Ico a b)
        (fun s => NormedSpace.exp ((r - s) • nil) (inMap fun _ => 1)) := by
    funext s
    exact apply_step (fun s => (NormedSpace.exp ((r - s) • nil)).comp inMap) a b s
  rw [e]
  exact intervalIntegrable_indicator (continuous_kernel r _) a b c d

theorem step_isSolution {a b : ℝ} (hab : a < b) :
    sysA.IsSolution 2 times (step a b) (stepState (step a b))
      (fun r => if r < 1 then 0 else outMap (forced (step a b) 1)) := by
  refine ⟨piecewiseContinuous_step hab, ?_, ?_, ?_⟩
  · intro k hk c hc d hd hcd
    interval_cases k
    · exact Subsingleton.elim (α := Fin 0 → ℝ) _ _
    · change forced (step a b) d = NormedSpace.exp ((d - c) • nil) (forced (step a b) c) +
        ∫ r in c..d, NormedSpace.exp ((d - r) • nil) (inMap (step a b r))
      unfold forced
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (integrable_step a b c 0 c)]
      have e : ∀ s, NormedSpace.exp ((d - c) • nil) (NormedSpace.exp ((c - s) • nil)
          (inMap (step a b s))) = NormedSpace.exp ((d - s) • nil) (inMap (step a b s)) := by
        intro s
        rw [exp_smul_add]
        congr 2
        ring_nf
      simp only [e]
      exact (intervalIntegral.integral_add_adjacent_intervals (integrable_step a b d 0 c)
        (integrable_step a b d c d)).symm
    · change outMap (forced (step a b) 1) =
        NormedSpace.exp ((d - c) • (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))) (outMap _) +
          ∫ r in c..d, NormedSpace.exp ((d - r) • (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))) 0
      simp [NormedSpace.exp_zero]
  · intro k hk c hc
    interval_cases k
    · rw [times_one]
      change forced (step a b) 0 = 0
      simp [forced]
    · rw [times_two]
      change outMap (forced (step a b) 1) = outMap (NormedSpace.exp ((1 - c) • nil)
        (forced (step a b) c) + ∫ r in c..1, NormedSpace.exp ((1 - r) • nil) (inMap (step a b r)))
      congr 1
      unfold forced
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (integrable_step a b c 0 c)]
      have e : ∀ s, NormedSpace.exp ((1 - c) • nil) (NormedSpace.exp ((c - s) • nil)
          (inMap (step a b s))) = NormedSpace.exp ((1 - s) • nil) (inMap (step a b s)) := by
        intro s
        rw [exp_smul_add]
        congr 2
        ring_nf
      simp only [e]
      exact (intervalIntegral.integral_add_adjacent_intervals (integrable_step a b 1 0 c)
        (integrable_step a b 1 c 1)).symm
  · intro k hk r hr
    interval_cases k
    · rw [mem_active_zero] at hr
      change (if r < 1 then (0 : Fin 1 → ℝ) else outMap (forced (step a b) 1)) = _
      rw [if_pos (show r < 1 by linarith)]
      change (0 : Fin 1 → ℝ) = 0 + 0
      rw [add_zero]
    · rw [mem_active_one] at hr
      change (if r < 1 then (0 : Fin 1 → ℝ) else outMap (forced (step a b) 1)) = _
      rw [if_pos hr.2]
      change (0 : Fin 1 → ℝ) = 0 + 0
      rw [add_zero]
    · rw [mem_active_two] at hr
      change (if r < 1 then (0 : Fin 1 → ℝ) else outMap (forced (step a b) 1)) = _
      rw [if_neg (not_lt.2 hr)]
      change outMap (forced (step a b) 1) = outMap (forced (step a b) 1) + 0
      rw [add_zero]

/-- The kernel of a realization of `sysA` from the input in mode `1` to the output at time `1`. -/
noncomputable def kernel (S : System 1 1) (s : ℝ) : ℝ :=
  S.C 2 (S.J 1 (NormedSpace.exp ((1 - s) • S.A 1) (S.B 1 fun _ => 1))) 0

theorem continuous_kernel' (S : System 1 1) : Continuous (kernel S) := by
  have h := (continuous_exp_smul (S.A 1) (S.B 1 fun _ => 1)).comp
    ((continuous_const (y := (1 : ℝ))).sub continuous_id)
  exact (continuous_apply (0 : Fin 1)).comp ((S.C 2).continuous.comp ((S.J 1).continuous.comp h))

theorem free_zero {S : System 1 1} (hS : sysA.IsRealization 2 times S) (ξ : Fin (S.n 0) → ℝ) :
    S.C 2 (S.J 1 (NormedSpace.exp ((1 : ℝ) • S.A 1) (S.J 0 (NormedSpace.exp
      ((1 : ℝ) • S.A 0) ξ)))) = 0 := by
  have h1 : ((0 : ℝ → Fin 1 → ℝ), freeOutput S ξ) ∈ S.behaviour 2 times :=
    ⟨freeState S ξ, free_isSolution S ξ⟩
  rw [hS] at h1
  obtain ⟨x, hx⟩ := h1
  have h2 : freeOutput S ξ 1 = _ := sysA_output hx
  have h3 : freeOutput S ξ 1 = S.C 2 (S.J 1 (NormedSpace.exp ((1 : ℝ) • S.A 1) (S.J 0
      (NormedSpace.exp ((1 : ℝ) • S.A 0) ξ)))) := by
    rw [freeOutput, if_neg (by norm_num), if_neg (lt_irrefl _)]
    change S.C 2 (NormedSpace.exp (((1 : ℝ) - 1) • S.A 2) _) = _
    rw [sub_self, zero_smul, NormedSpace.exp_zero]
    rfl
  rw [← h3]
  change freeOutput S ξ 1 = 0
  rw [h2]
  simp

theorem kernel_eq {S : System 1 1} (hS : sysA.IsRealization 2 times S) {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) : kernel S s = 1 - s := by
  have key : ∀ a b, 0 < a → a < b → b < 1 → ∫ r in a..b, (kernel S r - (1 - r)) = 0 := by
    intro a b ha hab hb
    have hmem : (step a b, fun r => if r < 1 then (0 : Fin 1 → ℝ) else
        outMap (forced (step a b) 1)) ∈ S.behaviour 2 times := by
      rw [hS]
      exact ⟨_, step_isSolution hab⟩
    obtain ⟨x, -, -, hjump, hout⟩ := hmem
    have hm : (-1 : ℝ) ∈ active 2 times 0 := mem_active_zero.2 (by norm_num)
    have hz : (0 : ℝ) ∈ active 2 times 1 := mem_active_one.2 ⟨le_rfl, one_pos⟩
    have e1 := hjump 0 (by norm_num) (-1) hm
    have e2 := hjump 1 (by norm_num) 0 hz
    have e3 := hout 2 le_rfl 1 (mem_active_two.2 le_rfl)
    rw [times_one] at e1
    rw [times_two] at e2
    have hu1 : step a b 1 = 0 := step_of_notMem fun h => absurd h.2 (not_lt.2 hb.le)
    have e4 : S.flow 0 (-1) 0 (x 0 (-1)) (step a b) =
        NormedSpace.exp ((1 : ℝ) • S.A 0) (x 0 (-1)) := by
      rw [S.flow_congr 0 (x 0 (-1)) (v := 0), S.flow_zero]
      · norm_num
      · intro r hr
        rw [Set.uIcc_of_le (by norm_num)] at hr
        exact step_of_notMem fun h => absurd h.1 (not_le.2 (hr.2.trans_lt ha))
    rw [e4] at e1
    have e5 : outMap (forced (step a b) 1) = S.C 2 (x 2 1) := by
      have : (if (1 : ℝ) < 1 then (0 : Fin 1 → ℝ) else outMap (forced (step a b) 1)) =
        S.C 2 (x 2 1) + S.D 2 (step a b 1) := e3
      rw [if_neg (lt_irrefl _), hu1, map_zero, add_zero] at this
      exact this
    have e6 : x 2 1 = S.J 1 (NormedSpace.exp ((1 - 0 : ℝ) • S.A 1) (x 1 0)) +
        S.J 1 (∫ r in (0 : ℝ)..1, NormedSpace.exp ((1 - r) • S.A 1) (S.B 1 (step a b r))) := by
      rw [e2, System.flow, map_add]
    have e7 : outMap (forced (step a b) 1) = S.C 2 (S.J 1 (∫ r in (0 : ℝ)..1,
        NormedSpace.exp ((1 - r) • S.A 1) (S.B 1 (step a b r)))) := by
      rw [e5, e6, map_add, sub_zero, e1, free_zero hS, zero_add]
    -- both sides as integrals over `[a, b]`
    have f1 : (outMap (forced (step a b) 1)) 0 = ∫ r in a..b, (1 - r) := by
      rw [forced]
      have g1 : ∀ r, NormedSpace.exp ((1 - r) • nil) (inMap (step a b r)) =
          Set.indicator (Set.Ico a b)
            (fun r => NormedSpace.exp ((1 - r) • nil) (inMap fun _ => 1)) r := fun r =>
        apply_step (fun s => (NormedSpace.exp ((1 - s) • nil)).comp inMap) a b r
      simp only [g1]
      rw [integral_indicator_step _ ha hb.le hab.le, outMap_apply]
      have g2 := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
        ((continuous_kernel 1 (inMap fun _ => 1)).intervalIntegrable (μ := volume) a b)
      change (∫ r in a..b, NormedSpace.exp ((1 - r) • nil) (inMap fun _ => 1)) 0 = _
      refine g2.symm.trans ?_
      refine intervalIntegral.integral_congr fun r _ => ?_
      change (NormedSpace.exp ((1 - r) • nil) (inMap fun _ => 1)) 0 = 1 - r
      rw [exp_nil, inMap_apply]
      simp
    have f2 : (S.C 2 (S.J 1 (∫ r in (0 : ℝ)..1,
        NormedSpace.exp ((1 - r) • S.A 1) (S.B 1 (step a b r))))) 0 = ∫ r in a..b, kernel S r := by
      have g1 : ∀ r, NormedSpace.exp ((1 - r) • S.A 1) (S.B 1 (step a b r)) =
          Set.indicator (Set.Ico a b)
            (fun r => NormedSpace.exp ((1 - r) • S.A 1) (S.B 1 fun _ => 1)) r := fun r =>
        apply_step (fun s => (NormedSpace.exp ((1 - s) • S.A 1)).comp (S.B 1)) a b r
      simp only [g1]
      rw [integral_indicator_step _ ha hb.le hab.le]
      have hc : Continuous fun r : ℝ => NormedSpace.exp ((1 - r) • S.A 1) (S.B 1 fun _ => 1) :=
        (continuous_exp_smul (S.A 1) _).comp (continuous_const.sub continuous_id)
      exact (ContinuousLinearMap.intervalIntegral_comp_comm
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
          ((S.C 2).comp (S.J 1))) (hc.intervalIntegrable (μ := volume) a b)).symm
    have f3 : ∫ r in a..b, kernel S r = ∫ r in a..b, (1 - r) := by rw [← f2, ← e7, f1]
    have hc1 : Continuous fun r : ℝ => (1 : ℝ) - r := continuous_const.sub continuous_id
    have f4 := intervalIntegral.integral_sub
      ((continuous_kernel' S).intervalIntegrable (μ := volume) a b)
      (hc1.intervalIntegrable (μ := volume) a b)
    exact f4.trans (by rw [f3, sub_self])
  have h : kernel S s - (1 - s) = 0 :=
    eq_zero_of_integrals (g := fun r => kernel S r - (1 - r))
      ((continuous_kernel' S).sub (continuous_const.sub continuous_id)) key h0 h1
  linarith

/-- Mode `1` of every realization of `sysA` has dimension at least two. -/
theorem two_le {S : System 1 1} (hS : sysA.IsRealization 2 times S) : 2 ≤ S.n 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc⟩ := scalar_of_lt_two hcon (S.A 1)
  set κ : ℝ := S.C 2 (S.J 1 (S.B 1 fun _ => 1)) 0 with hκ
  have hk : ∀ s, kernel S s = Real.exp ((1 - s) * c) * κ := by
    intro s
    rw [kernel, hc, smul_smul, exp_smul_one, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  have k1 := kernel_eq hS (s := 1 / 4) (by norm_num) (by norm_num)
  have k2 := kernel_eq hS (s := 1 / 2) (by norm_num) (by norm_num)
  have k3 := kernel_eq hS (s := 3 / 4) (by norm_num) (by norm_num)
  rw [hk] at k1 k2 k3
  have e : Real.exp ((1 - 1 / 4) * c) * Real.exp ((1 - 3 / 4) * c) =
      Real.exp ((1 - 1 / 2) * c) * Real.exp ((1 - 1 / 2) * c) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h1 : (Real.exp ((1 - 1 / 4) * c) * κ) * (Real.exp ((1 - 3 / 4) * c) * κ) =
      (Real.exp ((1 - 1 / 2) * c) * κ) * (Real.exp ((1 - 1 / 2) * c) * κ) := by
    linear_combination κ ^ 2 * e
  rw [k1, k2, k3] at h1
  norm_num at h1

/-- Mode `2` of every realization of `sysA` has dimension at least one. -/
theorem one_le {S : System 1 1} (hS : sysA.IsRealization 2 times S) : 1 ≤ S.n 2 := by
  by_contra hcon
  have h0 : S.n 2 = 0 := by omega
  have hsub : ∀ x y : Fin (S.n 2) → ℝ, x = y := by
    intro x y
    funext i
    exact absurd i.2 (by omega)
  have k := kernel_eq hS (s := 1 / 2) (by norm_num) (by norm_num)
  rw [kernel, hsub (S.J 1 _) 0, map_zero] at k
  norm_num at k

theorem sysA_minimal : sysA.IsMinimalRealization 2 times sysA := by
  refine ⟨rfl, fun S hS k hk => ?_⟩
  interval_cases k
  · exact Nat.zero_le _
  · exact two_le hS
  · exact one_le hS

/-- The free states of the tail of `sysA` from mode `1`. -/
noncomputable def tailState : ∀ k, ℝ → Fin ((sysA.tail 1).n k) → ℝ
  | 0, r => NormedSpace.exp ((r - 1) • nil) ![0, 1]
  | _ + 1, _ => 0

theorem sysA_tail_not_observable : ¬ sysA.TailObservable 2 times 1 := by
  intro h
  have hact0 : ∀ r, r ∈ active (2 - 1) (fun k => times (1 + k)) 0 ↔ r < 1 := by
    intro r
    have : times (1 + (0 + 1)) = 1 := times_two
    simp [active, times_two]
  have hT : times (1 + 1) = 1 := times_two
  have s0 : (sysA.tail 1).IsSolution (2 - 1) (fun k => times (1 + k)) 0 (fun _ _ => 0) 0 := by
    refine ⟨piecewiseContinuous_zero, ?_, ?_, ?_⟩
    · intro k _ a _ b _ _
      rw [System.flow_zero, map_zero]
    · intro k _ a _
      rw [System.flow_zero, map_zero, map_zero]
    · intro k _ r _
      simp
  have s1 : (sysA.tail 1).IsSolution (2 - 1) (fun k => times (1 + k)) 0 tailState 0 := by
    refine ⟨piecewiseContinuous_zero, ?_, ?_, ?_⟩
    · intro k hk a _ b _ _
      rw [System.flow_zero]
      have hk' : k ≤ 1 := hk
      interval_cases k
      · change NormedSpace.exp ((b - 1) • nil) ![0, 1] =
          NormedSpace.exp ((b - a) • nil) (NormedSpace.exp ((a - 1) • nil) ![0, 1])
        rw [exp_smul_add]; congr 2; ring_nf
      · change (0 : Fin 1 → ℝ) = (NormedSpace.exp ((b - a) • (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))) :
          (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) 0
        rw [map_zero]
    · intro k hk a _
      rw [System.flow_zero]
      have hk' : k < 1 := hk
      interval_cases k
      change (0 : Fin 1 → ℝ) = outMap (NormedSpace.exp ((times (1 + (0 + 1)) - a) • nil)
        (NormedSpace.exp ((a - 1) • nil) ![0, 1]))
      have ht : times (1 + (0 + 1)) = 1 := times_two
      rw [ht, exp_smul_add, exp_nil, outMap_apply]
      have : (1 - a + (a - 1)) = 0 := by ring
      rw [this]
      simp
      rfl
    · intro k hk r _
      have hk' : k ≤ 1 := hk
      interval_cases k
      · change (0 : Fin 1 → ℝ) = 0 + 0
        rw [add_zero]
      · change (0 : Fin 1 → ℝ) = 0 + 0
        rw [add_zero]
  have e := h 0 _ _ 0 s0 s1 0 (Nat.zero_le _) 0 ((hact0 0).2 one_pos)
  have e1 : (0 : Fin 2 → ℝ) = NormedSpace.exp (((0 : ℝ) - 1) • nil) ![0, 1] := e
  rw [exp_nil] at e1
  have := congrFun e1 1
  simp at this

/-! ### A realization that is not minimal although all tails are observable -/

/-- Two scalar modes without dynamics, with the jump map `0` and the full state as output. -/
noncomputable def sysB : System 1 1 where
  n _ := 1
  A _ := 0
  B _ := 0
  C _ := ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
  D _ := 0
  J _ := 0

/-- The dimensions `1, 0`. -/
def dimC : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

/-- The same without a state in the second mode. -/
noncomputable def sysC : System 1 1 where
  n := dimC
  A _ := 0
  B _ := 0
  C | 0 => ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
    | _ + 1 => 0
  D _ := 0
  J _ := 0

theorem sysB_observable (i : ℕ) : sysB.TailObservable 1 times i := by
  intro u x x' y hx hx' k hk r hr
  have h1 := hx.2.2.2 k hk r hr
  have h2 := hx'.2.2.2 k hk r hr
  have e1 : y r = x k r := h1.trans (add_zero (M := Fin 1 → ℝ) (x k r))
  have e2 : y r = x' k r := h2.trans (add_zero (M := Fin 1 → ℝ) (x' k r))
  rw [← e1, ← e2]

/-- From a solution of `sysB` to one of `sysC`. -/
noncomputable def toC (x : ∀ k, ℝ → Fin (sysB.n k) → ℝ) : ∀ k, ℝ → Fin (sysC.n k) → ℝ
  | 0, r => x 0 r
  | _ + 1, _ => 0

/-- From a solution of `sysC` to one of `sysB`. -/
noncomputable def toB (x : ∀ k, ℝ → Fin (sysC.n k) → ℝ) : ∀ k, ℝ → Fin (sysB.n k) → ℝ
  | 0, r => x 0 r
  | _ + 1, _ => 0

theorem sysC_realization : sysB.IsRealization 1 times sysC := by
  have hmem1 : times 1 ∈ active 1 times 1 := ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
  have hmem0 : times 1 - 1 ∈ active 1 times 0 :=
    ⟨fun h => absurd h (lt_irrefl _), fun _ => by change times 1 - 1 < times 1; linarith⟩
  ext ⟨u, y⟩
  constructor
  · rintro ⟨x, hu, hdyn, hjump, hout⟩
    refine ⟨toB x, hu, ?_, ?_, ?_⟩
    · intro k hk a ha b hb hab
      interval_cases k
      · exact hdyn 0 (Nat.zero_le _) a ha b hb hab
      · change (0 : Fin 1 → ℝ) = NormedSpace.exp ((b - a) • (0 : (Fin 1 → ℝ) →L[ℝ] _)) 0 +
          ∫ r in a..b, NormedSpace.exp ((b - r) • (0 : (Fin 1 → ℝ) →L[ℝ] _)) 0
        simp
    · intro k hk a ha
      interval_cases k
      rfl
    · intro k hk r hr
      interval_cases k
      · exact hout 0 (Nat.zero_le _) r hr
      · have := hout 1 le_rfl r hr
        change y r = 0 + 0 at this
        exact this
  · rintro ⟨x, hu, hdyn, hjump, hout⟩
    have hz : ∀ r ∈ active 1 times 1, x 1 r = 0 := by
      intro r hr
      have e1 := hjump 0 (by norm_num) _ hmem0
      have e0 : x 1 (times 1) = 0 := e1
      have hr1 : times 1 ≤ r := hr.1 one_pos
      have e2 := hdyn 1 le_rfl _ hmem1 r hr hr1
      rw [e2, e0]
      change NormedSpace.exp ((r - times 1) • (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))) 0 +
          ∫ s in times 1..r, NormedSpace.exp ((r - s) • (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))) 0 = 0
      simp
    refine ⟨toC x, hu, ?_, ?_, ?_⟩
    · intro k hk a ha b hb hab
      interval_cases k
      · exact hdyn 0 (Nat.zero_le _) a ha b hb hab
      · exact Subsingleton.elim (α := Fin 0 → ℝ) _ _
    · intro k hk a ha
      interval_cases k
      exact Subsingleton.elim (α := Fin 0 → ℝ) _ _
    · intro k hk r hr
      interval_cases k
      · exact hout 0 (Nat.zero_le _) r hr
      · have e1 : y r = x 1 r := (hout 1 le_rfl r hr).trans (add_zero (M := Fin 1 → ℝ) (x 1 r))
        rw [hz r hr] at e1
        exact e1.trans (add_zero (0 : Fin 1 → ℝ)).symm

theorem sysB_not_minimal : ¬ sysB.IsMinimalRealization 1 times sysB := by
  rintro ⟨-, h⟩
  have h1 : (1 : ℕ) ≤ 0 := h sysC sysC_realization 1 le_rfl
  omega

/-- Both directions of the conjecture fail. -/
theorem main : Statement :=
  ⟨⟨1, 1, 2, times, sysA, sysA, times_strictMono, sysA_minimal, 1, one_lt_two,
    sysA_tail_not_observable⟩,
    1, 1, 1, times, sysB, sysB, times_strictMono, rfl, fun i _ => sysB_observable i,
    sysB_not_minimal⟩

end SwitchedObservability
