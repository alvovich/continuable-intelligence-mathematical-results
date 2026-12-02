import AdiabaticPositivity.DecisionInput

/-! # Deciding analytic feasibility of partially prescribed physical jets -/

namespace AdiabaticPositivity.QE

open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open RealAlgebraicEffective
open RealAlgebraicEffective.FiniteQuantification

/-- Actual linear maps in all five coefficient arrays. -/
@[ext]
structure JetMaps {a b : ℕ} (S : Shape a) (T : Shape b) where
  full : ℕ → BlockEnd (MatrixShape T)
  inject : ℕ → BlockMap (MatrixShape S) (MatrixShape T)
  reduceGen : ℕ → BlockEnd (MatrixShape S)
  reduce : ℕ → BlockMap (MatrixShape T) (MatrixShape S)
  project : ℕ → BlockEnd (MatrixShape T)

private abbrev Carrier {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ) :=
  Fin (coeffCount p (size S) (size T) + 1) → ℝ

private abbrev Codes {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ) :=
  Fin (coeffCount p (size S) (size T) + 1) → Option AlgebraicCode.Code

noncomputable def readMaps {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ) (protectR : Bool)
    (x : Carrier S T p) : JetMaps S T where
  full := continuousLinears T T
    (fun k r s => termAtCoefficient p (size S) (size T) 0 k r s p)
    (prefixEnv x (fun _ => 0))
  inject := continuousLinears S T
    (fun k r s => termAtCoefficient p (size S) (size T) 1 k r s (p + 1))
    (prefixEnv x (fun _ => 0))
  reduceGen := continuousLinears S S
    (fun k r s => termAtCoefficient p (size S) (size T) 2 k r s (p + 1)) (prefixEnv x (fun _ => 0))
  reduce := continuousLinears T S
    (fun k r s => termAtCoefficient p (size S) (size T) 3 k r s (if protectR then p + 1 else p))
    (prefixEnv x (fun _ => 0))
  project := continuousLinears T T
    (fun k r s => termAtCoefficient p (size S) (size T) 4 k r s p)
    (prefixEnv x (fun _ => 0))

def JetMaps.Reduces {a b : ℕ} {S : Shape a} {T : Shape b} (M : JetMaps S T) (p : ℕ)
    (protectP : Bool) : Prop :=
  ReducesWithProjection p (fun k => (M.full k).toLinearMap) (fun k => (M.inject k).toLinearMap)
    (fun k => (M.reduceGen k).toLinearMap) (fun k => (M.reduce k).toLinearMap)
    (if protectP then some (fun k => (M.project k).toLinearMap) else none)

def JetMaps.AnalyticFeasible {a b : ℕ} {S : Shape a} {T : Shape b} (M : JetMaps S T) (p : ℕ)
    (protectR protectP : Bool) : Prop :=
  M.Reduces p protectP ∧ AnalyticRepresentative p M.inject IsCPTP ∧
    AnalyticRepresentative p M.reduceGen IsCPTPSemigroupGenerator ∧
    AnalyticRepresentative p M.reduce (fun x => protectR = true → IsCPTP x)

def JetMaps.DegreeBound {a b : ℕ} {S : Shape a} {T : Shape b} (M : JetMaps S T) (p : ℕ)
    (protectR : Bool) : Prop :=
  (∀ k, p < k → M.full k = 0) ∧
  (∀ k, p + 1 < k → M.inject k = 0) ∧
  (∀ k, p + 1 < k → M.reduceGen k = 0) ∧
  (∀ k, (if protectR then p + 1 else p) < k → M.reduce k = 0) ∧
  (∀ k, p < k → M.project k = 0)

def JetMaps.IntervalFeasible {a b : ℕ} {S : Shape a} {T : Shape b} (M : JetMaps S T)
    (p : ℕ) (protectR protectP : Bool) (δ : ℝ) : Prop :=
  M.Reduces p protectP ∧ 0 < δ ∧
  ∀ t : ℝ, 0 ≤ t → t ≤ δ →
    IsCPTP (jet M.inject (p + 1) t) ∧
    IsCPTPSemigroupGenerator (jet M.reduceGen (p + 1) t) ∧
    (protectR = true → IsCPTP (jet M.reduce (p + 1) t))

private theorem eventuallyIci_iff {P : ℝ → Prop} :
    (∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, P t) ↔ ∃ δ > 0, ∀ t, 0 ≤ t → t ≤ δ → P t := by
  change {t | P t} ∈ 𝓝[Set.Ici (0 : ℝ)] 0 ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε / 2, by positivity, fun t ht hle => h ⟨?_,ht⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht]
    linarith
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun t ⟨hb,ht⟩ => h t ht (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht] at hb
      exact hb.le)⟩

private theorem term_tail {p a b : ℕ} (j : MapTag) {k degree : ℕ} (h : degree < k)
    (x : Fin (coeffCount p a b + 1) → ℝ) :
    evalRect (fun r s => termAtCoefficient p a b j k r s degree)
      (prefixEnv x (fun _ => 0)) = 0 := by
  ext r s
  simp [termAtCoefficient, not_le.mpr h, evalRect_apply]

theorem readMaps_degreeBound {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ) (protectR : Bool)
    (x : Carrier S T p) : (readMaps S T p protectR x).DegreeBound p protectR := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro k hk
    simp only [readMaps, continuousLinears, linears]
  · erw [term_tail 0 hk x, map_zero, map_zero]
  · erw [term_tail 1 hk x, map_zero, map_zero]
  · erw [term_tail 2 hk x, map_zero, map_zero]
  · erw [term_tail 3 hk x, map_zero, map_zero]
  · erw [term_tail 4 hk x, map_zero, map_zero]

set_option maxHeartbeats 1500000 in
-- Reading the optional projection rearranges dependent matrix arrays.
theorem decideJetProblem_iff_interval {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ)
    (protectR protectP : Bool) (codes : Codes S T p) :
    decideJetProblem S T p protectR protectP codes = true ↔
      ∃ x : Carrier S T p,
        (∀ i z, codes i = some z → x i = AlgebraicCode.value z) ∧
        (readMaps S T p protectR x).IntervalFeasible p protectR protectP
          (x (Fin.last (coeffCount p (size S) (size T)))) := by
  rw [decideJetProblem_correct]
  cases protectP <;> rfl

set_option maxHeartbeats 1500000 in
-- Reading the optional projection rearranges dependent matrix arrays.
theorem decideJetProblem_iff_algebraic_interval {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ)
    (protectR protectP : Bool) (codes : Codes S T p) :
    decideJetProblem S T p protectR protectP codes = true ↔
      ∃ x : Carrier S T p, (∀ i, IsAlgebraic ℚ (x i)) ∧
        (∀ i z, codes i = some z → x i = AlgebraicCode.value z) ∧
        (readMaps S T p protectR x).IntervalFeasible p protectR protectP
          (x (Fin.last (coeffCount p (size S) (size T)))) := by
  rw [decideJetProblem_algebraic_correct]
  cases protectP <;> rfl

theorem intervalFeasible_to_analytic {a b : ℕ} {S : Shape a} {T : Shape b} {M : JetMaps S T}
    {p : ℕ} {protectR protectP : Bool} {δ : ℝ} (hD : M.DegreeBound p protectR)
    (h : M.IntervalFeasible p protectR protectP δ) : M.AnalyticFeasible p protectR protectP := by
  obtain ⟨hC,hδ,hPhysical⟩ := h
  obtain ⟨_,hJ,hG,hR,_⟩ := hD
  have hR' (k : ℕ) (hk : p + 1 < k) : M.reduce k = 0 := by
    exact hR k (by cases protectR <;> simp_all; omega)
  have hp := eventuallyIci_iff.mpr ⟨δ,hδ,hPhysical⟩
  exact ⟨hC,
    polynomial_analyticRepresentative (fun _ _ => rfl) hJ (hp.mono fun _ ht => ht.1),
    polynomial_analyticRepresentative (fun _ _ => rfl) hG (hp.mono fun _ ht => ht.2.1),
    polynomial_analyticRepresentative (fun _ _ => rfl) hR' (hp.mono fun _ ht => ht.2.2)⟩

/-- The analytic theorem preserves every originally prescribed coefficient. -/
def JetMaps.SameLow {a b : ℕ} {S : Shape a} {T : Shape b} (M N : JetMaps S T) (p : ℕ) : Prop :=
  SameJet p M.full N.full ∧ SameJet p M.inject N.inject ∧ SameJet p M.reduceGen N.reduceGen ∧
  SameJet p M.reduce N.reduce ∧ SameJet p M.project N.project

set_option maxHeartbeats 1700000 in
-- The main reduction carries the dependent shapes of all three physical maps.
theorem analyticFeasible_to_interval {a b : ℕ} {S : Shape a} {T : Shape b} {M : JetMaps S T}
    {p : ℕ} {protectR protectP : Bool} (hD : M.DegreeBound p protectR)
    (h : M.AnalyticFeasible p protectR protectP) :
    ∃ N : JetMaps S T, ∃ δ, N.SameLow M p ∧ N.DegreeBound p protectR ∧
      N.IntervalFeasible p protectR protectP δ := by
  obtain ⟨hC,hAnalytic⟩ := h
  let P := if protectP then some M.project else none
  have hProj : P.map (fun f k => (f k).toLinearMap) =
      if protectP then some (fun k => (M.project k).toLinearMap) else none := by
    cases protectP <;> rfl
  have hC' : ReducesWithProjection p (fun k => (M.full k).toLinearMap)
      (fun k => (M.inject k).toLinearMap) (fun k => (M.reduceGen k).toLinearMap)
      (fun k => (M.reduce k).toLinearMap) (P.map fun f k => (f k).toLinearMap) := by
    rw [hProj]
    exact hC
  obtain ⟨j,g,r,hj,hg,hr,hjd,hgd,hrd,hcv,hp⟩ :=
    (positive_polynomial_adiabatic_jets p protectR M.full M.inject M.reduceGen M.reduce P hC').mp
      hAnalytic
  let N : JetMaps S T := ⟨M.full,j,g,r,M.project⟩
  obtain ⟨δ,hδ,hP⟩ := eventuallyIci_iff.mp hp
  refine ⟨N,δ,⟨fun _ _ => rfl,hj,hg,hr,fun _ _ => rfl⟩,
    ⟨hD.1,hjd,hgd,hrd,hD.2.2.2.2⟩,?_,hδ,?_⟩
  · rw [hProj] at hcv
    exact hcv
  · intro t ht hle
    exact ⟨(hP t ht hle).1,(hP t ht hle).2.1,(hP t ht hle).2.2.1⟩


private noncomputable def mapMatrices {a b : ℕ} {S : Shape a} {T : Shape b} (M : JetMaps S T)
    (j : MapTag) (k : ℕ) :
    Matrix (Fin (rows (size S) (size T) j)) (Fin (cols (size S) (size T) j)) ℂ := by
  induction j using Fin.cases with
  | zero => exact coordinates T T (M.full k).toLinearMap
  | succ j =>
    induction j using Fin.cases with
    | zero => exact coordinates S T (M.inject k).toLinearMap
    | succ j =>
      induction j using Fin.cases with
      | zero => exact coordinates S S (M.reduceGen k).toLinearMap
      | succ j =>
        induction j using Fin.cases with
        | zero => exact coordinates T S (M.reduce k).toLinearMap
        | succ j =>
          induction j using Fin.cases with
          | zero => exact coordinates T T (M.project k).toLinearMap
          | succ j => exact Fin.elim0 j

private def mapDegree (p : ℕ) (protectR : Bool) : MapTag → ℕ :=
  ![p,p + 1,p + 1,if protectR then p + 1 else p,p]

private theorem mapDegree_le (p : ℕ) (protectR : Bool) (j : MapTag) :
    mapDegree p protectR j ≤ p + 1 := by
  fin_cases j <;> cases protectR <;> simp [mapDegree]

private theorem mapDegree_ge (p : ℕ) (protectR : Bool) (j : MapTag) :
    p ≤ mapDegree p protectR j := by
  fin_cases j <;> cases protectR <;> simp [mapDegree]

set_option maxHeartbeats 1700000 in
-- Dependent coordinate spaces are reduced at each of the five concrete map tags.
private theorem mapMatrices_tail {a b : ℕ} {S : Shape a} {T : Shape b} {M : JetMaps S T}
    {p : ℕ} {protectR : Bool} (hD : M.DegreeBound p protectR) (j : MapTag) {k : ℕ}
    (hk : mapDegree p protectR j < k) : mapMatrices M j k = 0 := by
  obtain ⟨hL,hJ,hG,hR,hP⟩ := hD
  fin_cases j
  · exact (congrArg (fun C => coordinates T T C.toLinearMap) (hL k hk)).trans (map_zero _)
  · exact (congrArg (fun C => coordinates S T C.toLinearMap) (hJ k hk)).trans (map_zero _)
  · exact (congrArg (fun C => coordinates S S C.toLinearMap) (hG k hk)).trans (map_zero _)
  · exact (congrArg (fun C => coordinates T S C.toLinearMap) (hR k hk)).trans (map_zero _)
  · exact (congrArg (fun C => coordinates T T C.toLinearMap) (hP k hk)).trans (map_zero _)

set_option maxHeartbeats 1700000 in
-- Coordinates and Euclidean linear-map instances are specialized to each map tag.
private theorem readMaps_entry {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ)
    (protectR : Bool) (x : Carrier S T p) (j : MapTag) (k : ℕ) :
    mapMatrices (readMaps S T p protectR x) j k =
      evalRect (fun r s => termAtCoefficient p (size S) (size T) j k r s (mapDegree p protectR j))
        (prefixEnv x (fun _ => 0)) := by
  fin_cases j
  · exact (coordinates T T).apply_symm_apply _
  · exact (coordinates S T).apply_symm_apply _
  · exact (coordinates S S).apply_symm_apply _
  · exact (coordinates T S).apply_symm_apply _
  · exact (coordinates T T).apply_symm_apply _

set_option maxHeartbeats 1700000 in
-- Five matrix spaces are transported back to their continuous coefficient maps.
theorem readMaps_surjective {a b : ℕ} {S : Shape a} {T : Shape b} {M : JetMaps S T}
    {p : ℕ} {protectR : Bool} (hD : M.DegreeBound p protectR) (δ : ℝ) :
    ∃ x : Carrier S T p,
      x (Fin.last (coeffCount p (size S) (size T))) = δ ∧
      readMaps S T p protectR x = M := by
  obtain ⟨x,hδ,hX⟩ := termSlots_surjective p (size S) (size T)
    (fun j k => mapMatrices M j k) δ
  refine ⟨x,hδ,?_⟩
  have hc (j : MapTag) (k : ℕ) : mapMatrices (readMaps S T p protectR x) j k =
      mapMatrices M j k := by
    rw [readMaps_entry]
    by_cases hk : k ≤ mapDegree p protectR j
    · have hkBound : k < p + 2 := (hk.trans (mapDegree_le p protectR j)).trans_lt (by omega)
      ext r s
      rw [evalRect_apply]
      have hTerm : termAtCoefficient p (size S) (size T) j k r s (mapDegree p protectR j) =
          termAtCoefficient p (size S) (size T) j k r s (p + 1) := by
        rw [termAtCoefficient, dif_pos ⟨hkBound,hk⟩, termAtCoefficient,
          dif_pos ⟨hkBound,hk.trans (mapDegree_le p protectR j)⟩]
      rw [hTerm]
      exact hX j ⟨k,hkBound⟩ r s
    · rw [term_tail _ (Nat.lt_of_not_ge hk) x, mapMatrices_tail hD j (Nat.lt_of_not_ge hk)]
  have hl (k : ℕ) := (coordinates T T).injective (hc 0 k)
  have hj (k : ℕ) := (coordinates S T).injective (hc 1 k)
  have hg (k : ℕ) := (coordinates S S).injective (hc 2 k)
  have hr (k : ℕ) := (coordinates T S).injective (hc 3 k)
  have hp (k : ℕ) := (coordinates T T).injective (hc 4 k)
  apply JetMaps.ext
  · exact funext fun k => ContinuousLinearMap.coe_injective (hl k)
  · exact funext fun k => ContinuousLinearMap.coe_injective (hj k)
  · exact funext fun k => ContinuousLinearMap.coe_injective (hg k)
  · exact funext fun k => ContinuousLinearMap.coe_injective (hr k)
  · exact funext fun k => ContinuousLinearMap.coe_injective (hp k)


private theorem readMaps_entryLow {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ)
    (protectR : Bool) (x : Carrier S T p) (j : MapTag) (k : Fin (p + 2)) (hk : (k : ℕ) ≤ p)
    (r : Fin (rows (size S) (size T) j)) (s : Fin (cols (size S) (size T) j)) :
    mapMatrices (readMaps S T p protectR x) j k r s =
      ⟨x (coefficientSlot p (size S) (size T) ⟨j,k,r,s,0⟩),
        x (coefficientSlot p (size S) (size T) ⟨j,k,r,s,1⟩)⟩ := by
  rw [readMaps_entry, evalRect_apply, termAtCoefficient,
    dif_pos ⟨k.isLt,hk.trans (mapDegree_ge p protectR j)⟩]
  have hRead (b : Fin 2) : prefixEnv x (fun _ => 0)
      (coefficientSlot p (size S) (size T) ⟨j,k,r,s,b⟩) =
        x (coefficientSlot p (size S) (size T) ⟨j,k,r,s,b⟩) := by
    rw [prefixEnv, dif_pos (coefficientSlot p (size S) (size T) ⟨j,k,r,s,b⟩).isLt]
  exact Complex.ext (hRead 0) (hRead 1)

private theorem mapMatrices_sameLow {a b : ℕ} {S : Shape a} {T : Shape b} {M N : JetMaps S T}
    {p : ℕ} (h : M.SameLow N p) (j : MapTag) (k : ℕ) (hk : k ≤ p) :
    mapMatrices M j k = mapMatrices N j k := by
  obtain ⟨hL,hJ,hG,hR,hP⟩ := h
  fin_cases j
  · exact congrArg (fun C => coordinates T T C.toLinearMap) (hL k hk)
  · exact congrArg (fun C => coordinates S T C.toLinearMap) (hJ k hk)
  · exact congrArg (fun C => coordinates S S C.toLinearMap) (hG k hk)
  · exact congrArg (fun C => coordinates T S C.toLinearMap) (hR k hk)
  · exact congrArg (fun C => coordinates T T C.toLinearMap) (hP k hk)

/-- Input algebraic codes prescribe arbitrary slots through order p, leaving witnesses free. -/
def PrescribesOnlyLow {a b : ℕ} {S : Shape a} {T : Shape b} {p : ℕ}
    (codes : Codes S T p) : Prop :=
  codes (Fin.last (coeffCount p (size S) (size T))) = none ∧
    ∀ c : CoeffSlot p (size S) (size T), p < (c.2.1 : ℕ) →
      codes (coefficientSlot p (size S) (size T) c) = none

private theorem low_codes_preserved {a b : ℕ} {S : Shape a} {T : Shape b} {p : ℕ}
    {protectR : Bool} {codes : Codes S T p} (hc : PrescribesOnlyLow (S := S) (T := T) codes)
    {x y : Carrier S T p} (h : (readMaps S T p protectR x).SameLow (readMaps S T p protectR y) p)
    (hy : ∀ i z, codes i = some z → y i = AlgebraicCode.value z) :
    ∀ i z, codes i = some z → x i = AlgebraicCode.value z := by
  intro i z hi
  by_cases hI : (i : ℕ) < coeffCount p (size S) (size T)
  · let c := (coeffSlotEncoding p (size S) (size T)).symm ⟨i,hI⟩
    have hcI : coefficientSlot p (size S) (size T) c = i := by
      unfold coefficientSlot
      rw [Equiv.apply_symm_apply]
      rfl
    have hk : (c.2.1 : ℕ) ≤ p := by
      by_contra! hlt
      rw [← hcI, hc.2 c hlt] at hi
      contradiction
    have hxy : x i = y i := by
      rw [← hcI]
      generalize hc' : c = d at hk ⊢
      obtain ⟨j,k,r,s,d⟩ := d
      have hEq := congrArg (fun W => W r s) (mapMatrices_sameLow h j k hk)
      rw [readMaps_entryLow S T p protectR x j k hk r s,
        readMaps_entryLow S T p protectR y j k hk r s] at hEq
      fin_cases d
      · exact congrArg Complex.re hEq
      · exact congrArg Complex.im hEq
    exact hxy.trans (hy i z hi)
  · have hI' : i = Fin.last (coeffCount p (size S) (size T)) := by
      apply Fin.ext
      have hi' := i.isLt
      simp
      omega
    rw [hI',hc.1] at hi
    contradiction

set_option maxHeartbeats 1600000 in
-- The verification composes the existing quantified polynomial decider with analytic repair.
theorem decideJetProblem_iff_analytic {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ)
    (protectR protectP : Bool) (codes : Codes S T p)
    (hc : PrescribesOnlyLow (S := S) (T := T) codes) :
    decideJetProblem S T p protectR protectP codes = true ↔
      ∃ x : Carrier S T p,
        (∀ i z, codes i = some z → x i = AlgebraicCode.value z) ∧
        (readMaps S T p protectR x).AnalyticFeasible p protectR protectP := by
  rw [decideJetProblem_iff_interval]
  constructor
  · rintro ⟨x,hc',h⟩
    exact ⟨x,hc',intervalFeasible_to_analytic (readMaps_degreeBound S T p protectR x) h⟩
  · rintro ⟨x,hc',ha⟩
    obtain ⟨N,δ,hl,hd,hf⟩ :=
      analyticFeasible_to_interval (readMaps_degreeBound S T p protectR x) ha
    obtain ⟨y,hy,hN⟩ := readMaps_surjective hd δ
    exact ⟨y,low_codes_preserved hc (hN.symm ▸ hl) hc',hy.symm ▸ hN.symm ▸ hf⟩

/-- Analytic feasibility is decided even when all freely selected jet coordinates
are required to be real algebraic. -/
theorem decideJetProblem_iff_algebraic_analytic {a b : ℕ} (S : Shape a) (T : Shape b) (p : ℕ)
    (protectR protectP : Bool) (codes : Codes S T p)
    (hc : PrescribesOnlyLow (S := S) (T := T) codes) :
    decideJetProblem S T p protectR protectP codes = true ↔
      ∃ x : Carrier S T p, (∀ i, IsAlgebraic ℚ (x i)) ∧
        (∀ i z, codes i = some z → x i = AlgebraicCode.value z) ∧
        (readMaps S T p protectR x).AnalyticFeasible p protectR protectP := by
  constructor
  · intro h
    obtain ⟨x,hAlg,hCode,hPhys⟩ := (decideJetProblem_iff_algebraic_interval S T p
      protectR protectP codes).mp h
    exact ⟨x,hAlg,hCode,intervalFeasible_to_analytic (readMaps_degreeBound S T p protectR x) hPhys⟩
  · rintro ⟨x,-,hCode,h⟩
    exact (decideJetProblem_iff_analytic S T p protectR protectP codes hc).mpr ⟨x,hCode,h⟩

end AdiabaticPositivity.QE
