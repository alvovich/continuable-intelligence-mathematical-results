import ProjectedShapley.ThompsonDistance
import ProjectedShapley.CompactWordRate

/-! # The compact Thompson action reduction on the original cone -/

open Set Filter Function
open scoped Topology

namespace ProjectedShapley

variable {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace A] [PseudoMetricSpace B] [CompactSpace A] [CompactSpace B]

set_option maxHeartbeats 1200000 in
-- The nested cone and subtype transports require additional elaboration.
/-- Compact-action rates differ from their finite action nets by at most the Thompson radii. -/
theorem proper_cone_compact_action_rate
    (C : ProperCone ℝ E) (m : E →L[ℝ] ℝ) (hM : ∀ x ∈ C, 0 ≤ m x)
    (X : Set E) (hX : IsCompact X) (x₀ : X)
    (hsmall : X ⊆ intrinsicInterior ℝ (massOneSection C m))
    (hsolid : (interior (C : Set E)).Nonempty)
    (a₀ : A) (b₀ : B)
    (P : A → E →L[ℝ] E) (Q : B → E →L[ℝ] E)
    (hP : ∀ a x, x ∈ C → P a x ∈ C)
    (hQ : ∀ b x, x ∈ C → Q b x ∈ C)
    (hPi : ∀ a x, x ∈ interior (C : Set E) → P a x ∈ interior (C : Set E))
    (hQi : ∀ b x, x ∈ interior (C : Set E) → Q b x ∈ interior (C : Set E))
    (hPd : ∀ a a', dist a a' = thompson C (P a) (P a'))
    (hQd : ∀ b b', dist b b' = thompson C (Q b) (Q b'))
    (hPartP : ∀ a a', (mapGaugeSet C (P a) (P a')).Nonempty)
    (hPartQ : ∀ b b', (mapGaugeSet C (Q b) (Q b')).Nonempty)
    (hInv : ∀ a b (x : X), (m (Q b (P a x.val)))⁻¹ • Q b (P a x.val) ∈ X) :
    let T := fun a b => (Q b).comp (P a)
    let hn : ∀ x : X, m x.val = 1 := fun x => (intrinsicInterior_subset (hsmall x.property)).2
    let hi : ∀ x : X, x.val ∈ interior (C : Set E) := fun x =>
      intrinsicInterior_massOneSection_subset C m hM hsolid x₀.val (hn x₀) (hsmall x.property)
    let hp := fun a b (x : X) => mass_pos_on_interior C m hM x₀.val (hn x₀)
      (hQi b _ (hPi a _ (hi x)))
    let r := fun x a b => coneReward m X (T a b) (hp a b) x
    let N := fun x a b => coneNext m X (T a b) (hp a b) (hInv a b) x
    ∃ ρ : ℝ,
      (∀ (w : X → ℝ) (x : X), boundedPayoff w →
        Tendsto (fun n : ℕ => (((setShapley univ univ r N)^[n]) w x) / (n : ℝ)) atTop (𝓝 ρ)) ∧
      (∀ x : X, Tendsto (fun n : ℕ => compactWordValue n
        (fun w => coneFunk C (rawProduct T x.val w) x.val) / (n : ℝ)) atTop (𝓝 ρ)) ∧
      ∀ (as : Finset A) (bs : Finset B) (ha : as.Nonempty) (hb : bs.Nonempty) (dA dB : ℝ),
        (∀ a, ∃ a' ∈ as, dist a a' ≤ dA) →
        (∀ b, ∃ b' ∈ bs, dist b b' ≤ dB) →
        ∃ ρf : ℝ, |ρ - ρf| ≤ dA + dB ∧ ∀ x : X,
          Tendsto (fun n : ℕ => wordValue as bs ha hb n
            (fun w => coneFunk C (rawProduct T x.val w) x.val) / (n : ℝ)) atTop (𝓝 ρf) := by
  classical
  intro T hn hi hp r N
  let := isCompact_iff_compactSpace.mp hX
  have hMap (a : A) (b : B) (x : E) (hx : x ∈ C) : T a b x ∈ C :=
    hQ b _ (hP a _ hx)
  have hInt (a : A) (b : B) (x : E) (hx : x ∈ interior (C : Set E)) :
      T a b x ∈ interior (C : Set E) := hQi b _ (hPi a _ hx)
  have hom (x : X) (a : A) (b : B) : T a b x.val = m (T a b x.val) • (N x a b).val := by
    change T a b x.val = m (T a b x.val) • ((m (T a b x.val))⁻¹ • T a b x.val)
    have hpos : 0 < m (T a b x.val) := hp a b x
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hPA (a a' : A) : coneMapBound C (Real.exp (dist a a')) (P a) (P a') := by
    have pos (z : A) := mass_pos_on_interior C m hM x₀.val (hn x₀) (hPi z _ (hi x₀))
    apply ((thompson_le_iff C m hM x₀.val (hi x₀) _ _ (pos a) (pos a')
      (fun x hx => interior_subset (hPi a' x hx)) (fun x hx => interior_subset (hPi a x hx))
      (hPartP a a') (hPartP a' a) (dist a a')).mp (hPd a a').ge).1
  have hQB (b b' : B) : coneMapBound C (Real.exp (dist b b')) (Q b) (Q b') := by
    have pos (z : B) := mass_pos_on_interior C m hM x₀.val (hn x₀) (hQi z _ (hi x₀))
    apply ((thompson_le_iff C m hM x₀.val (hi x₀) _ _ (pos b) (pos b')
      (fun x hx => interior_subset (hQi b' x hx)) (fun x hx => interior_subset (hQi b x hx))
      (hPartQ b b') (hPartQ b' b) (dist b b')).mp (hQd b b').ge).1
  have cmp (v : X → ℝ) (hV : ∀ x y : X, v x - v y ≤ coneFunk C x.val y.val)
      (x : X) (a a' : A) (b b' : B) :
      r x a b + v (N x a b) ≤ r x a' b' + v (N x a' b') + (dist a a' + dist b b') := by
    have hD := coneMapBound_comp C (Real.exp_pos (dist a a')).le (hPA a a') (hQB b b')
      (hPi a') (hQ b) x.val (hi x)
    rw [← Real.exp_add] at hD
    change Real.exp (dist a a' + dist b b') • T a' b' x.val - T a b x.val ∈ C at hD
    rw [hom x a' b', hom x a b] at hD
    have h := coneValue_of_dominated_successors C m hM v hV (hi (N x a' b'))
      (hn (N x a b)) (hn (N x a' b')) (hp a b x) (hp a' b' x) (Real.exp_pos _) hD
    rwa [Real.log_exp] at h
  have hvzero (x y : X) : (0 : ℝ) - 0 ≤ coneFunk C x.val y.val := by
    rw [sub_zero]
    exact coneFunk_nonneg_of_normalized C m hM (hi y) (hn x) (hn y)
  obtain ⟨D₁, hD₁⟩ := (isCompact_range (continuous_id.dist
    (continuous_const : Continuous (fun _ : A => a₀)))).bddAbove
  obtain ⟨D₂, hD₂⟩ := (isCompact_range (continuous_id.dist
    (continuous_const : Continuous (fun _ : B => b₀)))).bddAbove
  obtain ⟨D₃, hD₃⟩ := (isCompact_range
    (coneReward m X (T a₀ b₀) (hp a₀ b₀)).continuous.abs).bddAbove
  have hR (x : X) (a : A) (b : B) : |r x a b| ≤ D₁ + D₂ + D₃ := by
    have ha : dist a a₀ ≤ D₁ := hD₁ (mem_range_self a)
    have hb : dist b b₀ ≤ D₂ := hD₂ (mem_range_self b)
    have h₃ : |r x a₀ b₀| ≤ D₃ := hD₃ (mem_range_self x)
    have hl := cmp (fun _ => 0) hvzero x a a₀ b b₀
    have hh := cmp (fun _ => 0) hvzero x a₀ a b₀ b
    rw [dist_comm a₀ a, dist_comm b₀ b] at hh
    rw [abs_le]
    exact ⟨by linarith [(abs_le.mp h₃).1], by linarith [(abs_le.mp h₃).2]⟩
  have finite (as : Finset A) (bs : Finset B) (ha : as.Nonempty) (hb : bs.Nonempty)
      (dA dB : ℝ) (haNet : ∀ a, ∃ a' ∈ as, dist a a' ≤ dA)
      (hbNet : ∀ b, ∃ b' ∈ bs, dist b b' ≤ dB) :
      ∃ (v : X → ℝ) (ρf : ℝ), boundedPayoff v ∧
        (∀ x, |setShapley univ univ r N v x - (v x + ρf)| ≤ dA + dB) ∧ ∀ x : X,
          Tendsto (fun n : ℕ => wordValue as bs ha hb n
            (fun w => coneFunk C (rawProduct T x.val w) x.val) / (n : ℝ)) atTop (𝓝 ρf) := by
    obtain ⟨v, ρf, he, hv, hrho⟩ :=
      proper_cone_finite_escape_rate C m hM X hX x₀ hsmall hsolid as bs ha hb T hMap hInt hInv
    obtain ⟨V, hV⟩ := (isCompact_range v.continuous.abs).bddAbove
    have hVB (x : X) : |v x| ≤ V := hV (mem_range_self x)
    have dnA : 0 ≤ dA := by obtain ⟨a, _, h⟩ := haNet a₀; exact dist_nonneg.trans h
    have dnB : 0 ≤ dB := by obtain ⟨b, _, h⟩ := hbNet b₀; exact dist_nonneg.trans h
    refine ⟨v, ρf, ⟨V, hVB⟩, fun x => ?_, hrho⟩
    have hd := orderedValue_action_net_error univ (as : Set A) univ (bs : Set B)
      (by exact ha) (by exact hb) (subset_univ _) (subset_univ _)
      (f := fun a b => r x a b + v (N x a b)) (D₁ + D₂ + D₃ + V) (dA + dB)
      (fun a _ b _ => (abs_add_le _ _).trans (by linarith [hR x a b, hVB (N x a b)]))
      (fun a _ => by
        obtain ⟨a', hmem, hdist⟩ := haNet a
        refine ⟨a', hmem, fun b _ => abs_sub_le_iff.mpr ?_⟩
        have hl := cmp v hv x a a' b b
        have hu := cmp v hv x a' a b b
        rw [dist_comm a' a] at hu
        rw [dist_self] at hl hu
        exact ⟨by linarith, by linarith⟩)
      (fun b _ => by
        obtain ⟨b', hmem, hdist⟩ := hbNet b
        refine ⟨b', hmem, fun a _ => abs_sub_le_iff.mpr ?_⟩
        have hl := cmp v hv x a a b b'
        have hu := cmp v hv x a a b' b
        rw [dist_comm b' b] at hu
        rw [dist_self] at hl hu
        exact ⟨by linarith, by linarith⟩)
    rw [setOrderedValue_coe_finset as bs ha hb] at hd
    change (shapley as bs ha hb r N v x - (dA + dB) ≤ setShapley univ univ r N v x) ∧
      setShapley univ univ r N v x ≤ shapley as bs ha hb r N v x + (dA + dB) at hd
    rw [he x] at hd
    rw [abs_le]
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  obtain ⟨ρ, hrho, hbound⟩ := compact_game_rate_of_finite_brackets
    (s := univ) (t := univ) ⟨a₀, mem_univ _⟩ ⟨b₀, mem_univ _⟩
    (fun x a _ b _ => hR x a b) N (fun δ hδ => by
      have hpos : 0 < δ / 2 := by positivity
      obtain ⟨as, ha, _, haNet⟩ := nonempty_finite_net_of_compact isCompact_univ
        ⟨a₀, mem_univ _⟩ hpos
      obtain ⟨bs, hb, _, hbNet⟩ := nonempty_finite_net_of_compact isCompact_univ
        ⟨b₀, mem_univ _⟩ hpos
      obtain ⟨v, a, hbV, hV, _⟩ := finite as bs ha hb _ _
        (fun a => haNet a (mem_univ a)) (fun b => hbNet b (mem_univ b))
      exact ⟨v, a, hbV, fun x => (hV x).trans (by linarith)⟩) x₀
  refine ⟨ρ, hrho, fun x => ?_, fun as bs ha hb da db haNet hbNet => ?_⟩
  · let := Nonempty.intro a₀
    let := Nonempty.intro b₀
    have hnorm (y : X) (a : A) (b : B) : T a b y.val =
        Real.exp (r y a b) • (N y a b).val := by
      have q : r y a b = Real.log (m (T a b y.val)) := rfl
      have hpos : 0 < m (T a b y.val) := hp a b y
      rw [q, Real.exp_log hpos]
      exact hom y a b
    have hcont : Continuous (fun y : X => coneFunk C y.val x.val) :=
      (continuous_coneFunk_on_compact C m hM X hX (fun y hy => hi ⟨y, hy⟩)
        (fun y hy => hn ⟨y, hy⟩)).comp
        (continuous_id.prodMk (continuous_const : Continuous (fun _ : X => x)))
    obtain ⟨D, hD⟩ := (isCompact_range hcont.abs).bddAbove
    have hTail : boundedPayoff (fun y : X => coneFunk C y.val x.val) :=
      ⟨D, fun z => hD (mem_range_self z)⟩
    simp only [compactWordValue_coneFunk C m hM Subtype.val T r N hR hi
      (fun y => hn y ▸ zero_lt_one) hnorm _ x hTail]
    exact hrho _ x hTail
  · obtain ⟨v, a, hv, h, hh⟩ := finite as bs ha hb da db haNet hbNet
    exact ⟨a, hbound v a _ hv h, hh⟩

end ProjectedShapley
