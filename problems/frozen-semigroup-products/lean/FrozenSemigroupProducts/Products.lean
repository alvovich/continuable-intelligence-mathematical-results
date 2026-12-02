import FrozenSemigroupProducts.Multipliers
import FrozenSemigroupProducts.Partitions

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace FrozenSemigroupProducts

namespace Partition

/-- Physical time is the increasing affine image of the normalized partition. -/
noncomputable def affine {a b : ℝ} (p : Partition a b) (s d : ℝ) (hd : 0 < d) :
    Partition (s + d * a) (s + d * b) :=
  Partition.rec (motive := fun x y _ => Partition (s + d * x) (s + d * y))
    (fun x => .point (s + d * x))
    (fun h _ tail => .step (add_lt_add_right (mul_lt_mul_of_pos_left h hd) s) tail) p

lemma affine_smallMesh {a b δ s d : ℝ} {p : Partition a b} (hd : 0 < d)
    (hp : p.SmallMesh δ) : (p.affine s d hd).SmallMesh (d * δ) := by
  induction p with
  | point => trivial
  | @step a c b h tail ih =>
    exact ⟨by nlinarith [mul_lt_mul_of_pos_left hp.1 hd], ih hp.2⟩

/-- The frozen product in reverse chronological order. -/
noncomputable def frozen (right : Bool) {a b : ℝ} (p : Partition a b) :
    Hilbert →L[ℝ] Hilbert :=
  Partition.rec (motive := fun _ _ _ => Hilbert →L[ℝ] Hilbert)
    (fun _ => ContinuousLinearMap.id ℝ Hilbert)
    (fun {u v _} _ _ rest =>
      rest.comp (semigroup (tag right u v) (Real.toNNReal (v - u)))) p

@[simp]
lemma frozen_point (right : Bool) (a : ℝ) :
    (point a).frozen right = ContinuousLinearMap.id ℝ Hilbert := rfl

lemma frozen_ae (right : Bool) {a b : ℝ} (p : Partition a b) (f : Hilbert) :
    (p.frozen right f : Circle → ℝ) =ᵐ[volume] fun x =>
      Real.exp (-p.taggedSum right (fun u => rate (x - (u : Circle)))) * f x := by
  induction p generalizing f with
  | point => simp
  | @step a c b h tail ih =>
    let g := semigroup (tag right a c) (Real.toNNReal (c - a)) f
    filter_upwards [ih g, semigroup_ae (tag right a c) (Real.toNNReal (c - a)) f]
      with x ht hg
    change (tail.frozen right g) x = _
    rw [ht, show g x = kernel (tag right a c) (Real.toNNReal (c - a)) x * f x from hg]
    simp only [taggedSum_step, kernel, Real.coe_toNNReal _ (sub_nonneg.mpr h.le),
      neg_add, neg_mul, Real.exp_add, mul_assoc, mul_left_comm]

lemma ae_minorant_taggedSum_le (right : Bool) {a b : ℝ}
    (p : Partition a b) (N : ℕ) : ∀ᵐ x : Circle ∂volume,
    p.taggedSum right (fun u => minorant N (x - (u : Circle))) ≤
      p.taggedSum right (fun u => rate (x - (u : Circle))) := by
  induction p with
  | point => simp
  | @step a c b h tail ih =>
    have hm := (shift_measurePreserving (-tag right a c)).quasiMeasurePreserving.ae
      (ae_minorant_le_rate N)
    filter_upwards [ih, hm] with x ht hx
    have hx' : minorant N (x - (tag right a c : Circle)) ≤
        rate (x - (tag right a c : Circle)) := by
      simpa [shift, sub_eq_add_neg] using hx
    simp only [taggedSum_step]
    exact add_le_add (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr h.le)) ht

theorem norm_frozen_le_of_rate_bound (right : Bool) {a b : ℝ} (p : Partition a b)
    (M : ℝ) (hM : ∀ᵐ x : Circle ∂volume,
      M ≤ p.taggedSum right (fun u => rate (x - (u : Circle)))) :
    ‖p.frozen right‖ ≤ Real.exp (-M) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [p.frozen_ae right f, hM] with x hx hMx
  rw [hx, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hMx)) (norm_nonneg _)

theorem continuous_minorant_orbit (N : ℕ) (x : Circle) :
    Continuous (fun t : ℝ => minorant N (x - (t : Circle))) :=
  (continuous_minorant N).comp (continuous_const.sub (AddCircle.continuous_mk' 1))

lemma dist_sub_lift_le (x : Circle) (a b : ℝ) :
    dist (x - (a : Circle)) (x - (b : Circle)) ≤ |a - b| := by
  rw [dist_eq_norm, sub_sub_sub_cancel_left, ← AddCircle.coe_sub, abs_sub_comm]
  exact QuotientAddGroup.norm_mk_le_norm

/-- Uniform bounds for every tagged sum once the mesh is small enough. -/
theorem exists_mesh_for_rate_bound (right : Bool) {a b : ℝ}
    (hab : a < b) (M : ℝ) :
    ∃ δ > 0, ∀ p : Partition a b, p.SmallMesh δ →
      ∀ᵐ x : Circle ∂volume, M ≤ p.taggedSum right (fun u => rate (x - (u : Circle))) := by
  obtain ⟨N, hN⟩ := exists_uniform_integral_minorant hab (M + (b - a))
  have hcont := CompactSpace.uniformContinuous_of_continuous (continuous_minorant N)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hcont 1 zero_lt_one
  refine ⟨δ, hδ, fun p hp => ?_⟩
  filter_upwards [p.ae_minorant_taggedSum_le right N] with x hx
  have herror := p.taggedSum_error right hp (fun u => minorant N (x - (u : Circle)))
    (continuous_minorant_orbit N x) fun u v huv => by
      have h := hmod ((dist_sub_lift_le x u v).trans_lt huv)
      exact (by simpa only [Real.dist_eq] using h.le)
  exact (show M ≤ p.taggedSum right (fun u => minorant N (x - (u : Circle))) by
    linarith [hN x, (abs_le.mp herror).1]).trans hx

end Partition

/-- The cofinality condition satisfied by every self-similar partition system. -/
def IsCofinal (S : Type*) [Preorder S] (normalize : S → Partition 0 1) : Prop :=
  ∀ p : Partition 0 1, ∃ i : S, ∀ j : S, i ≤ j → p ≤ normalize j

theorem full_refinement_cofinal : IsCofinal (Partition 0 1) id :=
  fun p => ⟨p, fun _ h => h⟩

/-- The two scaled node sets in Dahya's self-similarity condition. -/
def SplitNodes (α : ℝ) (p q r : Partition 0 1) : Prop :=
  ∀ x, x ∈ r.nodes ↔ (∃ y ∈ p.nodes, x = α * y) ∨
    (∃ y ∈ q.nodes, x = α + (1 - α) * y)

def SelfSimilar (system : Set (Partition 0 1)) : Prop :=
  system.Nonempty ∧ ∀ p ∈ system, ∀ α ∈ Set.Icc (0 : ℝ) 1,
    ∃ q ∈ system, ∃ r ∈ system, ∃ k ∈ system, p ≤ k ∧ SplitNodes α q r k

theorem SelfSimilar.exists_refinement {system : Set (Partition 0 1)} (h : SelfSimilar system)
    (p : Partition 0 1) : ∃ q ∈ system, p ≤ q := by
  have addNodes (l : List ℝ) (hl : ∀ x ∈ l, x ∈ Set.Icc (0 : ℝ) 1) :
      ∃ q ∈ system, ∀ x ∈ l, x ∈ q.nodes := by
    induction l with
    | nil =>
      obtain ⟨q, hq⟩ := h.1
      exact ⟨q, hq, by simp⟩
    | cons α l ih =>
      obtain ⟨p, hp, hlp⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      obtain ⟨q, _, r, _, k, hk, hpk, hsplit⟩ := h.2 p hp α (hl α List.mem_cons_self)
      refine ⟨k, hk, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (hsplit x).mpr (Or.inl ⟨1, q.right_mem, by ring⟩)
      · exact hpk x (hlp x hx)
  obtain ⟨q, hq, hpq⟩ := addNodes p.nodes fun x hx => p.mem_nodes_Icc hx
  exact ⟨q, hq, hpq⟩

theorem SelfSimilar.cofinal {system : Set (Partition 0 1)} (h : SelfSimilar system) :
    IsCofinal system (fun i => i.1) := by
  intro p
  obtain ⟨q, hq, hpq⟩ := h.exists_refinement p
  exact ⟨⟨q, hq⟩, fun j hj => hpq.trans hj⟩

theorem SelfSimilar.directed {system : Set (Partition 0 1)} (h : SelfSimilar system) :
    IsDirectedOrder system := by
  constructor
  intro p q
  obtain ⟨r, hpr, hqr⟩ := exists_ge_ge p.1 q.1
  obtain ⟨s, hs, hrs⟩ := h.exists_refinement r
  exact ⟨⟨s, hs⟩, hpr.trans hrs, hqr.trans hrs⟩

abbrev TimeTriangle := {p : ℝ × ℝ // p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
  p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ≤ p.1}

open Partition (tag)

/-- Frozen product on affine images, with each zero-duration factor equal to the identity. -/
noncomputable def scaledFrozen (right : Bool) {a b : ℝ} (p : Partition a b) (s d : ℝ) :
    Hilbert →L[ℝ] Hilbert :=
  Partition.rec (motive := fun _ _ _ => Hilbert →L[ℝ] Hilbert)
    (fun _ => ContinuousLinearMap.id ℝ Hilbert)
    (fun {u v _} _ _ rest =>
      rest.comp (semigroup (s + d * tag right u v) (Real.toNNReal (d * (v - u))))) p

lemma scaledFrozen_step (right : Bool) {a b c : ℝ} (h : a < b) (p : Partition b c) (s d : ℝ) :
    scaledFrozen right (.step h p) s d =
      (scaledFrozen right p s d).comp
        (semigroup (s + d * tag right a b) (Real.toNNReal (d * (b - a)))) := rfl

lemma scaledFrozen_zero (right : Bool) {a b : ℝ} (p : Partition a b) (s : ℝ) :
    scaledFrozen right p s 0 = ContinuousLinearMap.id ℝ Hilbert := by
  induction p with
  | point => rfl
  | step h tail ih => simp [scaledFrozen_step, ih, semigroup_zero]

lemma scaledFrozen_eq_frozen_affine (right : Bool) {a b : ℝ} (p : Partition a b) (s d : ℝ)
    (hd : 0 < d) : scaledFrozen right p s d = (p.affine s d hd).frozen right := by
  induction p with
  | point => rfl
  | @step a c b h tail ih =>
    rw [scaledFrozen_step, ih]
    have ht : tag right (s + d * a) (s + d * c) = s + d * tag right a c := by
      cases right <;> rfl
    have he : (s + d * c) - (s + d * a) = d * (c - a) := by ring
    conv_rhs => unfold Partition.affine Partition.frozen
    change _ = ((tail.affine s d hd).frozen right).comp
      (semigroup (tag right (s + d * a) (s + d * c))
        (Real.toNNReal ((s + d * c) - (s + d * a))))
    rw [ht, he]

noncomputable def family (right : Bool) (p : Partition 0 1) (z : TimeTriangle) :
    Hilbert →L[ℝ] Hilbert :=
  scaledFrozen right p z.1.2 (z.1.1 - z.1.2)

lemma family_diagonal (right : Bool) (p : Partition 0 1) (s : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    family right p ⟨(s, s), ⟨hs, hs, le_rfl⟩⟩ = ContinuousLinearMap.id ℝ Hilbert := by
  exact (by change scaledFrozen right p s (s - s) = _; rw [sub_self, scaledFrozen_zero])

theorem tendsto_family_off_diagonal (right : Bool)
    {S : Type*} [Preorder S] [Nonempty S] [IsDirectedOrder S]
    {normalize : S → Partition 0 1} (hS : IsCofinal S normalize)
    (z : TimeTriangle) (hz : z.1.2 < z.1.1) :
    Tendsto (fun i => family right (normalize i) z) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℝ, Real.exp (-M) < ε := by
    refine ⟨1 - Real.log ε, ?_⟩
    calc
      _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε
  obtain ⟨δ, hδ, hmesh⟩ := Partition.exists_mesh_for_rate_bound right hz M
  have hd := sub_pos.mpr hz
  obtain ⟨p, hp⟩ := Partition.exists_edge_smallMesh (by norm_num : (0 : ℝ) < 1)
    (div_pos hδ hd)
  obtain ⟨i, hi⟩ := hS p
  apply eventually_atTop.mpr
  refine ⟨i, fun j hj => ?_⟩
  have hp' := Partition.smallMesh_mono hp (hi j hj)
  have ha := Partition.affine_smallMesh (s := z.1.2) hd hp'
  have he : (z.1.1 - z.1.2) * (δ / (z.1.1 - z.1.2)) = δ := by
    field_simp [hd.ne']
  rw [he] at ha
  have hleft : z.1.2 + (z.1.1 - z.1.2) * 0 = z.1.2 := by ring
  have hright : z.1.2 + (z.1.1 - z.1.2) * 1 = z.1.1 := by ring
  have normbound {a b : ℝ} (h₁ : a = z.1.2) (h₂ : b = z.1.1)
      (p : Partition a b) (hm : p.SmallMesh δ) : ‖p.frozen right‖ ≤ Real.exp (-M) := by
    subst a
    subst b
    exact p.norm_frozen_le_of_rate_bound right M (hmesh p hm)
  rw [dist_zero_right, family, scaledFrozen_eq_frozen_affine right _ _ _ hd]
  exact (normbound hleft hright _ ha).trans_lt hM

/-- Each frozen product acts continuously in the two endpoint variables. -/
theorem continuous_family_orbit (right : Bool) (p : Partition 0 1) (f : Hilbert) :
    Continuous fun z : TimeTriangle => family right p z f := by
  have cont {a b : ℝ} (q : Partition a b) (g : TimeTriangle → Hilbert)
      (hg : Continuous g) :
      Continuous fun z : TimeTriangle =>
        scaledFrozen right q z.1.2 (z.1.1 - z.1.2) (g z) := by
    induction q generalizing g with
    | point => exact hg
    | @step a c b h tail ih =>
      simp only [scaledFrozen_step, ContinuousLinearMap.comp_apply]
      apply ih
      apply continuous_semigroup_apply
      · fun_prop
      · exact continuous_real_toNNReal.comp (by fun_prop)
      · exact hg
  exact cont p (fun _ => f) continuous_const


/-- Compact-open strong convergence on the time triangle. -/
def CompactOpenStrongConverges {S : Type*} [Preorder S]
    (F : S → TimeTriangle → Hilbert →L[ℝ] Hilbert)
    (G : TimeTriangle → Hilbert →L[ℝ] Hilbert) : Prop :=
  ∀ (f : Hilbert) (K : Set TimeTriangle), IsCompact K →
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ z ∈ K, ‖F i z f - G z f‖ < ε

def diagPath (u : Set.Icc (0 : ℝ) 1) : TimeTriangle :=
  ⟨(u, 0), ⟨by simp, u.2, u.2.1⟩⟩

lemma continuous_diagPath : Continuous diagPath := by
  exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _

noncomputable def unitVector : Hilbert := Lp.const 2 volume (1 : ℝ)

lemma norm_unitVector : ‖unitVector‖ = 1 := by
  unfold unitVector
  rw [Lp.norm_const' _ _ _ two_ne_zero ENNReal.ofNat_ne_top, measureReal_def,
    AddCircle.measure_univ]
  simp

lemma exists_positive_frozen_norm_gt_half (right : Bool) (p : Partition 0 1) :
    ∃ u : Set.Icc (0 : ℝ) 1, 0 < u.1 ∧ 1 / 2 < ‖family right p (diagPath u) unitVector‖ := by
  let u₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have hc : Continuous (fun u => ‖family right p (diagPath u) unitVector‖) :=
    ((continuous_family_orbit right p unitVector).comp continuous_diagPath).norm
  have hval : ‖family right p (diagPath u₀) unitVector‖ = 1 := by
    have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
    rw [show diagPath u₀ = ⟨(0, 0), ⟨hzero, hzero, le_rfl⟩⟩ from rfl,
      family_diagonal right p 0 hzero, ContinuousLinearMap.id_apply, norm_unitVector]
  have ht := Metric.continuousAt_iff.mp (hc.continuousAt (x := u₀))
  obtain ⟨δ, hδ, hmod⟩ := ht (1 / 2) (by norm_num)
  let u : Set.Icc (0 : ℝ) 1 := ⟨min (δ / 2) (1 / 2), ⟨by positivity, by
    exact (min_le_right _ _).trans (by norm_num)⟩⟩
  have hu : 0 < u.1 := lt_min (by linarith) (by norm_num)
  have hd : dist u u₀ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |u.1 - 0| < δ
    rw [sub_zero, abs_of_pos hu]
    exact (min_le_left _ _).trans_lt (by linarith)
  have he := hmod hd
  rw [hval, Real.dist_eq] at he
  exact ⟨u, hu, by linarith [(abs_lt.mp he).1]⟩

theorem no_compact_open_strong_limit (right : Bool)
    {S : Type*} [Preorder S] [Nonempty S] [IsDirectedOrder S]
    {normalize : S → Partition 0 1} (hS : IsCofinal S normalize) :
    ¬ ∃ G, CompactOpenStrongConverges (fun i => family right (normalize i)) G := by
  rintro ⟨G, hG⟩
  have compactPath : IsCompact (Set.range diagPath) := isCompact_range continuous_diagPath
  have upperAtPositive (u : Set.Icc (0 : ℝ) 1) (hu : 0 < u.1) : G (diagPath u) unitVector = 0 := by
    have h₁ : Tendsto (fun i => family right (normalize i) (diagPath u) unitVector)
        atTop (𝓝 (G (diagPath u) unitVector)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hG unitVector (Set.range diagPath) compactPath ε hε] with i hi
      rw [dist_eq_norm]
      exact hi _ ⟨u, rfl⟩
    have h₂ := ((ContinuousLinearMap.apply ℝ Hilbert unitVector).continuous.tendsto
      (0 : Hilbert →L[ℝ] Hilbert)).comp
        (tendsto_family_off_diagonal right hS (diagPath u) hu)
    have h₂' : Tendsto (fun i => family right (normalize i) (diagPath u) unitVector)
        atTop (𝓝 0) := by simpa [Function.comp_def] using h₂
    exact tendsto_nhds_unique h₁ h₂'
  obtain ⟨i, hi⟩ := (hG unitVector (Set.range diagPath) compactPath (1 / 2) (by norm_num)).exists
  obtain ⟨u, hpos, hlarge⟩ := exists_positive_frozen_norm_gt_half right (normalize i)
  have hsmall := hi (diagPath u) ⟨u, rfl⟩
  rw [upperAtPositive u hpos, sub_zero] at hsmall
  exact (not_lt_of_ge hlarge.le) hsmall


/-- Negative answer to the evolution problem for the source's self-similar systems. -/
theorem no_limit_for_selfSimilar (right : Bool) {system : Set (Partition 0 1)}
    (h : SelfSimilar system) :
    ¬ ∃ G, CompactOpenStrongConverges (fun i : system => family right i.1) G := by
  let : Nonempty system := h.1.to_subtype
  let : IsDirectedOrder system := h.directed
  exact no_compact_open_strong_limit right h.cofinal

end FrozenSemigroupProducts
