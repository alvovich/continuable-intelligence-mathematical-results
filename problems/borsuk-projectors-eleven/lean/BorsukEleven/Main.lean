import BorsukEleven.Statement

/-!
# The eleven cells

For `u = (t, x₁, x₂, x₃)` compare `1.9 |t|`, `|t| + 1.6 max |x_i|` and `|x₁| + |x₂| + |x₃|`. The
largest of the three forms, together with the coordinate and the signs that realise it, puts the
line of `u` into one of `1 + 6 + 4` cells, and two lines of one cell are never orthogonal.
-/

set_option autoImplicit false

namespace BorsukEleven

open Finset
open scoped InnerProductSpace

/-! ### Distances of projectors -/

theorem norm_sq_eq (u : Vector4) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

theorem inner_eq (u v : Vector4) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [mul_comm]

theorem projector_apply (u : Vector4) (i j : Fin 4) : projector u (i, j) = u i * u j := rfl

theorem projector_neg (u : Vector4) : projector (-u) = projector u := by
  ext ⟨i, j⟩
  simp [projector_apply]

theorem dist_projector_sq (u v : Vector4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (projector u) (projector v) ^ 2 = 2 - 2 * ⟪u, v⟫_ℝ ^ 2 := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by rw [← norm_sq_eq, hu]; norm_num
  have h2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by rw [← norm_sq_eq, hv]; norm_num
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [PiLp.sub_apply, projector_apply, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, inner_eq]
  have e : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) ^ 2 +
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2 = 2 := by rw [h1, h2]; norm_num
  linear_combination e

theorem continuous_projector : Continuous projector := by
  unfold projector
  fun_prop

theorem isCompact_unitSphere : IsCompact {u : Vector4 | ‖u‖ = 1} := by
  have : {u : Vector4 | ‖u‖ = 1} = Metric.sphere 0 1 := by
    ext u; simp
  rw [this]
  exact isCompact_sphere _ _

theorem isCompact_projectorSet : IsCompact projectorSet :=
  isCompact_unitSphere.image continuous_projector

theorem dist_le (u v : Vector4) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (projector u) (projector v) ≤ √2 := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_projector_sq u v hu hv]
  nlinarith [sq_nonneg ⟪u, v⟫_ℝ]

theorem diam_projectorSet : Metric.diam projectorSet = √2 := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact dist_le u v hu hv
  · set a : Vector4 := EuclideanSpace.single 0 1 with ha
    set b : Vector4 := EuclideanSpace.single 1 1 with hb
    have hna : ‖a‖ = 1 := by simp [ha]
    have hnb : ‖b‖ = 1 := by simp [hb]
    have hab : ⟪a, b⟫_ℝ = 0 := by
      rw [inner_eq]; simp [ha, hb]
    have hd : dist (projector a) (projector b) = √2 := by
      have h := dist_projector_sq a b hna hnb
      rw [hab] at h
      have h2 : dist (projector a) (projector b) ^ 2 = 2 := by rw [h]; norm_num
      rw [← h2, Real.sqrt_sq dist_nonneg]
    rw [← hd]
    exact Metric.dist_le_diam_of_mem isCompact_projectorSet.isBounded ⟨a, hna, rfl⟩ ⟨b, hnb, rfl⟩

/-- A compact set of unit vectors without orthogonal pairs gives a set of smaller diameter. -/
theorem diam_image_lt (S : Set Vector4) (hS : IsCompact S) (hunit : ∀ u ∈ S, ‖u‖ = 1)
    (hpos : ∀ u ∈ S, ∀ v ∈ S, 0 < ⟪u, v⟫_ℝ) : Metric.diam (projector '' S) < √2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hcomp : IsCompact (S ×ˢ S) := hS.prod hS
    have hcont : ContinuousOn (fun p : Vector4 × Vector4 => ⟪p.1, p.2⟫_ℝ) (S ×ˢ S) := by
      fun_prop
    obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn (hne.prod hne) hcont
    set c := ⟪p.1, p.2⟫_ℝ with hc
    have hc0 : 0 < c := hpos _ hp.1 _ hp.2
    have hbound : ∀ u ∈ S, ∀ v ∈ S, dist (projector u) (projector v) ≤ √(2 - 2 * c ^ 2) := by
      intro u hu v hv
      refine Real.le_sqrt_of_sq_le ?_
      rw [dist_projector_sq u v (hunit u hu) (hunit v hv)]
      have h1 : c ≤ ⟪u, v⟫_ℝ := hmin (Set.mk_mem_prod hu hv)
      nlinarith
    calc Metric.diam (projector '' S) ≤ √(2 - 2 * c ^ 2) := by
          refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
          rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
          exact hbound u hu v hv
      _ < √2 := by
          refine Real.sqrt_lt_sqrt ?_ (by nlinarith)
          have := hbound p.1 hp.1 p.1 hp.1
          have h2 : c ≤ 1 := by
            have h3 := real_inner_le_norm p.1 p.2
            rw [hunit _ hp.1, hunit _ hp.2] at h3
            linarith
          nlinarith

/-! ### The three inequalities -/

/-- The polar cell. -/
theorem polar_pos {t x y z t' x' y' z' : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (hx : |x| ≤ 9 / 16 * t) (hy : |y| ≤ 9 / 16 * t) (hz : |z| ≤ 9 / 16 * t)
    (hx' : |x'| ≤ 9 / 16 * t') (hy' : |y'| ≤ 9 / 16 * t') (hz' : |z'| ≤ 9 / 16 * t') :
    0 < t * t' + x * x' + y * y' + z * z' := by
  have key : ∀ a a' : ℝ, |a| ≤ 9 / 16 * t → |a'| ≤ 9 / 16 * t' →
      -(81 / 256 * (t * t')) ≤ a * a' := by
    intro a a' h h'
    have h1 : |a * a'| ≤ (9 / 16 * t) * (9 / 16 * t') := by
      rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (by positivity)
    have h2 := (abs_le.1 h1).1
    linarith
  have h1 := key x x' hx hx'
  have h2 := key y y' hy hy'
  have h3 := key z z' hz hz'
  have h4 : 0 < t * t' := mul_pos ht ht'
  linarith

/-- The six cells around the pole. -/
theorem side_pos {t p a b t' q c d : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hp : 0 < p) (hq : 0 < q)
    (ha : |a| ≤ p) (hb : |b| ≤ p) (hc : |c| ≤ q) (hd : |d| ≤ q)
    (h : |a| + |b| ≤ t + 3 / 5 * p) (h' : |c| + |d| ≤ t' + 3 / 5 * q) :
    0 < t * t' + p * q + a * c + b * d := by
  have hpq : 0 < p * q := mul_pos hp hq
  have hac : -(|a| * |c|) ≤ a * c := by rw [← abs_mul]; exact neg_abs_le _
  have hbd : -(|b| * |d|) ≤ b * d := by rw [← abs_mul]; exact neg_abs_le _
  set A := |a| with hA
  set B := |b| with hB
  set C := |c| with hC
  set D := |d| with hD
  have hA0 : 0 ≤ A := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have hC0 : 0 ≤ C := abs_nonneg _
  have hD0 : 0 ≤ D := abs_nonneg _
  have htt : 0 ≤ t * t' := mul_nonneg ht ht'
  have main : A * C + B * D < t * t' + p * q := by
    rcases le_or_gt (A + B) (3 / 5 * p) with h1 | h1
    · have e1 : A * C ≤ A * q := by gcongr
      have e2 : B * D ≤ B * q := by gcongr
      have e3 : (A + B) * q ≤ 3 / 5 * p * q := by gcongr
      nlinarith
    · rcases le_or_gt (C + D) (3 / 5 * q) with h2 | h2
      · have e1 : A * C ≤ p * C := by gcongr
        have e2 : B * D ≤ p * D := by gcongr
        have e3 : p * (C + D) ≤ p * (3 / 5 * q) := by gcongr
        nlinarith
      · have e1 : (A + B - 3 / 5 * p) * (C + D - 3 / 5 * q) ≤ t * t' := by
          apply mul_le_mul <;> linarith
        have e2 : 0 ≤ (p - A) * (q - D) := mul_nonneg (by linarith) (by linarith)
        have e3 : 0 ≤ A * D := mul_nonneg hA0 hD0
        have e4 : 0 ≤ (p - B) * (q - C) := mul_nonneg (by linarith) (by linarith)
        have e5 : 0 ≤ B * C := mul_nonneg hB0 hC0
        nlinarith
  linarith

/-- The four equatorial cells. -/
theorem corner_pos {t x y z t' x' y' z' : ℝ}
    (hx : |t| + 8 / 5 * x ≤ x + y + z) (hy : |t| + 8 / 5 * y ≤ x + y + z)
    (hz : |t| + 8 / 5 * z ≤ x + y + z)
    (hx' : |t'| + 8 / 5 * x' ≤ x' + y' + z') (hy' : |t'| + 8 / 5 * y' ≤ x' + y' + z')
    (hz' : |t'| + 8 / 5 * z' ≤ x' + y' + z') (hX : 0 < x + y + z) (hX' : 0 < x' + y' + z') :
    0 < t * t' + x * x' + y * y' + z * z' := by
  have htt : -(|t| * |t'|) ≤ t * t' := by rw [← abs_mul]; exact neg_abs_le _
  set s := |t| with hs
  set s' := |t'| with hs'
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs0' : 0 ≤ s' := abs_nonneg _
  set X := x + y + z with hXd
  set X' := x' + y' + z' with hXd'
  have e1 : 0 ≤ (X - s - 8 / 5 * x) * (X' - s' - 8 / 5 * x') :=
    mul_nonneg (by linarith) (by linarith)
  have e2 : 0 ≤ (X - s - 8 / 5 * y) * (X' - s' - 8 / 5 * y') :=
    mul_nonneg (by linarith) (by linarith)
  have e3 : 0 ≤ (X - s - 8 / 5 * z) * (X' - s' - 8 / 5 * z') :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 15 / 7 * s ≤ X := by linarith
  have h3' : 15 / 7 * s' ≤ X' := by linarith
  have f1 : 15 / 7 * s * s' ≤ X * s' := by gcongr
  have f2 : s * (15 / 7 * s') ≤ s * X' := by gcongr
  have f3 : 0 < X * X' := mul_pos hX hX'
  have f4 : 0 ≤ s * s' := mul_nonneg hs0 hs0'
  have sum : (X - s - 8 / 5 * x) * (X' - s' - 8 / 5 * x') +
      (X - s - 8 / 5 * y) * (X' - s' - 8 / 5 * y') + (X - s - 8 / 5 * z) * (X' - s' - 8 / 5 * z') =
      3 * ((X - s) * (X' - s')) - 8 / 5 * X * (X' - s') - 8 / 5 * X' * (X - s) +
        64 / 25 * (x * x' + y * y' + z * z') := by
    rw [hXd, hXd']; ring
  nlinarith

/-! ### The cells -/

/-- The names of the cells: the pole, the six cells around it, the four equatorial cells. -/
abbrev Cell : Type := Unit ⊕ (Fin 3 × Bool) ⊕ (Bool × Bool)

theorem card_cell : Fintype.card Cell = 11 := by
  simp [Cell]

/-- The sign of a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- The spatial coordinates of a vector. -/
def coord (u : Vector4) : Fin 3 → ℝ := ![u 1, u 2, u 3]

theorem sgn_mul_le_abs (b : Bool) (a : ℝ) : sgn b * a ≤ |a| := by
  cases b
  · simpa [sgn] using neg_le_abs a
  · simpa [sgn] using le_abs_self a

theorem exists_sgn (a : ℝ) : ∃ b, sgn b * a = |a| := by
  rcases le_total 0 a with h | h
  · exact ⟨true, by rw [abs_of_nonneg h]; simp [sgn]⟩
  · exact ⟨false, by rw [abs_of_nonpos h]; simp [sgn]⟩

/-- The closed set of unit vectors of a cell. -/
def cellSet : Cell → Set Vector4
  | .inl _ => {u | ‖u‖ = 1 ∧ 0 ≤ u 0 ∧ |u 1| ≤ 9 / 16 * u 0 ∧ |u 2| ≤ 9 / 16 * u 0 ∧
      |u 3| ≤ 9 / 16 * u 0}
  | .inr (.inl (i, b)) => {u | ‖u‖ = 1 ∧ 0 ≤ u 0 ∧ (∀ j, |coord u j| ≤ sgn b * coord u i) ∧
      |u 1| + |u 2| + |u 3| ≤ u 0 + 8 / 5 * (sgn b * coord u i) ∧
      9 / 10 * u 0 ≤ 8 / 5 * (sgn b * coord u i)}
  | .inr (.inr (b, c)) => {u | ‖u‖ = 1 ∧
      |u 0| + 8 / 5 * u 1 ≤ u 1 + sgn b * u 2 + sgn c * u 3 ∧
      |u 0| + 8 / 5 * (sgn b * u 2) ≤ u 1 + sgn b * u 2 + sgn c * u 3 ∧
      |u 0| + 8 / 5 * (sgn c * u 3) ≤ u 1 + sgn b * u 2 + sgn c * u 3 ∧
      0 ≤ u 1 ∧ 0 ≤ sgn b * u 2 ∧ 0 ≤ sgn c * u 3}

theorem continuous_coord (j : Fin 3) : Continuous fun u : Vector4 => coord u j := by
  fin_cases j
  · change Continuous fun u : Vector4 => u 1
    fun_prop
  · change Continuous fun u : Vector4 => u 2
    fun_prop
  · change Continuous fun u : Vector4 => u 3
    fun_prop

theorem isClosed_cellSet (c : Cell) : IsClosed (cellSet c) := by
  have hn : IsClosed {u : Vector4 | ‖u‖ = 1} := isClosed_eq continuous_norm continuous_const
  rcases c with _ | ⟨i, b⟩ | ⟨b, c⟩
  · change IsClosed ({u : Vector4 | ‖u‖ = 1} ∩ ({u | 0 ≤ u 0} ∩ ({u | |u 1| ≤ 9 / 16 * u 0} ∩
      ({u | |u 2| ≤ 9 / 16 * u 0} ∩ {u | |u 3| ≤ 9 / 16 * u 0}))))
    refine hn.inter (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))) <;>
      exact isClosed_le (by fun_prop) (by fun_prop)
  · have hc := continuous_coord i
    change IsClosed ({u : Vector4 | ‖u‖ = 1} ∩ ({u | 0 ≤ u 0} ∩
      ({u | ∀ j, |coord u j| ≤ sgn b * coord u i} ∩
      ({u | |u 1| + |u 2| + |u 3| ≤ u 0 + 8 / 5 * (sgn b * coord u i)} ∩
      {u | 9 / 10 * u 0 ≤ 8 / 5 * (sgn b * coord u i)}))))
    refine hn.inter (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · have : {u : Vector4 | ∀ j, |coord u j| ≤ sgn b * coord u i} =
          ⋂ j, {u : Vector4 | |coord u j| ≤ sgn b * coord u i} := by
        ext u; simp
      rw [this]
      exact isClosed_iInter fun j =>
        isClosed_le ((continuous_coord j).abs) (continuous_const.mul hc)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  · change IsClosed ({u : Vector4 | ‖u‖ = 1} ∩
      ({u | |u 0| + 8 / 5 * u 1 ≤ u 1 + sgn b * u 2 + sgn c * u 3} ∩
      ({u | |u 0| + 8 / 5 * (sgn b * u 2) ≤ u 1 + sgn b * u 2 + sgn c * u 3} ∩
      ({u | |u 0| + 8 / 5 * (sgn c * u 3) ≤ u 1 + sgn b * u 2 + sgn c * u 3} ∩
      ({u | 0 ≤ u 1} ∩ ({u | 0 ≤ sgn b * u 2} ∩ {u | 0 ≤ sgn c * u 3}))))))
    refine hn.inter (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))) <;>
      exact isClosed_le (by fun_prop) (by fun_prop)

theorem norm_of_mem {c : Cell} {u : Vector4} (hu : u ∈ cellSet c) : ‖u‖ = 1 := by
  rcases c with _ | ⟨i, b⟩ | ⟨b, c⟩ <;> exact hu.1

theorem isCompact_cellSet (c : Cell) : IsCompact (cellSet c) :=
  isCompact_unitSphere.of_isClosed_subset (isClosed_cellSet c) fun _ hu => norm_of_mem hu

theorem sum_sq_of_norm {u : Vector4} (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
  rw [← norm_sq_eq, hu]; norm_num

/-- Lines of one cell are never orthogonal. -/
theorem inner_pos_of_mem (c : Cell) : ∀ u ∈ cellSet c, ∀ v ∈ cellSet c, 0 < ⟪u, v⟫_ℝ := by
  rcases c with _ | ⟨i, b⟩ | ⟨b, c⟩
  · have hpos : ∀ u : Vector4, u ∈ cellSet (.inl ()) → 0 < u 0 := by
      rintro u ⟨hn, h0, h1, h2, h3⟩
      rcases h0.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h, mul_zero] at h1 h2 h3
        have e1 := abs_nonpos_iff.1 h1
        have e2 := abs_nonpos_iff.1 h2
        have e3 := abs_nonpos_iff.1 h3
        have := sum_sq_of_norm hn
        rw [e1, e2, e3, ← h] at this
        norm_num at this
    intro u hu v hv
    rw [inner_eq]
    exact polar_pos (hpos u hu) (hpos v hv) hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2 hv.2.2.1 hv.2.2.2.1
      hv.2.2.2.2
  · have hpos : ∀ u : Vector4, u ∈ cellSet (.inr (.inl (i, b))) → 0 < sgn b * coord u i := by
      rintro u ⟨hn, h0, h1, _, h3⟩
      have hp : 0 ≤ sgn b * coord u i := (abs_nonneg _).trans (h1 i)
      rcases hp.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h] at h1 h3
        have e0 : u 0 = 0 := by linarith
        have e1 : u 1 = 0 := abs_nonpos_iff.1 (h1 0)
        have e2 : u 2 = 0 := abs_nonpos_iff.1 (h1 1)
        have e3 : u 3 = 0 := abs_nonpos_iff.1 (h1 2)
        have := sum_sq_of_norm hn
        rw [e0, e1, e2, e3] at this
        norm_num at this
    intro u hu v hv
    have hp := hpos u hu
    have hq := hpos v hv
    obtain ⟨_, h0, h1, h2, _⟩ := hu
    obtain ⟨_, h0', h1', h2', _⟩ := hv
    rw [inner_eq]
    have hb := sgn_mul_self b
    have a0 := h1 0
    have a1 := h1 1
    have a2 := h1 2
    have b0 := h1' 0
    have b1 := h1' 1
    have b2 := h1' 2
    fin_cases i
    · simp only [coord, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
      have ha : |u 1| = sgn b * u 1 := le_antisymm a0 (sgn_mul_le_abs b _)
      have ha' : |v 1| = sgn b * v 1 := le_antisymm b0 (sgn_mul_le_abs b _)
      have := side_pos h0 h0' hp hq a1 a2 b1 b2 (by linarith) (by linarith)
      have e : sgn b * u 1 * (sgn b * v 1) = u 1 * v 1 := by
        calc sgn b * u 1 * (sgn b * v 1) = (sgn b * sgn b) * (u 1 * v 1) := by ring
          _ = _ := by rw [hb, one_mul]
      linarith
    · simp only [coord, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
      have ha : |u 2| = sgn b * u 2 := le_antisymm a1 (sgn_mul_le_abs b _)
      have ha' : |v 2| = sgn b * v 2 := le_antisymm b1 (sgn_mul_le_abs b _)
      have := side_pos h0 h0' hp hq a0 a2 b0 b2 (by linarith) (by linarith)
      have e : sgn b * u 2 * (sgn b * v 2) = u 2 * v 2 := by
        calc sgn b * u 2 * (sgn b * v 2) = (sgn b * sgn b) * (u 2 * v 2) := by ring
          _ = _ := by rw [hb, one_mul]
      linarith
    · simp only [coord, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
      have ha : |u 3| = sgn b * u 3 := le_antisymm a2 (sgn_mul_le_abs b _)
      have ha' : |v 3| = sgn b * v 3 := le_antisymm b2 (sgn_mul_le_abs b _)
      have := side_pos h0 h0' hp hq a0 a1 b0 b1 (by linarith) (by linarith)
      have e : sgn b * u 3 * (sgn b * v 3) = u 3 * v 3 := by
        calc sgn b * u 3 * (sgn b * v 3) = (sgn b * sgn b) * (u 3 * v 3) := by ring
          _ = _ := by rw [hb, one_mul]
      linarith
  · have hpos : ∀ u : Vector4, u ∈ cellSet (.inr (.inr (b, c))) →
        0 < u 1 + sgn b * u 2 + sgn c * u 3 := by
      rintro u ⟨hn, h1, _, _, p1, p2, p3⟩
      have hp : 0 ≤ u 1 + sgn b * u 2 + sgn c * u 3 := by linarith
      rcases hp.lt_or_eq with h | h
      · exact h
      · exfalso
        have e1 : u 1 = 0 := by linarith
        have e2 : sgn b * u 2 = 0 := by linarith
        have e3 : sgn c * u 3 = 0 := by linarith
        have e0 : |u 0| ≤ 0 := by rw [← h, e1] at h1; linarith
        have f0 := abs_nonpos_iff.1 e0
        have f2 : u 2 = 0 := by
          have : sgn b * (sgn b * u 2) = 0 := by rw [e2, mul_zero]
          rwa [← mul_assoc, sgn_mul_self, one_mul] at this
        have f3 : u 3 = 0 := by
          have : sgn c * (sgn c * u 3) = 0 := by rw [e3, mul_zero]
          rwa [← mul_assoc, sgn_mul_self, one_mul] at this
        have := sum_sq_of_norm hn
        rw [f0, e1, f2, f3] at this
        norm_num at this
    intro u hu v hv
    have hp := hpos u hu
    have hq := hpos v hv
    obtain ⟨_, h1, h2, h3, _⟩ := hu
    obtain ⟨_, h1', h2', h3', _⟩ := hv
    rw [inner_eq]
    have := corner_pos h1 h2 h3 h1' h2' h3' hp hq
    have e2 : sgn b * u 2 * (sgn b * v 2) = u 2 * v 2 := by
      calc sgn b * u 2 * (sgn b * v 2) = (sgn b * sgn b) * (u 2 * v 2) := by ring
        _ = _ := by rw [sgn_mul_self, one_mul]
    have e3 : sgn c * u 3 * (sgn c * v 3) = u 3 * v 3 := by
      calc sgn c * u 3 * (sgn c * v 3) = (sgn c * sgn c) * (u 3 * v 3) := by ring
        _ = _ := by rw [sgn_mul_self, one_mul]
    linarith

/-! ### The cells cover -/

/-- A vector with `t ≥ 0` for which the third form is not the largest lies in a polar cell. -/
theorem exists_mem_of_nonneg (u : Vector4) (hu : ‖u‖ = 1) (h0 : 0 ≤ u 0) (i : Fin 3)
    (hmax : ∀ j, |coord u j| ≤ |coord u i|)
    (h : |u 1| + |u 2| + |u 3| ≤ max (19 / 10 * u 0) (u 0 + 8 / 5 * |coord u i|)) :
    ∃ c, u ∈ cellSet c := by
  obtain ⟨b, hb⟩ := exists_sgn (coord u i)
  rcases le_total (8 / 5 * |coord u i|) (9 / 10 * u 0) with h1 | h1
  · have k : ∀ j, |coord u j| ≤ 9 / 16 * u 0 := fun j => by have := hmax j; linarith
    exact ⟨.inl (), hu, h0, k 0, k 1, k 2⟩
  · have h2 : max (19 / 10 * u 0) (u 0 + 8 / 5 * |coord u i|) = u 0 + 8 / 5 * |coord u i| :=
      max_eq_right (by linarith)
    rw [h2] at h
    refine ⟨.inr (.inl (i, b)), hu, h0, ?_, ?_, ?_⟩
    · rw [hb]; exact hmax
    · rw [hb]; exact h
    · rw [hb]; exact h1

theorem neg_apply (u : Vector4) (i : Fin 4) : (-u) i = -u i := rfl

/-- Every unit vector lies in a cell up to sign. -/
theorem exists_mem (u : Vector4) (hu : ‖u‖ = 1) : ∃ c, u ∈ cellSet c ∨ -u ∈ cellSet c := by
  obtain ⟨i, hmax⟩ : ∃ i, ∀ j, |coord u j| ≤ |coord u i| := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => |coord u j|) univ_nonempty
    exact ⟨i, fun j => hi j (mem_univ j)⟩
  have hcoord : ∀ j, coord (-u) j = -coord u j := by
    intro j; fin_cases j <;> rfl
  rcases le_or_gt (|u 1| + |u 2| + |u 3|)
    (max (19 / 10 * |u 0|) (|u 0| + 8 / 5 * |coord u i|)) with h | h
  · rcases le_total 0 (u 0) with h0 | h0
    · rw [abs_of_nonneg h0] at h
      obtain ⟨c, hc⟩ := exists_mem_of_nonneg u hu h0 i hmax h
      exact ⟨c, Or.inl hc⟩
    · rw [abs_of_nonpos h0] at h
      obtain ⟨c, hc⟩ := exists_mem_of_nonneg (-u) (by rw [norm_neg, hu])
        (by rw [neg_apply]; linarith) i
        (fun j => by rw [hcoord, hcoord, abs_neg, abs_neg]; exact hmax j)
        (by
          rw [neg_apply, neg_apply, neg_apply, neg_apply, hcoord, abs_neg, abs_neg, abs_neg,
            abs_neg]
          exact h)
      exact ⟨c, Or.inr hc⟩
  · have h1 := (max_lt_iff.1 h).2
    have k : ∀ j, |u 0| + 8 / 5 * |coord u j| ≤ |u 1| + |u 2| + |u 3| := fun j => by
      have := hmax j; linarith
    have k0 : |u 0| + 8 / 5 * |u 1| ≤ |u 1| + |u 2| + |u 3| := k 0
    have k1 : |u 0| + 8 / 5 * |u 2| ≤ |u 1| + |u 2| + |u 3| := k 1
    have k2 : |u 0| + 8 / 5 * |u 3| ≤ |u 1| + |u 2| + |u 3| := k 2
    rcases le_total 0 (u 1) with p | p
    · obtain ⟨b, hb⟩ := exists_sgn (u 2)
      obtain ⟨c, hc⟩ := exists_sgn (u 3)
      rw [abs_of_nonneg p] at k0 k1 k2
      refine ⟨.inr (.inr (b, c)), Or.inl ⟨hu, ?_, ?_, ?_, p, ?_, ?_⟩⟩
      · rw [hb, hc]; exact k0
      · rw [hb, hc]; exact k1
      · rw [hb, hc]; exact k2
      · rw [hb]; exact abs_nonneg _
      · rw [hc]; exact abs_nonneg _
    · obtain ⟨b, hb⟩ := exists_sgn (-u 2)
      obtain ⟨c, hc⟩ := exists_sgn (-u 3)
      rw [abs_neg] at hb hc
      rw [abs_of_nonpos p] at k0 k1 k2
      refine ⟨.inr (.inr (b, c)), Or.inr ⟨by rw [norm_neg, hu], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [neg_apply, neg_apply, neg_apply, neg_apply, abs_neg, hb, hc]; exact k0
      · rw [neg_apply, neg_apply, neg_apply, neg_apply, abs_neg, hb, hc]; exact k1
      · rw [neg_apply, neg_apply, neg_apply, neg_apply, abs_neg, hb, hc]; exact k2
      · rw [neg_apply]; linarith
      · rw [neg_apply, hb]; exact abs_nonneg _
      · rw [neg_apply, hc]; exact abs_nonneg _

/-- The projector set is covered by the eleven cells. -/
theorem main : Statement := by
  refine ⟨diam_projectorSet, ?_⟩
  set e : Cell ≃ Fin 11 := Fintype.equivFinOfCardEq card_cell with he
  refine ⟨fun i => projector '' cellSet (e.symm i), fun i => ?_, ?_, fun i => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, norm_of_mem hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨c, hc⟩ := exists_mem u hu
    rw [Set.mem_iUnion]
    refine ⟨e c, ?_⟩
    rw [Equiv.symm_apply_apply]
    rcases hc with hc | hc
    · exact ⟨u, hc, rfl⟩
    · exact ⟨-u, hc, projector_neg u⟩
  · rw [diam_projectorSet]
    exact diam_image_lt _ (isCompact_cellSet _) (fun u hu => norm_of_mem hu) (inner_pos_of_mem _)

end BorsukEleven
