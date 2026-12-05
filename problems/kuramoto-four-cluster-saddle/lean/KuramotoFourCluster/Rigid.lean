import KuramotoFourCluster.Statement

set_option autoImplicit false

/-!
# The rigid energy of an exact four-cluster configuration
-/

namespace KuramotoFourCluster

open Real

/-! ## Two identities for four numbers with sum zero -/

/-- `a + b + c + d = 0` implies
`sin a + sin b + sin c + sin d = 4 sin((a+b)/2) sin((b+c)/2) sin((a+c)/2)`. -/
theorem sum_sin_four_of_sum_zero (a b c d : ℝ) (h : a + b + c + d = 0) :
    Real.sin a + Real.sin b + Real.sin c + Real.sin d =
      4 * Real.sin ((a + b) / 2) * Real.sin ((b + c) / 2) * Real.sin ((a + c) / 2) := by
  have key : ∀ x y z : ℝ, Real.sin (x + z - y) + Real.sin (x + y - z) + Real.sin (y + z - x) +
      Real.sin (-(x + y + z)) = 4 * Real.sin x * Real.sin y * Real.sin z := by
    intro x y z
    simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.sin_neg]
    ring
  have e := key ((a + b) / 2) ((b + c) / 2) ((a + c) / 2)
  have h1 : (a + b) / 2 + (a + c) / 2 - (b + c) / 2 = a := by ring
  have h2 : (a + b) / 2 + (b + c) / 2 - (a + c) / 2 = b := by ring
  have h3 : (b + c) / 2 + (a + c) / 2 - (a + b) / 2 = c := by ring
  have h4 : -((a + b) / 2 + (b + c) / 2 + (a + c) / 2) = d := by linarith
  rw [h1, h2, h3, h4] at e
  exact e

/-- `a + b + c + d = 0` implies `a³ + b³ + c³ + d³ = -3 (a+b)(b+c)(a+c)`. -/
theorem sum_cube_four_of_sum_zero (a b c d : ℝ) (h : a + b + c + d = 0) :
    a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = -3 * (a + b) * (b + c) * (a + c) := by
  have hd : d = -(a + b + c) := by linarith
  subst hd
  ring

/-! ## Sums over the four clusters -/

theorem sum_zmod4 (f : ZMod 4 → ℝ) : ∑ a, f a = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

variable {n : ℕ}

theorem pairCount_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4)
    (a b : ZMod 4) :
    (pairCount G B a b : ℝ) = ∑ u, ∑ v, if G.Adj u v ∧ B u = a ∧ B v = b then (1 : ℝ) else 0 := by
  rw [pairCount, Finset.card_filter, Nat.cast_sum, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem pairCount_symm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4)
    (a b : ZMod 4) : (pairCount G B a b : ℝ) = pairCount G B b a := by
  rw [pairCount_eq, pairCount_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm v u]
  exact if_congr (by tauto) rfl rfl

theorem pairCount_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4)
    (a b : ZMod 4) : (0 : ℝ) ≤ pairCount G B a b := Nat.cast_nonneg _

/-- A sum over ordered adjacent pairs of a function of the clusters is a sum over pairs of
clusters weighted by `pairCount`. -/
theorem sum_adj_fiber (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4)
    (g : ZMod 4 → ZMod 4 → ℝ) :
    ∑ u, ∑ v, G.adjMatrix ℝ u v * g (B u) (B v) =
      ∑ a, ∑ b, (pairCount G B a b : ℝ) * g a b := by
  have hpt : ∀ u v, G.adjMatrix ℝ u v * g (B u) (B v) =
      ∑ y : ZMod 4 × ZMod 4,
        (if G.Adj u v ∧ B u = y.1 ∧ B v = y.2 then (1 : ℝ) else 0) * g y.1 y.2 := by
    intro u v
    rw [Finset.sum_eq_single (B u, B v)]
    · by_cases h : G.Adj u v <;> simp [h]
    · intro y _ hy
      have : ¬ (G.Adj u v ∧ B u = y.1 ∧ B v = y.2) := fun ⟨_, h1, h2⟩ =>
        hy (Prod.ext h1.symm h2.symm)
      simp [this]
    · simp
  simp_rw [hpt]
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [pairCount_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]

/-! ## Values of the quarter turns -/

theorem val_one : ((1 : ZMod 4).val : ℝ) = 1 := by
  rw [show (1 : ZMod 4).val = 1 from rfl]; norm_num
theorem val_two : ((2 : ZMod 4).val : ℝ) = 2 := by
  rw [show (2 : ZMod 4).val = 2 from rfl]; norm_num
theorem val_three : ((3 : ZMod 4).val : ℝ) = 3 := by
  rw [show (3 : ZMod 4).val = 3 from rfl]; norm_num

theorem cos_quarter_zero : Real.cos (π * ((0 : ZMod 4).val : ℝ) / 2) = 1 := by simp
theorem cos_quarter_one : Real.cos (π * ((1 : ZMod 4).val : ℝ) / 2) = 0 := by
  rw [val_one]; simp
theorem cos_quarter_two : Real.cos (π * ((2 : ZMod 4).val : ℝ) / 2) = -1 := by
  rw [val_two]
  rw [show π * 2 / 2 = π by ring]; simp
theorem cos_quarter_three : Real.cos (π * ((3 : ZMod 4).val : ℝ) / 2) = 0 := by
  rw [val_three]
  rw [show π * 3 / 2 = π / 2 + π by ring, Real.cos_add_pi]; simp
theorem sin_quarter_zero : Real.sin (π * ((0 : ZMod 4).val : ℝ) / 2) = 0 := by simp
theorem sin_quarter_one : Real.sin (π * ((1 : ZMod 4).val : ℝ) / 2) = 1 := by
  rw [val_one]; simp
theorem sin_quarter_two : Real.sin (π * ((2 : ZMod 4).val : ℝ) / 2) = 0 := by
  rw [val_two]
  rw [show π * 2 / 2 = π by ring]; simp
theorem sin_quarter_three : Real.sin (π * ((3 : ZMod 4).val : ℝ) / 2) = -1 := by
  rw [val_three]
  rw [show π * 3 / 2 = π / 2 + π by ring, Real.sin_add_pi]; simp

/-- `cos(π j / 2)` on `B_j`. -/
noncomputable def cq (a : ZMod 4) : ℝ := Real.cos (π * (a.val : ℝ) / 2)

/-- `sin(π j / 2)` on `B_j`. -/
noncomputable def sq (a : ZMod 4) : ℝ := Real.sin (π * (a.val : ℝ) / 2)

theorem cos_diff (a b : ZMod 4) (x y : ℝ) :
    Real.cos ((π * (a.val : ℝ) / 2 + x) - (π * (b.val : ℝ) / 2 + y)) =
      (cq a * cq b + sq a * sq b) * Real.cos (x - y) -
        (sq a * cq b - cq a * sq b) * Real.sin (x - y) := by
  rw [show (π * (a.val : ℝ) / 2 + x) - (π * (b.val : ℝ) / 2 + y) =
      (π * (a.val : ℝ) / 2 - π * (b.val : ℝ) / 2) + (x - y) by ring,
    Real.cos_add, Real.cos_sub, Real.sin_sub]
  simp only [cq, sq]

theorem cos_diff0 (a b : ZMod 4) :
    Real.cos (π * (a.val : ℝ) / 2 - π * (b.val : ℝ) / 2) = cq a * cq b + sq a * sq b := by
  have := cos_diff a b 0 0
  simpa using this

theorem sin_diff0 (a b : ZMod 4) :
    Real.sin (π * (a.val : ℝ) / 2 - π * (b.val : ℝ) / 2) = sq a * cq b - cq a * sq b := by
  rw [Real.sin_sub]; simp only [cq, sq]

theorem cq_vals : cq 0 = 1 ∧ cq 1 = 0 ∧ cq 2 = -1 ∧ cq 3 = 0 :=
  ⟨cos_quarter_zero, cos_quarter_one, cos_quarter_two, cos_quarter_three⟩

theorem sq_vals : sq 0 = 0 ∧ sq 1 = 1 ∧ sq 2 = 0 ∧ sq 3 = -1 :=
  ⟨sin_quarter_zero, sin_quarter_one, sin_quarter_two, sin_quarter_three⟩

/-! ## The conditions of order one and two at a quarter-turn configuration -/

theorem quarterTurn_cos (B : Fin n → ZMod 4) (u v : Fin n) :
    Real.cos (quarterTurn B u - quarterTurn B v) = cq (B u) * cq (B v) + sq (B u) * sq (B v) :=
  cos_diff0 _ _

theorem quarterTurn_sin (B : Fin n → ZMod 4) (u v : Fin n) :
    Real.sin (quarterTurn B u - quarterTurn B v) = sq (B u) * cq (B v) - cq (B u) * sq (B v) :=
  sin_diff0 _ _

theorem equilibrium_balance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4)
    (h : IsEquilibrium G (quarterTurn B)) (a : ZMod 4) :
    ∑ b, (pairCount G B a b : ℝ) * (sq a * cq b - cq a * sq b) = 0 := by
  have hf := sum_adj_fiber G B (fun a' b => if a' = a then sq a' * cq b - cq a' * sq b else 0)
  have hL : ∀ u, ∑ v, G.adjMatrix ℝ u v *
      (if B u = a then sq (B u) * cq (B v) - cq (B u) * sq (B v) else 0) = 0 := by
    intro u
    by_cases hu : B u = a
    · simp only [if_pos hu]
      have := h u
      simpa only [quarterTurn_sin] using this
    · simp [if_neg hu]
  rw [Finset.sum_eq_zero fun u _ => hL u] at hf
  rw [hf]
  simp [mul_ite, Finset.sum_ite_eq']

theorem second_order_test (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4)
    (h : IsSecondOrder G (quarterTurn B)) (f : ZMod 4 → ℝ) :
    0 ≤ ∑ a, ∑ b, (pairCount G B a b : ℝ) * ((cq a * cq b + sq a * sq b) * (f a - f b) ^ 2) := by
  have := h (fun v => (f (B v) : ℂ))
  rw [← sum_adj_fiber]
  refine this.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, quarterTurn_cos]
  ring

theorem energy_rigid_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4)
    (s : ZMod 4 → ℝ) :
    energy G (rigid B s) = (1 / 2) * ∑ a, ∑ b, (pairCount G B a b : ℝ) *
      (1 - ((cq a * cq b + sq a * sq b) * Real.cos (s a - s b) -
        (sq a * cq b - cq a * sq b) * Real.sin (s a - s b))) := by
  rw [energy, ← sum_adj_fiber]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [rigid, quarterTurn]
  rw [cos_diff]

theorem sin_swap (x y : ℝ) : Real.sin (x - y) = -Real.sin (y - x) := by
  rw [← Real.sin_neg, neg_sub]

/-- Clause 1 of `Statement`. -/
theorem rigid_clause (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4)
    (h1 : IsEquilibrium G (quarterTurn B)) (h2 : IsSecondOrder G (quarterTurn B)) :
    (∀ a : ZMod 4, pairCount G B a (a + 2) = 0) ∧
      (∀ a : ZMod 4, pairCount G B a (a + 1) = pairCount G B 0 1) ∧
      ∀ s : ZMod 4 → ℝ, energy G (rigid B s) =
        4 * (pairCount G B 0 1 : ℝ) + 4 * (pairCount G B 0 1 : ℝ) *
          Real.sin (formA s / 2) * Real.sin (formC s / 2) * Real.sin (formD s / 2) := by
  obtain ⟨c0, c1, c2, c3⟩ := cq_vals
  obtain ⟨s0, s1, s2, s3⟩ := sq_vals
  have nn := pairCount_nonneg G B
  -- opposite clusters
  have tc := second_order_test G B h2 cq
  have ts := second_order_test G B h2 sq
  simp only [sum_zmod4, c0, c1, c2, c3, s0, s1, s2, s3] at tc ts
  ring_nf at tc ts
  have n02 : (pairCount G B 0 2 : ℝ) = 0 := by linarith [nn 0 2, nn 2 0]
  have n20 : (pairCount G B 2 0 : ℝ) = 0 := by linarith [nn 0 2, nn 2 0]
  have n13 : (pairCount G B 1 3 : ℝ) = 0 := by linarith [nn 1 3, nn 3 1]
  have n31 : (pairCount G B 3 1 : ℝ) = 0 := by linarith [nn 1 3, nn 3 1]
  -- balance
  have b0 := equilibrium_balance G B h1 0
  have b1 := equilibrium_balance G B h1 1
  have b2 := equilibrium_balance G B h1 2
  have b3 := equilibrium_balance G B h1 3
  simp only [sum_zmod4, c0, c1, c2, c3, s0, s1, s2, s3] at b0 b1 b2 b3
  ring_nf at b0 b1 b2 b3
  have y10 := pairCount_symm G B 1 0
  have y21 := pairCount_symm G B 2 1
  have y32 := pairCount_symm G B 3 2
  have y03 := pairCount_symm G B 0 3
  have m12 : (pairCount G B 1 2 : ℝ) = pairCount G B 0 1 := by linarith
  have m23 : (pairCount G B 2 3 : ℝ) = pairCount G B 0 1 := by linarith
  have m30 : (pairCount G B 3 0 : ℝ) = pairCount G B 0 1 := by linarith
  have m10 : (pairCount G B 1 0 : ℝ) = pairCount G B 0 1 := by linarith
  have m21 : (pairCount G B 2 1 : ℝ) = pairCount G B 0 1 := by linarith
  have m32 : (pairCount G B 3 2 : ℝ) = pairCount G B 0 1 := by linarith
  have m03 : (pairCount G B 0 3 : ℝ) = pairCount G B 0 1 := by linarith
  refine ⟨fun a => ?_, fun a => ?_, fun s => ?_⟩
  · fin_cases a
    · exact_mod_cast n02
    · exact_mod_cast n13
    · exact_mod_cast n20
    · exact_mod_cast n31
  · fin_cases a
    · rfl
    · exact_mod_cast m12
    · exact_mod_cast m23
    · exact_mod_cast m30
  · rw [energy_rigid_eq]
    simp only [sum_zmod4, c0, c1, c2, c3, s0, s1, s2, s3, sub_self, Real.cos_zero, Real.sin_zero,
      n02, n20, n13, n31, m12, m23, m30, m10, m21, m32, m03]
    have hR := sum_sin_four_of_sum_zero (s 1 - s 0) (s 2 - s 1) (s 3 - s 2) (s 0 - s 3) (by ring)
    have eA : (s 1 - s 0 + (s 2 - s 1)) / 2 = formA s / 2 := by
      simp only [formA, coord, LinearMap.sub_apply, LinearMap.coe_proj, Function.eval]; ring
    have eC : (s 2 - s 1 + (s 3 - s 2)) / 2 = -(formC s / 2) := by
      simp only [formC, coord, LinearMap.sub_apply, LinearMap.coe_proj, Function.eval]; ring
    have eD : (s 1 - s 0 + (s 3 - s 2)) / 2 = -(formD s / 2) := by
      simp only [formD, coord, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_proj,
        Function.eval]; ring
    rw [eA, eC, eD, Real.sin_neg, Real.sin_neg] at hR
    rw [sin_swap (s 0) (s 1), sin_swap (s 1) (s 2), sin_swap (s 2) (s 3), sin_swap (s 3) (s 0)]
    linear_combination (pairCount G B 0 1 : ℝ) * hR

/-! ## The cubic term and the three forms -/

theorem formA_apply (s : ZMod 4 → ℝ) : formA s = s 2 - s 0 := by
  simp [formA, coord]

theorem formC_apply (s : ZMod 4 → ℝ) : formC s = s 1 - s 3 := by
  simp [formC, coord]

theorem formD_apply (s : ZMod 4 → ℝ) : formD s = s 0 + s 2 - s 1 - s 3 := by
  simp [formD, coord]

theorem sin_sub_self_le {x : ℝ} (hx : |x| ≤ 1) : |Real.sin x - x| ≤ |x| ^ 3 := by
  have h := Real.sin_bound hx
  have h3 : |x ^ 3 / 6| = |x| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
  have h5 : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg x) hx (by norm_num)
  have e : Real.sin x - x = (Real.sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6 := by ring
  calc |Real.sin x - x| ≤ |Real.sin x - (x - x ^ 3 / 6)| + |x ^ 3 / 6| := by
        rw [e]; exact abs_sub _ _
    _ ≤ |x| ^ 5 / 100 + |x| ^ 3 / 6 := by rw [h3]; linarith
    _ ≤ |x| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg x) 3]

theorem prod_sin_sub_le {x y z r : ℝ} (hr : r ≤ 1 / 2) (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hz : |z| ≤ 2 * r) :
    |Real.sin x * Real.sin y * Real.sin z - x * y * z| ≤ 12 * r ^ 4 := by
  have r0 : 0 ≤ r := (abs_nonneg x).trans hx
  have ex : |Real.sin x - x| ≤ r ^ 3 :=
    (sin_sub_self_le (hx.trans (by linarith))).trans (pow_le_pow_left₀ (abs_nonneg x) hx 3)
  have ey : |Real.sin y - y| ≤ r ^ 3 :=
    (sin_sub_self_le (hy.trans (by linarith))).trans (pow_le_pow_left₀ (abs_nonneg y) hy 3)
  have ez : |Real.sin z - z| ≤ (2 * r) ^ 3 :=
    (sin_sub_self_le (hz.trans (by linarith))).trans (pow_le_pow_left₀ (abs_nonneg z) hz 3)
  have sy : |Real.sin y| ≤ r := Real.abs_sin_le_abs.trans hy
  have sz : |Real.sin z| ≤ 2 * r := Real.abs_sin_le_abs.trans hz
  have key : Real.sin x * Real.sin y * Real.sin z - x * y * z =
      (Real.sin x - x) * Real.sin y * Real.sin z + x * (Real.sin y - y) * Real.sin z +
        x * y * (Real.sin z - z) := by ring
  have r5 : r ^ 5 ≤ r ^ 4 := pow_le_pow_of_le_one r0 (by linarith) (by norm_num)
  rw [key]
  calc _ ≤ |(Real.sin x - x) * Real.sin y * Real.sin z| + |x * (Real.sin y - y) * Real.sin z| +
        |x * y * (Real.sin z - z)| := abs_add_three _ _ _
    _ = |Real.sin x - x| * |Real.sin y| * |Real.sin z| + |x| * |Real.sin y - y| * |Real.sin z| +
        |x| * |y| * |Real.sin z - z| := by simp only [abs_mul]
    _ ≤ r ^ 3 * r * (2 * r) + r * r ^ 3 * (2 * r) + r * r * (2 * r) ^ 3 := by gcongr
    _ = 12 * r ^ 5 := by ring
    _ ≤ 12 * r ^ 4 := by linarith

/-- Clause 2 of `Statement`. -/
theorem taylor_clause (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B : Fin n → ZMod 4)
    (h1 : IsEquilibrium G (quarterTurn B)) (h2 : IsSecondOrder G (quarterTurn B)) :
    (fun s : ZMod 4 → ℝ => energy G (rigid B s) - 4 * (pairCount G B 0 1 : ℝ) -
        (pairCount G B 0 1 : ℝ) / 2 * (formA s * formC s * formD s)) =O[nhds 0]
      fun s => ‖s‖ ^ 4 := by
  obtain ⟨-, -, hE⟩ := rigid_clause G B h1 h2
  have m0 : (0 : ℝ) ≤ pairCount G B 0 1 := Nat.cast_nonneg _
  refine Asymptotics.IsBigO.of_bound (48 * (pairCount G B 0 1 : ℝ)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ZMod 4 → ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  have hj : ∀ j, |s j| ≤ ‖s‖ := fun j => by
    have := norm_le_pi_norm s j; rwa [Real.norm_eq_abs] at this
  have a0 := abs_le.mp (hj 0)
  have a1 := abs_le.mp (hj 1)
  have a2 := abs_le.mp (hj 2)
  have a3 := abs_le.mp (hj 3)
  have hx : |formA s / 2| ≤ ‖s‖ := by
    rw [formA_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |formC s / 2| ≤ ‖s‖ := by
    rw [formC_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hz : |formD s / 2| ≤ 2 * ‖s‖ := by
    rw [formD_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb := prod_sin_sub_le hs.le hx hy hz
  have e : energy G (rigid B s) - 4 * (pairCount G B 0 1 : ℝ) -
      (pairCount G B 0 1 : ℝ) / 2 * (formA s * formC s * formD s) =
      4 * (pairCount G B 0 1 : ℝ) * (Real.sin (formA s / 2) * Real.sin (formC s / 2) *
        Real.sin (formD s / 2) - formA s / 2 * (formC s / 2) * (formD s / 2)) := by
    rw [hE s]; ring
  rw [e, Real.norm_eq_abs, abs_mul, norm_pow, norm_norm,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (pairCount G B 0 1 : ℝ))]
  calc 4 * (pairCount G B 0 1 : ℝ) * _ ≤ 4 * (pairCount G B 0 1 : ℝ) * (12 * ‖s‖ ^ 4) := by
        gcongr
    _ = 48 * (pairCount G B 0 1 : ℝ) * ‖s‖ ^ 4 := by ring

/-- Clause 3 of `Statement`. -/
theorem forms_clause : LinearIndependent ℝ ![formA, formC, formD] ∧
    formA (fun _ => 1) = 0 ∧ formC (fun _ => 1) = 0 ∧ formD (fun _ => 1) = 0 := by
  refine ⟨?_, by simp [formA_apply], by simp [formC_apply], by simp [formD_apply]⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e1 := LinearMap.congr_fun hg (fun j : ZMod 4 => (j.val : ℝ))
  have e2 := LinearMap.congr_fun hg (fun j : ZMod 4 => (j.val : ℝ) ^ 2)
  have e3 := LinearMap.congr_fun hg (fun j : ZMod 4 => (j.val : ℝ) ^ 3)
  simp only [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    smul_eq_mul] at e1 e2 e3
  have v0 : ![formA, formC, formD] 0 = formA := rfl
  have v1 : ![formA, formC, formD] 1 = formC := rfl
  have v2 : ![formA, formC, formD] 2 = formD := rfl
  rw [v0, v1, v2, formA_apply, formC_apply, formD_apply] at e1 e2 e3
  simp only [val_one, val_two, val_three, ZMod.val_zero, Nat.cast_zero] at e1 e2 e3
  norm_num at e1 e2 e3
  intro i
  fin_cases i <;> simp <;> linarith

end KuramotoFourCluster
