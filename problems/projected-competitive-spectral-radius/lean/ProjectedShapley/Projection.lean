import ProjectedShapley.Comparison
import Mathlib.Topology.MetricSpace.Defs

namespace ProjectedShapley

section Grid

variable {Y : Type*} [Fintype Y] [Nonempty Y]

noncomputable def gridMin (v : Y → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty v

noncomputable def gridMax (v : Y → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty v

theorem gridMin_le (v : Y → ℝ) (y : Y) : gridMin v ≤ v y :=
  Finset.inf'_le v (Finset.mem_univ y)

theorem le_gridMax (v : Y → ℝ) (y : Y) : v y ≤ gridMax v :=
  Finset.le_sup' v (Finset.mem_univ y)

theorem oscillation_le (v : Y → ℝ) (D : ℝ) (h : ∀ y z, v y - v z ≤ D) :
    gridMax v - gridMin v ≤ D := by
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  unfold gridMax gridMin
  rw [hy, hz]
  exact h y z

end Grid

section FiniteAction

variable {X Y A B : Type*}
variable (as : Finset A) (bs : Finset B) (ha : as.Nonempty) (hb : bs.Nonempty)
variable (reward : X → A → B → ℝ) (next : X → A → B → X)
variable (embed : Y → X) (round : X → Y)

theorem projected_monotone : Monotone (projected as bs ha hb reward next embed round) :=
  shapley_monotone as bs ha hb _ _

theorem projected_shift (w : Y → ℝ) (c : ℝ) :
    projected as bs ha hb reward next embed round (fun y => w y + c) =
      fun y => projected as bs ha hb reward next embed round w y + c :=
  shapley_shift as bs ha hb _ _ w c

theorem directional_finite_horizon (v : X → ℝ) (rho loss gain vmin vmax : ℝ)
    (heig : ∀ x, shapley as bs ha hb reward next v x = v x + rho)
    (hround : ∀ y a, a ∈ as → ∀ b, b ∈ bs →
      let x := next (embed y) a b
      v x - loss ≤ v (embed (round x)) ∧ v (embed (round x)) ≤ v x + gain)
    (hmin : ∀ y, vmin ≤ v (embed y)) (hmax : ∀ y, v (embed y) ≤ vmax)
    (n : ℕ) (hn : 0 < n) (y : Y) :
    rho - loss - (vmax - vmin) / (n : ℝ) ≤
      ((projected as bs ha hb reward next embed round)^[n]) 0 y / (n : ℝ) ∧
    ((projected as bs ha hb reward next embed round)^[n]) 0 y / (n : ℝ) ≤
      rho + gain + (vmax - vmin) / (n : ℝ) :=
  finite_horizon_bracket _ (projected_monotone as bs ha hb reward next embed round)
    (projected_shift as bs ha hb reward next embed round) (v ∘ embed) _ _ _ _
    (fun z => (projection_residual as bs ha hb reward next embed round v rho loss gain
      heig hround z).1)
    (fun z => (projection_residual as bs ha hb reward next embed round v rho loss gain
      heig hround z).2)
    hmin hmax n hn y

theorem metric_finite_horizon [PseudoMetricSpace X] (v : X → ℝ) (rho h vmin vmax : ℝ)
    (heig : ∀ x, shapley as bs ha hb reward next v x = v x + rho)
    (hlip : ∀ x x', |v x - v x'| ≤ dist x x')
    (hround : ∀ y a, a ∈ as → ∀ b, b ∈ bs →
      let x := next (embed y) a b
      dist (embed (round x)) x ≤ h)
    (hmin : ∀ y, vmin ≤ v (embed y)) (hmax : ∀ y, v (embed y) ≤ vmax)
    (n : ℕ) (hn : 0 < n) (y : Y) :
    |((projected as bs ha hb reward next embed round)^[n]) 0 y / (n : ℝ) - rho| ≤
      h + (vmax - vmin) / (n : ℝ) := by
  have hbnd := directional_finite_horizon as bs ha hb reward next embed round v rho h h vmin vmax
    heig (fun z a hva b hvb => by
      let x := next (embed z) a b
      have hc := (abs_le.mp ((hlip (embed (round x)) x).trans (hround z a hva b hvb)))
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩) hmin hmax n hn y
  exact abs_le.mpr ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩

private theorem le_of_forall_nat_error {a b c : ℝ}
    (h : ∀ n : ℕ, 0 < n → a ≤ b + c / (n : ℝ)) : a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (a - b)))
  have hnpos : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hc : c / (n : ℝ) < a - b := (div_lt_iff₀ hnpos).mpr (by
    have hq := (le_max_right 0 (c / (a - b))).trans_lt hn
    rw [div_lt_iff₀ (sub_pos.mpr hab)] at hq
    linarith)
  have hnn : 0 < n := by exact_mod_cast hnpos
  linarith [h n hnn]

theorem posterior_interval [Nonempty Y] (v w : Y → ℝ)
    (rho loss gain a b vmin vmax wmin wmax : ℝ)
    (hv : ∀ y, v y + (rho - loss) ≤ projected as bs ha hb reward next embed round v y ∧
      projected as bs ha hb reward next embed round v y ≤ v y + (rho + gain))
    (hw : ∀ y, w y + a ≤ projected as bs ha hb reward next embed round w y ∧
      projected as bs ha hb reward next embed round w y ≤ w y + b)
    (hvmin : ∀ y, vmin ≤ v y) (hvmax : ∀ y, v y ≤ vmax)
    (hwmin : ∀ y, wmin ≤ w y) (hwmax : ∀ y, w y ≤ wmax) :
    a - gain ≤ rho ∧ rho ≤ b + loss := by
  let G := projected as bs ha hb reward next embed round
  let y : Y := Classical.choice inferInstance
  have hm := projected_monotone as bs ha hb reward next embed round
  have hs := projected_shift as bs ha hb reward next embed round
  constructor
  · apply le_of_forall_nat_error (c := vmax - vmin + (wmax - wmin))
    intro n hn
    have hvn := (finite_horizon_bracket G hm hs v _ _ _ _
      (fun z => (hv z).1) (fun z => (hv z).2) hvmin hvmax n hn y).2
    have hwn := (finite_horizon_bracket G hm hs w _ _ _ _
      (fun z => (hw z).1) (fun z => (hw z).2) hwmin hwmax n hn y).1
    rw [add_div]
    linarith
  · apply le_of_forall_nat_error (c := vmax - vmin + (wmax - wmin))
    intro n hn
    have hvn := (finite_horizon_bracket G hm hs v _ _ _ _
      (fun z => (hv z).1) (fun z => (hv z).2) hvmin hvmax n hn y).1
    have hwn := (finite_horizon_bracket G hm hs w _ _ _ _
      (fun z => (hw z).1) (fun z => (hw z).2) hwmin hwmax n hn y).2
    rw [add_div]
    linarith

end FiniteAction

end ProjectedShapley
