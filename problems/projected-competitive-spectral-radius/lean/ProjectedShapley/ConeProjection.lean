import ProjectedShapley.EscapeRate

/-! # Nearest-neighbor projection with the original Hilbert and Funk distances -/

open Set Function

namespace ProjectedShapley

variable {A B X Y V : Type*}

noncomputable def nearestOnFinite [Fintype Y] [Nonempty Y]
    (D : X → X → ℝ) (embed : Y → X) (x : X) : Y :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y => D x (embed y))).choose

theorem nearestOnFinite_spec [Fintype Y] [Nonempty Y]
    (D : X → X → ℝ) (embed : Y → X) (x : X) (y : Y) :
    D x (embed (nearestOnFinite D embed x)) ≤ D x (embed y) := by
  unfold nearestOnFinite
  rw [← (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun y => D x (embed y))).choose_spec.2]
  exact Finset.inf'_le _ (Finset.mem_univ y)

noncomputable def symmetrizedFunk (D : X → X → ℝ) : X → X → ℝ :=
  fun x y => D x y + D y x

theorem symmetrizedFunk_nonneg_left (D : X → X → ℝ) (hn : ∀ x y, 0 ≤ D x y) (x y : X) :
    D x y ≤ symmetrizedFunk D x y :=
  le_add_of_nonneg_right (hn y x)

/-- The directed and absolute projected bounds on a finite grid and its actual nearest map. -/
theorem nearest_grid_rate_bounds [Fintype Y] [Nonempty Y]
    (as : Finset A) (bs : Finset B) (ha : as.Nonempty) (hb : bs.Nonempty)
    (r : X → A → B → ℝ) (next : X → A → B → X) (embed : Y → X)
    (D : X → X → ℝ) (hn : ∀ x y, 0 ≤ D x y) (v : X → ℝ) (ρ : ℝ)
    (he : ∀ x, shapley as bs ha hb r next v x = v x + ρ)
    (hV : ∀ x y, v x - v y ≤ D x y)
    (h L U diameter : ℝ)
    (hnet : ∀ x, ∃ z : Y, symmetrizedFunk D x (embed z) ≤ h)
    (hdiam : ∀ x y, symmetrizedFunk D x y ≤ diameter)
    (hdir : ∀ y a, a ∈ as → ∀ b, b ∈ bs →
      let x := next (embed y) a b
      let z := embed (nearestOnFinite (symmetrizedFunk D) embed x)
      D x z ≤ L ∧ D z x ≤ U) :
    let round := nearestOnFinite (symmetrizedFunk D) embed
    let G := projected as bs ha hb r next embed round
    let u := v ∘ embed
    let ω := gridMax u - gridMin u
    (∀ n : ℕ, 0 < n → ∀ y,
      ρ - L - ω / (n : ℝ) ≤ (G^[n]) 0 y / (n : ℝ) ∧
      (G^[n]) 0 y / (n : ℝ) ≤ ρ + U + ω / (n : ℝ)) ∧
    (∀ n : ℕ, 0 < n → ∀ y,
      |(G^[n]) 0 y / (n : ℝ) - ρ| ≤ h + ω / (n : ℝ) ∧
      h + ω / (n : ℝ) ≤ h + diameter / (n : ℝ)) ∧
    (∀ (w : Y → ℝ) a b, (∀ y, w y + a ≤ G w y ∧ G w y ≤ w y + b) →
      a - U ≤ ρ ∧ ρ ≤ b + L) := by
  intro round G u ω
  have estimate {L U : ℝ} (dir : ∀ y a, a ∈ as → ∀ b, b ∈ bs →
      let x := next (embed y) a b
      D x (embed (round x)) ≤ L ∧ D (embed (round x)) x ≤ U) :
      ∀ y a, a ∈ as → ∀ b, b ∈ bs →
      let x := next (embed y) a b
      v x - L ≤ v (embed (round x)) ∧ v (embed (round x)) ≤ v x + U := by
    intro y a ha b hb
    let x := next (embed y) a b
    have hd := dir y a ha b hb
    have h₁ := (hV x (embed (round x))).trans hd.1
    have h₂ := (hV (embed (round x)) x).trans hd.2
    exact ⟨by linarith, by linarith⟩
  have bound {L U : ℝ} (dir : ∀ y a, a ∈ as → ∀ b, b ∈ bs →
      let x := next (embed y) a b
      D x (embed (round x)) ≤ L ∧ D (embed (round x)) x ≤ U) :
      ∀ n : ℕ, 0 < n → ∀ y, ρ - L - ω / (n : ℝ) ≤ (G^[n]) 0 y / (n : ℝ) ∧
        (G^[n]) 0 y / (n : ℝ) ≤ ρ + U + ω / (n : ℝ) :=
    directional_finite_horizon as bs ha hb r next embed round v ρ L U (gridMin u)
      (gridMax u) he (estimate dir) (gridMin_le u) (le_gridMax u)
  refine ⟨bound hdir, ?_, ?_⟩
  · intro n hp y
    have hs (x : X) : symmetrizedFunk D x (embed (round x)) ≤ h := by
      obtain ⟨z, hz⟩ := hnet x
      exact (nearestOnFinite_spec (symmetrizedFunk D) embed x z).trans hz
    have both := bound (L := h) (U := h) (fun y a _ b _ => by
      let x := next (embed y) a b
      let z := embed (round x)
      exact ⟨(symmetrizedFunk_nonneg_left D hn x z).trans (hs x), by
        dsimp [symmetrizedFunk] at hs
        linarith [hs x, hn x z]⟩) n hp y
    refine ⟨abs_sub_le_iff.mpr ⟨by linarith [both.2], by linarith [both.1]⟩, ?_⟩
    have hone : ω ≤ diameter := oscillation_le u diameter fun x y =>
      (hV (embed x) (embed y)).trans
        ((symmetrizedFunk_nonneg_left D hn _ _).trans (hdiam _ _))
    exact add_le_add_right (div_le_div_of_nonneg_right hone (by positivity : (0 : ℝ) ≤ n)) _
  · intro w a b hw
    exact posterior_interval as bs ha hb r next embed round u w ρ L U a b
      (gridMin u) (gridMax u) (gridMin w) (gridMax w)
      (fun y => projection_residual as bs ha hb r next embed round v ρ L U
        he (estimate hdir) y)
      hw (gridMin_le u) (le_gridMax u) (gridMin_le w) (le_gridMax w)

end ProjectedShapley
