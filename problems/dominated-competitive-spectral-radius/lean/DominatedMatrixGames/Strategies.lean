import DominatedMatrixGames.Blocks

namespace DominatedMatrixGames

noncomputable section

open Filter Topology

variable {A B : Type*}

/-- The visible history for a block policy starts at the last block boundary. -/
def blockHistory (n : ℕ) (w : List (A × B)) : List (A × B) :=
  w.drop (w.length / n * n)

def repeatMin (n : ℕ) (σ : MinPolicy A B) : MinPolicy A B :=
  fun w => σ (blockHistory n w)

def repeatMax (n : ℕ) (τ : MaxPolicy A B) : MaxPolicy A B :=
  fun w => τ (blockHistory n w)

private theorem blockHistory_at {n k : ℕ} {w : List (A × B)} {i : ℕ}
    (hin : i < n) (hiw : k * n + i ≤ w.length) :
    blockHistory n (w.take (k * n + i)) = (w.drop (k * n)).take i := by
  have hn : 0 < n := Nat.zero_lt_of_lt hin
  have hquot : (k * n + i) / n = k := by
    rw [Nat.mul_comm k n, Nat.mul_add_div hn, Nat.div_eq_of_lt hin, add_zero]
  rw [blockHistory, List.length_take_of_le hiw, hquot, List.drop_take]
  simp

theorem followsMin_block {n : ℕ} {σ : MinPolicy A B} {w : List (A × B)}
    (h : FollowsMin (repeatMin n σ) [] w) (k : ℕ) :
    FollowsMin σ [] ((w.drop (k * n)).take n) := by
  intro i r hr
  have hi := (List.getElem?_eq_some_iff.mp hr).choose
  have hin : i < n := hi.trans_le (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt hin, List.getElem?_drop] at hr
  have hiw := (List.getElem?_eq_some_iff.mp hr).choose
  have he := h (k * n + i) r hr
  simpa only [List.nil_append, List.take_take, Nat.min_eq_left hin.le, repeatMin,
    blockHistory_at hin hiw.le] using he

theorem followsMax_block {n : ℕ} {τ : MaxPolicy A B} {w : List (A × B)}
    (h : FollowsMax (repeatMax n τ) [] w) (k : ℕ) :
    FollowsMax τ [] ((w.drop (k * n)).take n) := by
  intro i r hr
  have hi := (List.getElem?_eq_some_iff.mp hr).choose
  have hin : i < n := hi.trans_le (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt hin, List.getElem?_drop] at hr
  have hiw := (List.getElem?_eq_some_iff.mp hr).choose
  have he := h (k * n + i) r hr
  simpa only [List.nil_append, List.take_take, Nat.min_eq_left hin.le, repeatMax,
    blockHistory_at hin hiw.le] using he

namespace WordPayoff

variable (P : WordPayoff A B)

private theorem take_blocks_upper {w : List (A × B)} {n : ℕ} {u : ℝ}
    (h : ∀ j, (j + 1) * n ≤ w.length → P.score ((w.drop (j * n)).take n) ≤ u)
    (k : ℕ) (hk : k * n ≤ w.length) :
    P.score (w.take (k * n)) ≤ k * u := by
  induction k with
  | zero => simp [P.zero_score]
  | succ k ih =>
    have hkn : k * n ≤ w.length := by
      rw [Nat.succ_mul] at hk
      omega
    have hlast := h k hk
    rw [Nat.succ_mul, List.take_add]
    calc
      P.score (w.take (k * n) ++ (w.drop (k * n)).take n)
          ≤ P.score (w.take (k * n)) + P.score ((w.drop (k * n)).take n) := P.join_upper _ _
      _ ≤ (k : ℝ) * u + u := add_le_add (ih hkn) hlast
      _ = (↑(k + 1) : ℝ) * u := by push_cast; ring

private theorem take_blocks_lower {w : List (A × B)} {n : ℕ} {l : ℝ}
    (h : ∀ j, (j + 1) * n ≤ w.length → l ≤ P.score ((w.drop (j * n)).take n))
    (k : ℕ) (hk : k * n ≤ w.length) :
    (k : ℝ) * (l - P.defect) ≤ P.score (w.take (k * n)) := by
  induction k with
  | zero => simp [P.zero_score]
  | succ k ih =>
    have hkn : k * n ≤ w.length := by
      rw [Nat.succ_mul] at hk
      omega
    have hlast := h k hk
    rw [Nat.succ_mul, List.take_add]
    calc
      (↑(k + 1) : ℝ) * (l - P.defect) = k * (l - P.defect) + l - P.defect := by
        push_cast
        ring
      _ ≤ P.score (w.take (k * n)) + P.score ((w.drop (k * n)).take n) - P.defect :=
        sub_le_sub_right (add_le_add (ih hkn) hlast) _
      _ ≤ _ := P.join_lower _ _

theorem repeatMin_bound {n : ℕ} {u : ℝ} {σ : MinPolicy A B} {w : List (A × B)}
    (hσ : ∀ v, v.length = n → FollowsMin σ [] v → P.score v ≤ u)
    (hw : FollowsMin (repeatMin n σ) [] w) :
    P.score w ≤ (w.length / n : ℕ) * u + P.cost * (w.length % n : ℕ) := by
  let k := w.length / n
  have hk : k * n ≤ w.length := Nat.div_mul_le_self _ _
  have hr : (w.drop (k * n)).length = w.length % n := by
    simp only [List.length_drop, k]
    have := Nat.div_add_mod w.length n
    rw [mul_comm n] at this
    omega
  have hblocks (j : ℕ) (hj : (j + 1) * n ≤ w.length) :
      P.score ((w.drop (j * n)).take n) ≤ u := by
    apply hσ _ _ (followsMin_block hw j)
    apply List.length_take_of_le
    rw [List.length_drop, Nat.succ_mul] at *
    omega
  have hrem := (abs_le.mp (P.bound (w.drop (k * n)))).2
  rw [hr] at hrem
  calc
    P.score w = P.score (w.take (k * n) ++ w.drop (k * n)) := by
      rw [List.take_append_drop]
    _ ≤ P.score (w.take (k * n)) + P.score (w.drop (k * n)) := P.join_upper _ _
    _ ≤ _ := add_le_add (P.take_blocks_upper hblocks k hk) hrem

theorem repeatMax_bound {n : ℕ} {l : ℝ} {τ : MaxPolicy A B} {w : List (A × B)}
    (hτ : ∀ v, v.length = n → FollowsMax τ [] v → l ≤ P.score v)
    (hw : FollowsMax (repeatMax n τ) [] w) :
    (w.length / n : ℕ) * (l - P.defect) - P.cost * (w.length % n : ℕ) - P.defect ≤
      P.score w := by
  let k := w.length / n
  have hk : k * n ≤ w.length := Nat.div_mul_le_self _ _
  have hr : (w.drop (k * n)).length = w.length % n := by
    simp only [List.length_drop, k]
    have := Nat.div_add_mod w.length n
    rw [mul_comm n] at this
    omega
  have hblocks (j : ℕ) (hj : (j + 1) * n ≤ w.length) :
      l ≤ P.score ((w.drop (j * n)).take n) := by
    apply hτ _ _ (followsMax_block hw j)
    apply List.length_take_of_le
    rw [List.length_drop, Nat.succ_mul] at *
    omega
  have hrem := (abs_le.mp (P.bound (w.drop (k * n)))).1
  rw [hr] at hrem
  calc
    _ = (k : ℝ) * (l - P.defect) + -(P.cost * (w.length % n : ℕ)) - P.defect := by ring
    _ ≤ P.score (w.take (k * n)) + P.score (w.drop (k * n)) - P.defect :=
      sub_le_sub_right (add_le_add (P.take_blocks_lower hblocks k hk) hrem) _
    _ ≤ P.score (w.take (k * n) ++ w.drop (k * n)) := P.join_lower _ _
    _ = _ := by rw [List.take_append_drop]

/-- For any fixed block length, the remainder causes only a bounded additive error. -/
theorem repeatMin_mean_bound {n : ℕ} (hn : 0 < n)
    {u : ℝ} {σ : MinPolicy A B} {w : List (A × B)}
    (hσ : ∀ v, v.length = n → FollowsMin σ [] v → P.score v ≤ u)
    (hw : FollowsMin (repeatMin n σ) [] w) :
    P.score w ≤ w.length * (u / n) + (P.cost + |u / n|) * n := by
  have hsplit : (w.length : ℝ) =
      (w.length / n : ℕ) * (n : ℝ) + (w.length % n : ℕ) := by
    exact_mod_cast (Nat.div_add_mod w.length n).symm.trans (by rw [mul_comm n])
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : ((w.length / n : ℕ) : ℝ) * u =
      (w.length - (w.length % n : ℕ)) * (u / n) := by
    rw [hsplit, add_sub_cancel_right]
    field_simp
  have hmod : ((w.length % n : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (Nat.mod_lt w.length hn).le
  have h₁ : (P.cost - u / n) * (w.length % n : ℕ) ≤
      (P.cost + |u / n|) * (w.length % n : ℕ) :=
    mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (u / n)]) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hmod (add_nonneg P.cost_nonneg (abs_nonneg (u / (n : ℝ))))
  have h := P.repeatMin_bound hσ hw
  rw [hq] at h
  linarith

theorem repeatMax_mean_bound {n : ℕ} (hn : 0 < n)
    {l : ℝ} {τ : MaxPolicy A B} {w : List (A × B)}
    (hτ : ∀ v, v.length = n → FollowsMax τ [] v → l ≤ P.score v)
    (hw : FollowsMax (repeatMax n τ) [] w) :
    w.length * ((l - P.defect) / n) -
      ((P.cost + |(l - P.defect) / n|) * n + P.defect) ≤ P.score w := by
  have hsplit : (w.length : ℝ) =
      (w.length / n : ℕ) * (n : ℝ) + (w.length % n : ℕ) := by
    exact_mod_cast (Nat.div_add_mod w.length n).symm.trans (by rw [mul_comm n])
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : ((w.length / n : ℕ) : ℝ) * (l - P.defect) =
      (w.length - (w.length % n : ℕ)) * ((l - P.defect) / n) := by
    rw [hsplit, add_sub_cancel_right]
    field_simp
  have hmod : ((w.length % n : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (Nat.mod_lt w.length hn).le
  have h₁ : (P.cost + (l - P.defect) / n) * (w.length % n : ℕ) ≤
      (P.cost + |(l - P.defect) / n|) * (w.length % n : ℕ) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self ((l - P.defect) / n)])
      (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hmod
    (add_nonneg P.cost_nonneg (abs_nonneg ((l - P.defect) / (n : ℝ))))
  have h := P.repeatMax_bound hτ hw
  rw [hq] at h
  linarith

variable [Nonempty A] [Nonempty B]

/-- One pair of pure policies guarantees both sides at every sufficiently long horizon. -/
theorem uniform_guarantees {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ σ : MinPolicy A B, ∃ τ : MaxPolicy A B, ∃ N : ℕ,
      ∀ w : List (A × B), N ≤ w.length →
        (FollowsMin (repeatMin n σ) [] w → P.score w / w.length ≤ P.rate + ε) ∧
        (FollowsMax (repeatMax n τ) [] w → P.rate - ε ≤ P.score w / w.length) := by
  have hupper : ∀ᶠ n : ℕ in atTop, P.finiteValue n / n < P.rate + ε / 4 :=
    P.mean_tendsto.eventually (gt_mem_nhds (by linarith))
  have ht : Tendsto (fun n : ℕ => P.defect / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlower : ∀ᶠ n : ℕ in atTop, P.rate - ε / 4 < (P.finiteValue n - P.defect) / n := by
    have hlimit : Tendsto (fun n : ℕ => (P.finiteValue n - P.defect) / (n : ℝ))
        atTop (𝓝 P.rate) := by
      simpa only [sub_div, sub_zero] using P.mean_tendsto.sub ht
    exact hlimit.eventually (lt_mem_nhds (by linarith))
  obtain ⟨n, ⟨hup, hlo⟩, hn⟩ := ((hupper.and hlower).and
    (eventually_ge_atTop (1 : ℕ))).exists
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let δ : ℝ := ε * n / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨σ, hσ⟩ := minPolicy_exists (P.boundedAt n) hδ
  obtain ⟨τ, hτ⟩ := maxPolicy_exists (P.boundedAt n) hδ
  let u := P.finiteValue n + δ
  let l := P.finiteValue n - δ
  let upperError := (P.cost + |u / n|) * n
  let lowerError := (P.cost + |(l - P.defect) / n|) * n + P.defect
  have hδdiv : δ / (n : ℝ) = ε / 4 := by
    dsimp only [δ]
    field_simp
  have hU : u / (n : ℝ) ≤ P.rate + ε / 2 := by
    dsimp only [u]
    rw [add_div, hδdiv]
    linarith
  have hL : P.rate - ε / 2 ≤ (l - P.defect) / (n : ℝ) := by
    dsimp only [l]
    rw [sub_right_comm, sub_div, hδdiv]
    linarith
  have hev (D : ℝ) : ∀ᶠ m : ℕ in atTop, D / (m : ℝ) < ε / 2 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((hev upperError).and (hev lowerError)).and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨n, by omega, σ, τ, N, ?_⟩
  intro w hw
  obtain ⟨⟨heU, heL⟩, hp⟩ := hN _ hw
  have hpR : (0 : ℝ) < w.length := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  constructor
  · intro hm
    have h := (div_le_div_iff_of_pos_right hpR).2 (P.repeatMin_mean_bound (by omega) hσ hm)
    rw [add_div, mul_div_cancel_left₀ _ hpR.ne'] at h
    change P.score w / w.length ≤ u / n + upperError / w.length at h
    linarith
  · intro hm
    have h := (div_le_div_iff_of_pos_right hpR).2 (P.repeatMax_mean_bound (by omega) hτ hm)
    rw [sub_div, mul_div_cancel_left₀ _ hpR.ne'] at h
    change (l - P.defect) / n - lowerError / w.length ≤ P.score w / w.length at h
    linarith


end WordPayoff

end

end DominatedMatrixGames
