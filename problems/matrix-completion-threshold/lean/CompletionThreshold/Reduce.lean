import CompletionThreshold.Line

set_option autoImplicit false

/-!
# Reduction to complete weights
-/

namespace CompletionThreshold

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {ε : ℝ}

open Classical in
/-- The weights without the normalization. -/
noncomputable def raw (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (ε : ℝ) (i j : Fin n) : ℝ :=
  if i = j ∨ G.Adj i j then 1 else if i ∈ S ∧ j ∈ S then ε else 0

theorem raw_comm (i j : Fin n) : raw G S ε i j = raw G S ε j i := by
  have h1 : (i = j ∨ G.Adj i j) ↔ (j = i ∨ G.Adj j i) := by rw [eq_comm, G.adj_comm]
  have h2 : (i ∈ S ∧ j ∈ S) ↔ (j ∈ S ∧ i ∈ S) := and_comm
  rw [raw, raw]
  by_cases ha : i = j ∨ G.Adj i j
  · rw [if_pos ha, if_pos (h1.1 ha)]
  · rw [if_neg ha, if_neg fun h => ha (h1.2 h)]
    by_cases hb : i ∈ S ∧ j ∈ S
    · rw [if_pos hb, if_pos (h2.1 hb)]
    · rw [if_neg hb, if_neg fun h => hb (h2.2 h)]

theorem raw_nonneg (h0 : 0 ≤ ε) (i j : Fin n) : 0 ≤ raw G S ε i j := by
  rw [raw]
  split_ifs
  · exact zero_le_one
  · exact h0
  · exact le_rfl

theorem raw_self (i : Fin n) : raw G S ε i i = 1 := by simp [raw]

theorem raw_adj {i j : Fin n} (h : G.Adj i j) : raw G S ε i j = 1 := by simp [raw, h]

theorem raw_mem (hG : G.IsIndepSet (S : Set (Fin n))) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    raw G S ε i j = if i = j then 1 else ε := by
  by_cases h : i = j
  · simp [raw, h]
  · have h1 : ¬ G.Adj i j := hG hi hj h
    simp [raw, h, h1, hi, hj]

theorem normalization_pos (hn : 0 < n) (h0 : 0 ≤ ε) : 0 < normalization G S ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) * ε := by
    refine mul_nonneg ?_ h0
    rcases Nat.eq_zero_or_pos S.card with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ S.card := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  rw [normalization]
  positivity

theorem objective_eq (u : Fin n → ℝ) :
    objective G S ε u = energy (raw G S ε) (truth S) u * (normalization G S ε)⁻¹ := by
  rw [objective, energy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weight, raw]
  ring

/-- The optimality conditions in terms of the raw weights. -/
theorem secondOrderCritical_iff (hn : 0 < n) (h0 : 0 ≤ ε) (u : Fin n → ℝ) :
    SecondOrderCritical (objective G S ε) u ↔ ∀ v, first (raw G S ε) (truth S) u v = 0 ∧
      0 ≤ second (raw G S ε) (truth S) u v := by
  have hZ := inv_pos.2 (normalization_pos (G := G) (S := S) hn h0)
  refine forall_congr' fun v => ?_
  have h1 : (fun t : ℝ => objective G S ε (u + t • v)) = fun t : ℝ =>
      energy (raw G S ε) (truth S) (u + t • v) * (normalization G S ε)⁻¹ :=
    funext fun t => objective_eq _
  have h2 : deriv (fun t : ℝ => objective G S ε (u + t • v)) = fun t : ℝ =>
      deriv (fun t : ℝ => energy (raw G S ε) (truth S) (u + t • v)) t *
        (normalization G S ε)⁻¹ := by
    rw [h1]
    funext t
    exact deriv_mul_const_field _
  have h3 : deriv (deriv fun t : ℝ => objective G S ε (u + t • v)) 0 =
      deriv (deriv fun t : ℝ => energy (raw G S ε) (truth S) (u + t • v)) 0 *
        (normalization G S ε)⁻¹ := by
    rw [h2]
    exact deriv_mul_const_field _
  have h4 : deriv (fun t : ℝ => objective G S ε (u + t • v)) 0 =
      deriv (fun t : ℝ => energy (raw G S ε) (truth S) (u + t • v)) 0 *
        (normalization G S ε)⁻¹ := by rw [h2]
  rw [h3, h4, deriv_energy_line, deriv_deriv_energy_line]
  refine and_congr ?_ ?_
  · rw [mul_eq_zero, or_iff_left hZ.ne']
  · rw [mul_nonneg_iff_of_pos_right hZ, mul_nonneg_iff_of_pos_left two_pos]

/-- Sums over two different indices of `S`. -/
theorem sum_raw (hG : G.IsIndepSet (S : Set (Fin n))) {i : Fin n} (hi : i ∈ S) (g : Fin n → ℝ) :
    ∑ j ∈ S, raw G S ε i j * g j = (1 - ε) * g i + ε * ∑ j ∈ S, g j := by
  have h1 : ∀ j ∈ S, raw G S ε i j * g j = (if i = j then (1 - ε) * g j else 0) + ε * g j := by
    intro j hj
    rw [raw_mem hG hi hj]
    split_ifs with h
    · ring
    · ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hi,
    ← Finset.mul_sum]

/-- The gradient on `S` for a point `x / m` that vanishes outside `S`. -/
theorem grad_eq (hG : G.IsIndepSet (S : Set (Fin n))) (hm : (S.card : ℝ) ≠ 0) {u x : Fin n → ℝ}
    (hu : ∀ i ∉ S, u i = 0) (hx : ∀ i, u i = x i / S.card) {k : Fin n} (hk : k ∈ S) :
    (S.card : ℝ) ^ 3 * ∑ j, raw G S ε k j * ((u k * u j - truth S k * truth S j) * u j) =
      (1 - ε) * x k ^ 3 + (ε * (∑ i ∈ S, x i ^ 2) - (1 - ε)) * x k - ε * ∑ i ∈ S, x i := by
  have h1 : ∑ j, raw G S ε k j * ((u k * u j - truth S k * truth S j) * u j) =
      ∑ j ∈ S, raw G S ε k j * ((x k * x j - 1) * x j / (S.card : ℝ) ^ 3) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [hx k, hx j, truth, truth, if_pos hk, if_pos hj]
      field_simp
    · intro j _ hj
      rw [hu j hj]
      ring
  rw [h1, sum_raw hG hk fun j => (x k * x j - 1) * x j / (S.card : ℝ) ^ 3]
  have h2 : ∑ j ∈ S, (x k * x j - 1) * x j / (S.card : ℝ) ^ 3 =
      (x k * (∑ j ∈ S, x j ^ 2) - ∑ j ∈ S, x j) / (S.card : ℝ) ^ 3 := by
    rw [← Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  field_simp
  ring

/-- The second derivative for a point `x / m` that vanishes outside `S`. -/
theorem second_eq (hG : G.IsIndepSet (S : Set (Fin n))) (hm : (S.card : ℝ) ≠ 0) {u x : Fin n → ℝ}
    (hu : ∀ i ∉ S, u i = 0) (hx : ∀ i, u i = x i / S.card) (v : Fin n → ℝ) :
    second (raw G S ε) (truth S) u v =
      2 / (S.card : ℝ) ^ 2 * (∑ i ∈ S, (3 * (1 - ε) * x i ^ 2 +
        (ε * (∑ k ∈ S, x k ^ 2) - (1 - ε))) * v i ^ 2 + 2 * ε * (∑ i ∈ S, x i * v i) ^ 2 -
          ε * (∑ i ∈ S, v i) ^ 2) +
      2 * ∑ j ∈ Sᶜ, v j ^ 2 * ∑ i ∈ S, raw G S ε j i * u i ^ 2 := by
  set T : Fin n → Fin n → ℝ := fun i j => raw G S ε i j * ((u i * v j + u j * v i) ^ 2 +
    2 * (u i * u j - truth S i * truth S j) * (v i * v j)) with hT
  have hsplit : second (raw G S ε) (truth S) u v =
      ∑ i ∈ S, ∑ j ∈ S, T i j + ∑ i ∈ S, ∑ j ∈ Sᶜ, T i j +
        (∑ i ∈ Sᶜ, ∑ j ∈ S, T i j + ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, T i j) := by
    rw [second, ← Finset.sum_add_sum_compl S, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl S _).symm
    · exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl S _).symm
  have h00 : ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, T i j = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_compl] at hi hj
    simp only [hT]
    rw [hu i hi, hu j hj, truth, if_neg hi]
    ring
  have h10 : ∑ i ∈ Sᶜ, ∑ j ∈ S, T i j = ∑ j ∈ Sᶜ, v j ^ 2 * ∑ i ∈ S, raw G S ε j i * u i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_compl] at hi
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hT]
    rw [hu i hi, truth, if_neg hi]
    ring
  have h01 : ∑ i ∈ S, ∑ j ∈ Sᶜ, T i j = ∑ j ∈ Sᶜ, v j ^ 2 * ∑ i ∈ S, raw G S ε j i * u i ^ 2 := by
    rw [Finset.sum_comm, ← h10]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hT]
    rw [raw_comm]
    ring
  have h11 : ∑ i ∈ S, ∑ j ∈ S, T i j = 2 / (S.card : ℝ) ^ 2 * (∑ i ∈ S, (3 * (1 - ε) * x i ^ 2 +
        (ε * (∑ k ∈ S, x k ^ 2) - (1 - ε))) * v i ^ 2 + 2 * ε * (∑ i ∈ S, x i * v i) ^ 2 -
          ε * (∑ i ∈ S, v i) ^ 2) := by
    have e1 : ∀ i ∈ S, ∑ j ∈ S, T i j = (1 - ε) * ((6 * x i ^ 2 - 2) * v i ^ 2 /
        (S.card : ℝ) ^ 2) + ε * ((x i ^ 2 * (∑ j ∈ S, v j ^ 2) + v i ^ 2 * (∑ j ∈ S, x j ^ 2) +
          4 * (x i * v i) * (∑ j ∈ S, x j * v j) - 2 * v i * ∑ j ∈ S, v j) /
            (S.card : ℝ) ^ 2) := by
      intro i hi
      have e2 : ∀ j ∈ S, T i j = raw G S ε i j * (((x i * v j + x j * v i) ^ 2 +
          2 * (x i * x j - 1) * (v i * v j)) / (S.card : ℝ) ^ 2) := by
        intro j hj
        simp only [hT]
        rw [hx i, hx j, truth, truth, if_pos hi, if_pos hj]
        field_simp
      rw [Finset.sum_congr rfl e2, sum_raw hG hi fun j => ((x i * v j + x j * v i) ^ 2 +
        2 * (x i * x j - 1) * (v i * v j)) / (S.card : ℝ) ^ 2, ← Finset.sum_div]
      congr 1
      · congr 2
        ring
      · congr 2
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have e3 : ∑ i ∈ S, (6 * x i ^ 2 - 2) * v i ^ 2 =
        6 * (∑ i ∈ S, x i ^ 2 * v i ^ 2) - 2 * ∑ i ∈ S, v i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e4 : ∑ i ∈ S, (3 * (1 - ε) * x i ^ 2 + (ε * (∑ k ∈ S, x k ^ 2) - (1 - ε))) * v i ^ 2 =
        3 * (1 - ε) * (∑ i ∈ S, x i ^ 2 * v i ^ 2) +
          (ε * (∑ k ∈ S, x k ^ 2) - (1 - ε)) * ∑ i ∈ S, v i ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ => add_mul (3 * (1 - ε) * x i ^ 2)
        (ε * (∑ k ∈ S, x k ^ 2) - (1 - ε)) (v i ^ 2), Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_congr rfl fun i _ => mul_assoc (3 * (1 - ε)) (x i ^ 2) (v i ^ 2),
        ← Finset.mul_sum]
    rw [e3, e4]
    ring
  rw [hsplit, h00, h10, h01, h11]
  ring

/-- A maximum independent set is not empty. -/
theorem card_pos (hn : 0 < n) (hS : G.IsMaximumIndepSet S) : 0 < S.card := by
  have h2 := hS.maximum {⟨0, hn⟩} (by
    intro x hx y hy hxy
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy)
  rwa [Finset.card_singleton] at h2

/-- The necessary condition for spurious second-order critical points. -/
theorem below_of_spurious (hn : 0 < n) (hS : G.IsMaximumIndepSet S) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {u : Fin n → ℝ} (hu : SecondOrderCritical (objective G S ε) u) (hsp : Spurious S u) :
    Below S.card ε := by
  classical
  rw [secondOrderCritical_iff hn h0] at hu
  have hm1 : (1 : ℝ) ≤ S.card := by exact_mod_cast card_pos hn hS
  have hm : (S.card : ℝ) ≠ 0 := by linarith
  -- the gradient
  have hgrad : ∀ k, ∑ j, raw G S ε k j * ((u k * u j - truth S k * truth S j) * u j) = 0 := by
    intro k
    have h2 := (hu (Pi.single k 1)).1
    rw [first_eq _ _ _ _ raw_comm, Finset.sum_eq_single k] at h2
    · simpa using h2
    · intro i _ hi
      simp [hi]
    · simp
  -- outside the set
  have hout : ∀ k ∉ S, u k = 0 := by
    intro k hk
    have h2 := hgrad k
    have h3 : ∑ j, raw G S ε k j * ((u k * u j - truth S k * truth S j) * u j) =
        u k * ∑ j, raw G S ε k j * u j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [truth, if_neg hk]
      ring
    rw [h3] at h2
    by_contra hcon
    have h4 := (mul_eq_zero.1 h2).resolve_left hcon
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (raw_nonneg h0 k j) (sq_nonneg (u j))).1 h4 k (Finset.mem_univ k)
    rw [raw_self, one_mul] at h5
    exact hcon (pow_eq_zero_iff two_ne_zero |>.1 h5)
  -- the points on the set
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, x = fun i => S.card * u i := ⟨_, rfl⟩
  have hx' : ∀ i, u i = x i / S.card := fun i => by
    rw [hx]
    field_simp
  refine below_of_critical (x := x) h0 h1 rfl rfl
    (fun k hk => by rw [← grad_eq hS.isIndepSet hm hout hx' hk, hgrad k, mul_zero])
    (fun v => ?_) ?_
  · have h2 := (hu fun i => if i ∈ S then v i else 0).2
    rw [second_eq hS.isIndepSet hm hout hx'] at h2
    have h3 : ∑ j ∈ Sᶜ, (if j ∈ S then v j else 0) ^ 2 *
        ∑ i ∈ S, raw G S ε j i * u i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg (Finset.mem_compl.1 hj)]
      ring
    have h4 : ∀ g : Fin n → ℝ → ℝ, ∑ i ∈ S, g i (if i ∈ S then v i else 0) =
        ∑ i ∈ S, g i (v i) := fun g =>
      Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
    rw [h3, mul_zero, add_zero, h4 fun i t => (3 * (1 - ε) * x i ^ 2 +
      (ε * (∑ k ∈ S, x k ^ 2) - (1 - ε))) * t ^ 2, h4 fun i t => x i * t, h4 fun i t => t] at h2
    have h5 : 0 < 2 / (S.card : ℝ) ^ 2 := div_pos two_pos (pow_pos (by linarith) 2)
    exact nonneg_of_mul_nonneg_right h2 h5
  · by_contra hcon
    push Not at hcon
    obtain ⟨i, j, hij⟩ := hsp
    refine hij ?_
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · rw [hx' i, hx' j, truth, truth, if_pos hi, if_pos hj, div_mul_div_comm, hcon i hi j hj]
        ring
      · rw [hout j hj, truth, truth, if_neg hj]
        ring
    · rw [hout i hi, truth, truth, if_neg hi]
      ring

end CompletionThreshold
