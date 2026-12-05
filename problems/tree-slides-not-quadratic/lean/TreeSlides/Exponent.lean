import TreeSlides.Main

/-!
# Degrees of the families; the exponent for every `k ≥ 3`

The trees of the cubic lower bound have maximum degree at most three for `k ≥ 4` and at most four
for `k = 3`. For every `k ≥ 3` the least exponent of a bound on all trees is three, for natural and
for real exponents; the same holds for bounds with one constant for all `k ≥ 2`.
-/

set_option autoImplicit false

namespace TreeSlides

namespace ValveK

variable {K r : ℕ}

/-- the first child -/
def ch1 : VV K r → VV K r
  | Sum.inl i => if h : i.1 + 1 < r + 3 then c ⟨i.1 + 1, h⟩ else
      if h : 0 < K then n true ⟨0, h⟩ .z else c 0
  | Sum.inr (s, a, .z) => n s a (.q 0)
  | Sum.inr (s, a, .q i) => if h : i.1 + 1 < r + 3 then n s a (.q ⟨i.1 + 1, h⟩) else n s a .z
  | Sum.inr (s, a, .x) => n s a .y
  | Sum.inr (s, a, .y) => if h : a.1 + 1 < K then n s ⟨a.1 + 1, h⟩ .z else n s a .z
  | Sum.inr (s, a, .h i) => if h : i.1 + 1 < r + 1 then n s a (.h ⟨i.1 + 1, h⟩) else n s a .z

/-- the second child -/
def ch2 : VV K r → VV K r
  | Sum.inl _ => if h : 0 < K then n false ⟨0, h⟩ .z else c 0
  | Sum.inr (s, a, .z) => n s a .x
  | Sum.inr (s, a, _) => n s a (.h 0)

theorem E.child {u v : VV K r} (h : E u v) : u = ch1 v ∨ u = ch2 v := by
  cases h with
  | cc i =>
    left
    have : i.castSucc.1 + 1 < r + 3 := by rw [Fin.val_castSucc]; omega
    simp only [ch1, dif_pos this]
    rfl
  | z s a =>
    have hK : 0 < K := by have := a.2; omega
    rcases pred_cases (r := r) s a with ⟨h0, h⟩ | ⟨b, hb, h⟩ <;> rw [h]
    · have e : a = ⟨0, hK⟩ := Fin.ext h0
      subst e
      cases s
      · right; simp [cend, ch2, hK]
      · left; simp [cend, ch1, hK]
    · left
      have h1 : b.1 + 1 < K := by have := a.2; omega
      have e : a = ⟨b.1 + 1, h1⟩ := Fin.ext hb.symm
      subst e
      simp [ch1, h1]
  | q0 s a => exact Or.inl rfl
  | q s a i =>
    left
    have : i.castSucc.1 + 1 < r + 3 := by rw [Fin.val_castSucc]; omega
    simp only [ch1, dif_pos this]
    rfl
  | x s a => exact Or.inr rfl
  | y s a => exact Or.inl rfl
  | h0 s a => exact Or.inr rfl
  | h s a i =>
    left
    have : i.castSucc.1 + 1 < r + 1 := by rw [Fin.val_castSucc]; omega
    simp only [ch1, dif_pos this]
    rfl

/-- Every vertex has at most three neighbours. -/
theorem degree_le (v : VV K r) : ((G K r).neighborSet v).ncard ≤ 3 := by
  have h : (G K r).neighborSet v ⊆ {ch1 v, ch2 v, par v} := by
    intro u hu
    rcases hu with h | h
    · simp [h.par_eq]
    · rcases h.child with e | e <;> simp [← e]
  refine (Set.ncard_le_ncard h (Set.toFinite _)).trans ?_
  refine (Set.ncard_insert_le _ _).trans ?_
  have := Set.ncard_insert_le (ch2 v) ({par v} : Set (VV K r))
  rw [Set.ncard_singleton] at this
  omega

/-- The cubic lower bound with the degrees, `k ≥ 4`: maximum degree at most three. -/
theorem cubic_degree (k : ℕ) (hk : 4 ≤ k) (p : ℕ) (hp : 1 ≤ p) : ∃ (V : Type) (_ : Fintype V)
    (_ : DecidableEq V) (H : SimpleGraph V) (S T : Finset V), H.IsTree ∧
      (∀ v, (H.neighborSet v).ncard ≤ 3) ∧
      Fintype.card V = (16 * k - 8) * p + (13 * k - 7) ∧
      Reachable H k S T ∧ ∀ M, Route H k M S T → p ^ 3 ≤ M := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 4 := ⟨k - 4, by omega⟩
  obtain ⟨Y, hR, hY⟩ := exists_open (K := 4 * p + 3) (r := r) (m := 3 * p) (by omega)
    (p + 1) (by omega) (by omega) ⟨4 * p, by omega⟩ (by simp only; omega)
  refine ⟨VV (4 * p + 3) r, inferInstance, inferInstance, G _ _, X _ _ (3 * p), Y,
    isTree, degree_le, ?_, hR, ?_⟩
  · rw [card_VV, show 16 * (r + 4) - 8 = 16 * r + 56 by omega,
      show 13 * (r + 4) - 7 = 13 * r + 45 by omega]
    ring
  intro M hM
  obtain ⟨f, hf, f0, fM⟩ := exists_Tr hM
  obtain ⟨u, hu, _, hlen⟩ := lower hf f0 (p := p) hp (by omega) (p + 1) (by omega) (by omega) M
    le_rfl (by
      rw [fM]
      intro h
      exact hY (h _ (by simp only; omega)))
  have h1 : (p + 1 - 1) * (p * (3 * p - 2 * p)) = p ^ 3 := by
    rw [show 3 * p - 2 * p = p by omega, Nat.add_sub_cancel]; ring
  omega

end ValveK

namespace Valve3

variable {K : ℕ}

/-- the first child -/
def ch1 : VV K → VV K
  | Sum.inl i => if h : 0 < K then (if i = 1 then c 0 else n (decide (i = 2)) ⟨0, h⟩ 0) else c 0
  | Sum.inr (s, a, l) => if l = 0 then n s a 1 else if l = 3 then n s a 5 else if l = 5 then n s a 6
      else if h : a.1 + 1 < K then n s ⟨a.1 + 1, h⟩ 0 else n s a 0

/-- the second child -/
def ch2 : VV K → VV K
  | Sum.inl _ => c 2
  | Sum.inr (s, a, l) => if l = 0 then n s a 2 else n s a 4

/-- the third child -/
def ch3 : VV K → VV K
  | Sum.inl _ => c 3
  | Sum.inr (s, a, _) => n s a 3

theorem E.child {u v : VV K} (h : E u v) : u = ch1 v ∨ u = ch2 v ∨ u = ch3 v ∨
    (u = c 0 ∧ v = c 1) := by
  cases h with
  | c0 => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | c2 => exact Or.inr (Or.inl rfl)
  | c3 => exact Or.inr (Or.inr (Or.inl rfl))
  | z s a =>
    left
    have hK : 0 < K := by have := a.2; omega
    rcases pred_cases s a with ⟨h0, h⟩ | ⟨b, hb, h⟩ <;> rw [h]
    · have e : a = ⟨0, hK⟩ := Fin.ext h0
      subst e
      cases s <;> simp [cend, ch1, hK]
    · have h1 : b.1 + 1 < K := by have := a.2; omega
      have e : a = ⟨b.1 + 1, h1⟩ := Fin.ext hb.symm
      subst e
      simp [ch1, h1]
  | q1 s a => left; simp [ch1]
  | q2 s a => right; left; simp [ch2]
  | x s a => right; right; left; rfl
  | h s a => right; left; simp [ch2]
  | y s a => left; simp [ch1]
  | w s a => left; simp [ch1]

/-- Every vertex has at most four neighbours. -/
theorem degree_le (v : VV K) : ((G K).neighborSet v).ncard ≤ 4 := by
  have key : ∃ d : VV K, (G K).neighborSet v ⊆ {ch1 v, ch2 v, ch3 v, d} := by
    by_cases hv : v = c 1
    · refine ⟨c 0, fun u hu => ?_⟩
      rcases hu with h | h
      · exact absurd hv h.ne_root
      · rcases h.child with e | e | e | e
        · simp [← e]
        · simp [← e]
        · simp [← e]
        · simp [e.1]
    · refine ⟨par v, fun u hu => ?_⟩
      rcases hu with h | h
      · simp [h.par_eq]
      · rcases h.child with e | e | e | e
        · simp [← e]
        · simp [← e]
        · simp [← e]
        · exact absurd e.2 hv
  obtain ⟨d, h⟩ := key
  refine (Set.ncard_le_ncard h (Set.toFinite _)).trans ?_
  refine (Set.ncard_insert_le _ _).trans ?_
  have h1 := Set.ncard_insert_le (ch2 v) ({ch3 v, d} : Set (VV K))
  have h2 := Set.ncard_insert_le (ch3 v) ({d} : Set (VV K))
  rw [Set.ncard_singleton] at h2
  omega

/-- The cubic lower bound with the degrees, `k = 3`: maximum degree at most four. -/
theorem cubic_degree (p : ℕ) (hp : 1 ≤ p) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (H : SimpleGraph V) (S T : Finset V), H.IsTree ∧ (∀ v, (H.neighborSet v).ncard ≤ 4) ∧
      Fintype.card V = 56 * p + 46 ∧ Reachable H 3 S T ∧ ∀ M, Route H 3 M S T → p ^ 3 ≤ M := by
  obtain ⟨Y, hR, hY⟩ := exists_open (K := 4 * p + 3) (m := 3 * p) (by omega) (p + 1)
    (by omega) (by omega) ⟨4 * p, by omega⟩ (by simp only; omega)
  refine ⟨VV (4 * p + 3), inferInstance, inferInstance, G _, X _ (3 * p), Y,
    isTree, degree_le, ?_, hR, ?_⟩
  · rw [card_VV]; ring
  intro M hM
  obtain ⟨f, hf, f0, fM⟩ := exists_Tr hM
  obtain ⟨u, hu, _, hlen⟩ := lower hf f0 (p := p) hp (by omega) (p + 1) (by omega) (by omega) M
    le_rfl (by
      rw [fM]
      intro h
      exact hY (h _ (by simp only; omega)))
  have h1 : (p + 1 - 1) * (p * (3 * p - 2 * p)) = p ^ 3 := by
    rw [show 3 * p - 2 * p = p by omega, Nat.add_sub_cancel]; ring
  omega

end Valve3

theorem cube_le {n k p M : ℕ} (h : n ≤ 34 * k * p) (hM : p ^ 3 ≤ M) :
    n ^ 3 ≤ (34 * k) ^ 3 * M :=
  (Nat.pow_le_pow_left h 3).trans ((mul_pow _ _ _).le.trans (Nat.mul_le_mul_left _ hM))

/-- The cubic lower bound for `k ≥ 4` on trees with maximum degree at most three. -/
theorem cubic_degree_three (k : ℕ) (hk : 4 ≤ k) (p : ℕ) (hp : 1 ≤ p) : ∃ (V : Type)
    (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (X Y : Finset V), G.IsTree ∧
      (∀ v, (G.neighborSet v).ncard ≤ 3) ∧ p ≤ Fintype.card V ∧ Fintype.card V ≤ 34 * k * p ∧
      Reachable G k X Y ∧
      ∀ m, Route G k m X Y → p ^ 3 ≤ m ∧ Fintype.card V ^ 3 ≤ (34 * k) ^ 3 * m := by
  obtain ⟨V, i1, i2, G, X, Y, hT, hdeg, hcard, hR, hl⟩ := ValveK.cubic_degree k hk p hp
  have h1 : Fintype.card V ≤ 34 * k * p := by
    rw [hcard]
    calc (16 * k - 8) * p + (13 * k - 7) ≤ 16 * k * p + 13 * k * p :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
            ((by omega : 13 * k - 7 ≤ 13 * k * 1).trans (Nat.mul_le_mul_left _ hp))
      _ = 29 * k * p := by ring
      _ ≤ 34 * k * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h2 : p ≤ Fintype.card V := by
    rw [hcard]
    exact (Nat.le_mul_of_pos_left p (by omega)).trans (Nat.le_add_right _ _)
  exact ⟨V, i1, i2, G, X, Y, hT, hdeg, h2, h1, hR, fun m hm => ⟨hl m hm, cube_le h1 (hl m hm)⟩⟩

/-- The cubic lower bound for `k ≥ 3` on trees with maximum degree at most four. -/
theorem cubic_degree (k : ℕ) (hk : 3 ≤ k) (p : ℕ) (hp : 1 ≤ p) : ∃ (V : Type) (_ : Fintype V)
    (_ : DecidableEq V) (G : SimpleGraph V) (X Y : Finset V), G.IsTree ∧
      (∀ v, (G.neighborSet v).ncard ≤ 4) ∧ p ≤ Fintype.card V ∧ Fintype.card V ≤ 34 * k * p ∧
      Reachable G k X Y ∧
      ∀ m, Route G k m X Y → p ^ 3 ≤ m ∧ Fintype.card V ^ 3 ≤ (34 * k) ^ 3 * m := by
  rcases Nat.lt_or_ge k 4 with h | h
  · obtain rfl : k = 3 := by omega
    obtain ⟨V, i1, i2, G, X, Y, hT, hdeg, hcard, hR, hl⟩ := Valve3.cubic_degree p hp
    have h1 : Fintype.card V ≤ 34 * 3 * p := by omega
    exact ⟨V, i1, i2, G, X, Y, hT, hdeg, by omega, h1, hR,
      fun m hm => ⟨hl m hm, cube_le h1 (hl m hm)⟩⟩
  · obtain ⟨V, i1, i2, G, X, Y, hT, hdeg, h⟩ := cubic_degree_three k h p hp
    exact ⟨V, i1, i2, G, X, Y, hT, fun v => (hdeg v).trans (by omega), h⟩

/-- For this `k`: every reachable pair of `k`-PVCs of every tree on `n` vertices is joined by at
most `C * n ^ d` slides. -/
def FixedBound (k C d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ X Y : Finset V, Reachable G k X Y → ∃ m, m ≤ C * Fintype.card V ^ d ∧ Route G k m X Y

theorem treeBound_iff {C d : ℕ} : TreeBound C d ↔ ∀ k, 2 ≤ k → FixedBound k C d := Iff.rfl

theorem quadraticSuffices_iff {k : ℕ} : QuadraticSuffices k ↔ ∃ C, FixedBound k C 2 := Iff.rfl

theorem real_exponent_aux {k D : ℕ} (hcub : ∀ p : ℕ, 1 ≤ p → ∃ (V : Type) (_ : Fintype V)
    (_ : DecidableEq V) (G : SimpleGraph V) (X Y : Finset V), G.IsTree ∧
      (∀ v, (G.neighborSet v).ncard ≤ D) ∧ p ≤ Fintype.card V ∧ Fintype.card V ≤ 34 * k * p ∧
      Reachable G k X Y ∧
      ∀ m, Route G k m X Y → p ^ 3 ≤ m ∧ Fintype.card V ^ 3 ≤ (34 * k) ^ 3 * m)
    (C e : ℝ) (he : e < 3) :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
      (∀ v, (G.neighborSet v).ncard ≤ D) → ∀ X Y : Finset V, Reachable G k X Y →
        ∃ m : ℕ, (m : ℝ) ≤ C * (Fintype.card V : ℝ) ^ e ∧ Route G k m X Y := by
  intro H
  have hlim : Filter.Tendsto (fun x : ℝ => x ^ (3 - e)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop ((34 * k) ^ 3 * C))
  obtain ⟨p, hp⟩ := exists_nat_ge (max B 1)
  have hp1 : (1 : ℝ) ≤ p := le_trans (le_max_right _ _) hp
  have hp1' : 1 ≤ p := by exact_mod_cast hp1
  obtain ⟨V, i1, i2, G, X, Y, hT, hdeg, hpc, _, hR, hl⟩ := hcub p hp1'
  obtain ⟨l, hle, hroute⟩ := H V G hT hdeg X Y hR
  have h8 : ((Fintype.card V : ℕ) : ℝ) ^ 3 ≤ (34 * k) ^ 3 * l := by
    exact_mod_cast (hl l hroute).2
  have hpx : (p : ℝ) ≤ ((Fintype.card V : ℕ) : ℝ) := by exact_mod_cast hpc
  set x : ℝ := ((Fintype.card V : ℕ) : ℝ) with hx
  have hxpos : 0 < x := by linarith
  have hb := hB x (le_trans (le_trans (le_max_left _ _) hp) hpx)
  have hsplit : x ^ (3 : ℕ) = x ^ (3 - e) * x ^ e := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hpe : 0 < x ^ e := Real.rpow_pos_of_pos hxpos e
  have h9 := mul_lt_mul_of_pos_right hb hpe
  have h10 : (34 * (k : ℝ)) ^ 3 * l ≤ (34 * (k : ℝ)) ^ 3 * (C * x ^ e) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  rw [hsplit] at h8
  linarith [mul_assoc ((34 * (k : ℝ)) ^ 3) C (x ^ e)]

/-- For every `k ≥ 3` no bound `C * n ^ e` with a real exponent `e < 3` holds on the trees with
maximum degree at most four. -/
theorem real_exponent (k : ℕ) (hk : 3 ≤ k) (C e : ℝ) (he : e < 3) :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
      (∀ v, (G.neighborSet v).ncard ≤ 4) → ∀ X Y : Finset V, Reachable G k X Y →
        ∃ m : ℕ, (m : ℝ) ≤ C * (Fintype.card V : ℝ) ^ e ∧ Route G k m X Y :=
  real_exponent_aux (cubic_degree k hk) C e he

/-- For every `k ≥ 4` the same holds on the trees with maximum degree at most three. -/
theorem real_exponent_three (k : ℕ) (hk : 4 ≤ k) (C e : ℝ) (he : e < 3) :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
      (∀ v, (G.neighborSet v).ncard ≤ 3) → ∀ X Y : Finset V, Reachable G k X Y →
        ∃ m : ℕ, (m : ℝ) ≤ C * (Fintype.card V : ℝ) ^ e ∧ Route G k m X Y :=
  real_exponent_aux (cubic_degree_three k hk) C e he

theorem three_le_of_fixedBound {k C d : ℕ} (hk : 3 ≤ k) (h : FixedBound k C d) : 3 ≤ d := by
  by_contra hd
  have hd1 : ((d : ℕ) : ℝ) < 3 := by exact_mod_cast not_le.mp hd
  refine real_exponent k hk C d hd1 fun V _ _ G hT _ X Y hXY => ?_
  obtain ⟨l, hl, hR⟩ := h V G hT X Y hXY
  refine ⟨l, ?_, hR⟩
  rw [Real.rpow_natCast]
  exact_mod_cast hl

/-- For every `k ≥ 3` the least natural exponent of a bound on all trees is three. -/
theorem least_exponent (k : ℕ) (hk : 3 ≤ k) : IsLeast {d : ℕ | ∃ C, FixedBound k C d} 3 :=
  ⟨⟨18, cubicBound k (by omega)⟩, fun _ ⟨_, h⟩ => three_le_of_fixedBound hk h⟩

/-- For bounds with one constant for all `k ≥ 2` the least natural exponent is three. -/
theorem least_exponent_uniform : IsLeast {d : ℕ | ∃ C, TreeBound C d} 3 :=
  ⟨⟨18, cubicBound⟩, fun _ ⟨_, h⟩ => three_le_of_fixedBound le_rfl (h 3 (by omega))⟩

end TreeSlides
