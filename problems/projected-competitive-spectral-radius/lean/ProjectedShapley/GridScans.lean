import ProjectedShapley.ConeProjection

/-! # Literal nearest-neighbor table passes with exact evaluation counts -/

namespace ProjectedShapley

variable {Y A B R : Type*}

structure NearestState (Y R : Type*) where
  index : Y
  score : R
  evaluated : ℕ

/-- Visit each candidate once, using the cached current score and retaining the first tie. -/
def scanNearest (value : Y → R) (lt : R → R → Bool) (first : Y) (rest : List Y) :
    NearestState Y R :=
  rest.foldl (fun s y =>
    let k := value y
    if lt k s.score then ⟨y, k, s.evaluated + 1⟩
    else ⟨s.index, s.score, s.evaluated + 1⟩) ⟨first, value first, 1⟩

theorem scanNearest_correct (value : Y → ℝ) (lt : ℝ → ℝ → Bool)
    (h : ∀ x y, lt x y = true ↔ x < y) (first : Y) (rest : List Y) :
    let s := scanNearest value lt first rest
    s.index ∈ first :: rest ∧ s.score = value s.index ∧
      (∀ y ∈ first :: rest, s.score ≤ value y) ∧ s.evaluated = (first :: rest).length := by
  let F (s : NearestState Y ℝ) (y : Y) : NearestState Y ℝ :=
    if lt (value y) s.score then ⟨y, value y, s.evaluated + 1⟩
    else ⟨s.index, s.score, s.evaluated + 1⟩
  have loop (rest : List Y) (s : NearestState Y ℝ) (hs : s.score = value s.index) :
      let t := rest.foldl F s
      t.index ∈ s.index :: rest ∧ t.score = value t.index ∧
        (∀ y ∈ s.index :: rest, t.score ≤ value y) ∧ t.evaluated = s.evaluated + rest.length := by
    induction rest generalizing s with
    | nil => simp [hs]
    | cons y rest ih =>
      rw [List.foldl_cons]
      by_cases hy : lt (value y) s.score = true
      · have he : F s y = ⟨y, value y, s.evaluated + 1⟩ := if_pos hy
        rw [he]
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih ⟨y, value y, s.evaluated + 1⟩ rfl
        refine ⟨List.mem_cons_of_mem _ h₁, h₂, fun z hz => ?_, by
          simpa only [List.length_cons, Nat.add_right_comm, Nat.add_assoc,
            Nat.succ_eq_add_one] using h₄⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (h₃ y (List.mem_cons_self)).trans (hs ▸ ((h _ _).mp hy).le)
        · exact h₃ z hz
      · have he : F s y = ⟨s.index, s.score, s.evaluated + 1⟩ := if_neg hy
        rw [he]
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih ⟨s.index, s.score, s.evaluated + 1⟩ hs
        refine ⟨?_, h₂, fun z hz => ?_, by
          simpa only [List.length_cons, Nat.add_right_comm, Nat.add_assoc,
            Nat.succ_eq_add_one] using h₄⟩
        · rcases List.mem_cons.mp h₁ with e | p
          · exact List.mem_cons.mpr (Or.inl e)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ p)
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact h₃ s.index List.mem_cons_self
          · rcases List.mem_cons.mp hz with rfl | hz
            · have hsle : s.score ≤ value z := le_of_not_gt fun hgt => hy ((h _ _).mpr hgt)
              exact (h₃ _ List.mem_cons_self).trans (hs ▸ hsle)
            · exact h₃ z (List.mem_cons_of_mem _ hz)
  unfold scanNearest
  simpa only [List.length_cons, Nat.add_comm] using loop rest ⟨first, value first, 1⟩ rfl

/-- One value entry per grid state and action pair. -/
def gridRows (nodes : List Y) (as : List A) (bs : List B) : List (Y × A × B) :=
  nodes.flatMap fun y => as.flatMap fun a => bs.map fun b => (y, a, b)

theorem gridRows_length (nodes : List Y) (as : List A) (bs : List B) :
    (gridRows nodes as bs).length = nodes.length * (as.length * bs.length) := by
  have h (y : Y) : (as.flatMap fun a => bs.map fun b => (y, a, b)).length =
      as.length * bs.length := by
    induction as with
    | nil => simp
    | cons a as ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  induction nodes with
  | nil => simp [gridRows]
  | cons y nodes ih =>
    change ((as.flatMap fun a => bs.map fun b => (y, a, b)) ++ gridRows nodes as bs).length = _
    simp only [List.length_append, h y, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Build the actual cached successor index and reward for every row. -/
def cacheSuccessors (first : Y) (rest : List Y) (as : List A) (bs : List B)
    (value : Y → A → B → Y → R) (lt : R → R → Bool) (gain : Y → A → B → R) :
    List (Y × A × B × Y × R × ℕ) :=
  (gridRows (first :: rest) as bs).map fun (y, a, b) =>
    let s := scanNearest (value y a b) lt first rest
    (y, a, b, s.index, gain y a b, s.evaluated)

theorem cacheSuccessors_exact_counts (first : Y) (rest : List Y) (as : List A) (bs : List B)
    (value : Y → A → B → Y → ℝ) (lt : ℝ → ℝ → Bool)
    (h : ∀ x y, lt x y = true ↔ x < y) (gain : Y → A → B → ℝ) :
    let result := cacheSuccessors first rest as bs value lt gain
    let q := as.length * bs.length
    let N := (first :: rest).length
    result.length = q * N ∧
      (result.map fun p => p.2.2.2.2.2).sum = q * N ^ 2 := by
  intro result q N
  have hlen : result.length = q * N := by
    dsimp only [result, cacheSuccessors, q, N]
    rw [List.length_map, gridRows_length, mul_comm]
  constructor
  · exact hlen
  · have hc : ∀ p ∈ result, p.2.2.2.2.2 = N := by
      rintro _ hp
      obtain ⟨⟨y, a, b⟩, _, rfl⟩ := List.mem_map.mp hp
      exact (scanNearest_correct (value y a b) lt h first rest).2.2.2
    have hrep : (result.map fun p => p.2.2.2.2.2) = List.replicate result.length N :=
      List.eq_replicate_iff.mpr ⟨by simp, by
        rintro t ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        exact hc p hp⟩
    rw [hrep, List.sum_replicate, hlen]
    simp [pow_two, Nat.mul_assoc]

/-- Every cached row uses its original reward and a minimizing successor index. -/
theorem cachedSuccessors_sound (first : Y) (rest : List Y) (as : List A) (bs : List B)
    (value : Y → A → B → Y → ℝ) (lt : ℝ → ℝ → Bool)
    (h : ∀ x y, lt x y = true ↔ x < y) (gain : Y → A → B → ℝ)
    {y : Y} {a : A} {b : B} {z : Y} {r : ℝ} {n : ℕ}
    (hz : (y, a, b, z, r, n) ∈ cacheSuccessors first rest as bs value lt gain) :
    z ∈ first :: rest ∧ r = gain y a b ∧ ∀ w ∈ first :: rest, value y a b z ≤ value y a b w := by
  obtain ⟨⟨u, c, d⟩, _, hrow⟩ := List.mem_map.mp hz
  simp only [Prod.mk.injEq] at hrow
  obtain ⟨rfl, rfl, rfl, e, hr, _⟩ := hrow
  obtain ⟨h₁, h₂, h₃, _⟩ := scanNearest_correct (value u c d) lt h first rest
  exact ⟨e ▸ h₁, hr.symm, fun w hw => e ▸ (h₂ ▸ (h₃ w hw))⟩

/-- One sweep forms a single continuation candidate from each cached row. -/
def sweepCandidates [Add R] (rows : List (Y × A × B × Y × R × ℕ)) (w : Y → R) :
    List (Y × A × B × R) :=
  rows.map fun (y, a, b, z, r, _) => (y, a, b, r + w z)

theorem sweepCandidates_count [Add R] (rows : List (Y × A × B × Y × R × ℕ)) (w : Y → R) :
    (sweepCandidates rows w).length = rows.length := by
  simp [sweepCandidates]

/-- The prescribed positive horizon achieves the stated mesh and diameter precision. -/
theorem grid_precision_of_horizon {h D ε : ℝ} (hn : h < ε) {n : ℕ} (hpos : 0 < n)
    (horizon : D / (ε - h) ≤ n) : h + D / (n : ℝ) ≤ ε := by
  have hp : 0 < ε - h := sub_pos.mpr hn
  have hcast : (0 : ℝ) < n := by exact_mod_cast hpos
  have hd := (div_le_iff₀ hp).mp horizon
  have hle := (div_le_iff₀ hcast).mpr (by simpa only [mul_comm] using hd)
  linarith

end ProjectedShapley
