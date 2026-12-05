import Mathlib

/-!
# A discharging bound on the average degree

`G` is a finite simple graph with `2 ≤ deg ≤ 7`. Write `x_k = 1/(10 - k)`,
`s_v = ∑_{u ~ v} x_{d_u}` and `σ_u^v = ∑_{x ~ u, x ≠ v} x_{d_x}`. If `s_v < 1` at every vertex and
`9 (1 - σ_u^v)(1 - σ_v^u) > 1` at every edge, then `∑_v d_v ≤ (223/50) n`.

Proof: discharging with charge `d_v - 223/50`. A vertex of degree 5 sends `27/250`, `9/20`, `6/5` to
its
neighbours of degree 4, 3, 2; a vertex of degree 6 or 7 sends to each neighbour `u` of degree at
most 4
the residual of `u` divided by the number of neighbours of `u` of degree at least 6; a deficient
vertex
of degree 5 sends its excess equally to its neighbours of degree at least 5. Every vertex ends with
nonpositive charge. The per-vertex arithmetic is a fixed list of integer facts (`core_*`, `omega`);
the edge condition enters only through `defic_sigma`, `nbr_of_def` and `refine4`.
-/

namespace EquiangularSeventh.Discharging

/-! ### Integer cores (a fixed list;
`W = 105 n₂ + 120 n₃ + 140 n₄ + 168 n₅ + 210 n₆ + 280 n₇ = 840 s`) -/

theorem core_sink2 (m5 : Nat) (h : m5 ≤ 2) : 1200 * m5 ≤ 2460 := by omega
theorem core_sink3 (m5 : Nat) (h : m5 ≤ 3) : 450 * m5 ≤ 1460 := by omega
theorem core_sink4 (m5 : Nat) (h : m5 ≤ 4) : 108 * m5 ≤ 460 := by omega

theorem core_res2 (m5 m67 : Nat) (_h1 : 1 ≤ m67) (h : m5 + m67 ≤ 2) :
    1230 * m67 + 1200 * m5 ≤ 2460 := by omega
theorem core_res3 (m5 m67 : Nat) (_h1 : 1 ≤ m67) (h : m5 + m67 ≤ 3) :
    1460 * m67 + 1350 * m5 ≤ 4380 := by omega
theorem core_res4 (m5 m67 : Nat) (_h1 : 1 ≤ m67) (h : m5 + m67 ≤ 4) :
    115 * m67 + 108 * m5 ≤ 460 := by omega

theorem core_refine (m2 m3 m4 m5 m6 m7 : Nat) (hd : m2 + m3 + m4 + m5 + m6 + m7 = 4) (h6 : 1 ≤ m6)
    (hW : 105 * m2 + 120 * m3 + 140 * m4 + 168 * m5 + 210 * m6 + 280 * m7 < 630) :
    m6 + m7 = 1 ∧ m5 ≤ 1 := by omega

theorem core_def_split (n2 n3 n4 : Nat) (h : 1200 * n2 + 450 * n3 + 108 * n4 < 540) :
    n2 = 0 ∧ (n3 = 0 ∨ (n3 = 1 ∧ n4 = 0)) := by omega

theorem core_def_sigma (n2 n3 n4 n5 n6 n7 : Nat) (hd : n2 + n3 + n4 + n5 + n6 + n7 = 5)
    (h : 1200 * n2 + 450 * n3 + 108 * n4 < 540) :
    (1 ≤ n5 → 728 ≤ 105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7) ∧
    (1 ≤ n6 → 770 ≤ 105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7) ∧
    (1 ≤ n7 → 840 ≤ 105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7) := by
  obtain ⟨h2, h3⟩ := core_def_split n2 n3 n4 h
  subst h2
  rcases h3 with h3 | ⟨h3, h4⟩
  · subst h3; omega
  · subst h3; subst h4; omega

theorem core_def_h (n2 n3 n4 n5 n6 n7 : Nat) (hd : n2 + n3 + n4 + n5 + n6 + n7 = 5)
    (h : 1200 * n2 + 450 * n3 + 108 * n4 < 540) :
    1 ≤ n5 + n6 + n7 ∧ 540 ≤ 1200 * n2 + 450 * n3 + 108 * n4 + 108 * (n5 + n6 + n7) := by omega

theorem core5 (n2 n3 n4 n5 n6 n7 r : Nat) (hd : n2 + n3 + n4 + n5 + n6 + n7 = 5)
    (hnd : 540 ≤ 1200 * n2 + 450 * n3 + 108 * n4) (hr : r ≤ n5)
    (hs : 1 ≤ r → 105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7 < 728) :
    540 + 108 * r ≤ 1200 * n2 + 450 * n3 + 108 * n4 := by
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · omega
  · have hW := hs hr0
    rcases (by omega : 1 ≤ n2 ∨ (n2 = 0 ∧ 2 ≤ n3) ∨ (n2 = 0 ∧ n3 = 1) ∨ (n2 = 0 ∧ n3 = 0)) with
      h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · omega
    · omega
    · subst h; subst h'
      rcases (by omega : n5 = 1 ∨ 2 ≤ n5) with h5 | h5
      · subst h5; omega
      · omega
    · subst h; subst h'
      rcases (by omega : n5 = 1 ∨ 2 ≤ n5) with h5 | h5
      · subst h5; omega
      · omega

theorem core6a (n2 n3 n4 n5 n6 n7 r : Nat) (hd : n2 + n3 + n4 + n5 + n6 + n7 = 6)
    (hV : 105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7 < 840) (hr : r ≤ n5)
    (hs : 1 ≤ r → 105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7 < 728)
    (hbig : 14280 ≤ 18 * (105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7)) :
    4620 + 324 * r ≤ 3690 * n2 + 1460 * n3 + 1056 * n4 := by
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0
    rcases (by omega : 2 ≤ n2 ∨ n2 = 1 ∨ n2 = 0) with h | h | h
    · omega
    · subst h
      rcases (by omega : 1 ≤ n3 ∨ n3 = 0) with h3 | h3
      · omega
      · subst h3
        rcases (by omega : 4 ≤ n4 ∨ n4 ≤ 3) with h4 | h4
        · omega
        · omega
    · subst h
      rcases (by omega : 4 ≤ n3 ∨ n3 = 3 ∨ n3 = 2 ∨ n3 = 1 ∨ n3 = 0) with h3 | h3 | h3 | h3 | h3
      · omega
      all_goals
        subst h3
        rcases (by omega : n4 = 0 ∨ n4 = 1 ∨ n4 = 2 ∨ n4 = 3 ∨ n4 = 4 ∨ n4 = 5 ∨ 6 ≤ n4) with
          h4 | h4 | h4 | h4 | h4 | h4 | h4 <;> omega
  · have hW := hs hr0
    omega

theorem core6b (n2 n3 n4 n5 n6 n7 r : Nat) (hd : n2 + n3 + n4 + n5 + n6 + n7 = 6)
    (hV : 105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7 < 840) (hr : r ≤ n5)
    (hs : 1 ≤ r → 105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7 < 728)
    (hsmall : 18 * (105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7) < 14280) :
    4620 + 324 * r ≤ 3690 * n2 + 1460 * n3 + 345 * n4 := by
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0
    rcases (by omega : 2 ≤ n2 ∨ n2 = 1 ∨ n2 = 0) with h | h | h
    · omega
    · subst h
      rcases (by omega : 1 ≤ n3 ∨ n3 = 0) with h3 | h3
      · omega
      · subst h3
        rcases (by omega : 4 ≤ n4 ∨ n4 ≤ 3) with h4 | h4
        · omega
        · omega
    · subst h
      rcases (by omega : 4 ≤ n3 ∨ n3 = 3 ∨ n3 = 2 ∨ n3 = 1 ∨ n3 = 0) with h3 | h3 | h3 | h3 | h3
      · omega
      all_goals
        subst h3
        rcases (by omega : n4 = 0 ∨ n4 = 1 ∨ n4 = 2 ∨ n4 = 3 ∨ n4 = 4 ∨ n4 = 5 ∨ 6 ≤ n4) with
          h4 | h4 | h4 | h4 | h4 | h4 | h4 <;> omega
  · have hW := hs hr0
    omega

theorem core7 (n2 n3 n4 n5 n6 n7 r : Nat) (hd : n2 + n3 + n4 + n5 + n6 + n7 = 7)
    (hV : 105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7 < 840) (hr : r ≤ n5)
    (hs : 1 ≤ r → 105 * n2 + 120 * n3 + 140 * n4 + 168 * n5 + 210 * n6 + 280 * n7 < 728) :
    7620 + 324 * r ≤ 3690 * n2 + 1460 * n3 + 345 * n4 := by
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0
    rcases (by omega : 3 ≤ n2 ∨ n2 = 2 ∨ n2 = 1 ∨ n2 = 0) with h | h | h | h
    · omega
    all_goals
      subst h
      rcases (by omega : n3 = 0 ∨ n3 = 1 ∨ n3 = 2 ∨ n3 = 3 ∨ n3 = 4 ∨ n3 = 5 ∨ n3 = 6 ∨ 7 ≤ n3) with
        h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega
  · have hW := hs hr0
    omega

/-! ### Definitions -/

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight `1 / (10 - k)`. -/
def xw (k : ℕ) : ℚ := 1 / (10 - (k : ℚ))

/-- The amounts sent by a vertex of degree 5 to a neighbour of degree 2, 3, 4. -/
def aw (k : ℕ) : ℚ := if k = 2 then 6/5 else if k = 3 then 9/20 else if k = 4 then 27/250 else 0

/-- Lower bounds for what a vertex of degree 6 or 7 sends to a neighbour of degree 2, 3, 4. -/
def L0 (k : ℕ) : ℚ :=
  if k = 2 then 123/100 else if k = 3 then 73/150 else if k = 4 then 23/200 else 0

/-- The refined lower bounds (a vertex of degree 6 with `s ≥ 17/18`). -/
def L1 (k : ℕ) : ℚ :=
  if k = 2 then 123/100 else if k = 3 then 73/150 else if k = 4 then 44/125 else 0

section Defs

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `s_v = ∑_{u ~ v} 1/(10 - d_u)`. -/
def sv (v : V) : ℚ := ∑ u ∈ G.neighborFinset v, xw (G.degree u)

/-- `σ_u^v = ∑_{x ~ u, x ≠ v} 1/(10 - d_x)`. -/
def sigma (u v : V) : ℚ := ∑ w ∈ (G.neighborFinset u).erase v, xw (G.degree w)

/-- Number of neighbours of degree `j`. -/
def cnt (v : V) (j : ℕ) : ℕ := ((G.neighborFinset v).filter (fun u => G.degree u = j)).card

/-- Number of neighbours of degree at least 5. -/
def hcnt (v : V) : ℕ := ((G.neighborFinset v).filter (fun u => 5 ≤ G.degree u)).card

/-- Number of neighbours of degree at least 6. -/
def n67 (v : V) : ℕ := ((G.neighborFinset v).filter (fun u => 6 ≤ G.degree u)).card

/-- What a vertex of degree 5 sends by the first rule. -/
def R1 (v : V) : ℚ := ∑ u ∈ G.neighborFinset v, aw (G.degree u)

/-- A deficient vertex: degree 5, and the first rule sends less than its charge `27/50`. -/
def Deficient (v : V) : Prop := G.degree v = 5 ∧ R1 G v < 27/50

/-- Deficiency is decidable. -/
instance (v : V) : Decidable (Deficient G v) := by
  unfold Deficient
  infer_instance

/-- Number of deficient neighbours. -/
def rcnt (v : V) : ℕ := ((G.neighborFinset v).filter (fun u => Deficient G u)).card

/-- The residual capacity of a vertex of degree at most 4 after the first rule. -/
def res (u : V) : ℚ := ((223 : ℚ) / 50 - G.degree u) - cnt G u 5 * aw (G.degree u)

/-- The transfer from `v` to its neighbour `u`. -/
def tau (v u : V) : ℚ :=
  if G.degree u ≤ 4 then
    (if G.degree v = 5 then aw (G.degree u)
      else if 6 ≤ G.degree v then res G u / n67 G u else 0)
  else if Deficient G v then (27/50 - R1 G v) / hcnt G v else 0

/-- Total sent. -/
def out (v : V) : ℚ := ∑ u ∈ G.neighborFinset v, tau G v u

/-- Total received. -/
def inn (v : V) : ℚ := ∑ u ∈ G.neighborFinset v, tau G u v

/-- The final charge. -/
def final (v : V) : ℚ := (G.degree v : ℚ) - 223/50 - out G v + inn G v

/-- `840 s_v` in integer form. -/
def Wn (v : V) : ℕ :=
  105 * cnt G v 2 + 120 * cnt G v 3 + 140 * cnt G v 4 + 168 * cnt G v 5 + 210 * cnt G v 6 +
    280 * cnt G v 7

/-- `1000 R1_v` in integer form. -/
def Rn (v : V) : ℕ := 1200 * cnt G v 2 + 450 * cnt G v 3 + 108 * cnt G v 4

/-- The hypotheses of Lemma A. -/
structure Hyp : Prop where
  deg : ∀ u, G.degree u = 0 ∨ (2 ≤ G.degree u ∧ G.degree u ≤ 7)
  vtx : ∀ v, sv G v < 1
  edge : ∀ u v, G.Adj u v → 1 < 9 * (1 - sigma G u v) * (1 - sigma G v u)

end Defs

theorem Hyp.le7 {G : SimpleGraph V} [DecidableRel G.Adj] (H : Hyp G) (u : V) : G.degree u ≤ 7 := by
  rcases H.deg u with h | h <;> omega

theorem Hyp.nbr {G : SimpleGraph V} [DecidableRel G.Adj] (H : Hyp G) (v : V) :
    ∀ u ∈ G.neighborFinset v, 2 ≤ G.degree u ∧ G.degree u ≤ 7 := by
  intro u hu
  rcases H.deg u with h | h
  · exfalso
    have hv : v ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v).2 ((G.mem_neighborFinset v u).1 hu).symm
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero] at h
    rw [h] at hv
    simp at hv
  · exact h

/-! ### Values -/

theorem xw_val2 : xw 2 = 1/8 := by norm_num [xw]
theorem xw_val3 : xw 3 = 1/7 := by norm_num [xw]
theorem xw_val4 : xw 4 = 1/6 := by norm_num [xw]
theorem xw_val5 : xw 5 = 1/5 := by norm_num [xw]
theorem xw_val6 : xw 6 = 1/4 := by norm_num [xw]
theorem xw_val7 : xw 7 = 1/3 := by norm_num [xw]

theorem xw_pos {k : ℕ} (hk : k ≤ 7) : 0 < xw k := by
  unfold xw
  have : (k : ℚ) ≤ 7 := by exact_mod_cast hk
  apply div_pos one_pos
  linarith

theorem aw2 : aw 2 = 6/5 := by norm_num [aw]
theorem aw3 : aw 3 = 9/20 := by norm_num [aw]
theorem aw4 : aw 4 = 27/250 := by norm_num [aw]

theorem aw_zero {k : ℕ} (hk : 5 ≤ k) : aw k = 0 := by
  unfold aw
  rw [if_neg (show k ≠ 2 by omega), if_neg (show k ≠ 3 by omega), if_neg (show k ≠ 4 by omega)]

theorem L0_2 : L0 2 = 123/100 := by norm_num [L0]
theorem L0_3 : L0 3 = 73/150 := by norm_num [L0]
theorem L0_4 : L0 4 = 23/200 := by norm_num [L0]
theorem L1_4 : L1 4 = 44/125 := by norm_num [L1]

theorem L0_zero {k : ℕ} (hk : 5 ≤ k) : L0 k = 0 := by
  unfold L0
  rw [if_neg (show k ≠ 2 by omega), if_neg (show k ≠ 3 by omega), if_neg (show k ≠ 4 by omega)]

theorem L1_zero {k : ℕ} (hk : 5 ≤ k) : L1 k = 0 := by
  unfold L1
  rw [if_neg (show k ≠ 2 by omega), if_neg (show k ≠ 3 by omega), if_neg (show k ≠ 4 by omega)]

theorem L1_eq_L0 {k : ℕ} (hk : k ≠ 4) : L1 k = L0 k := by
  unfold L1 L0
  rw [if_neg hk, if_neg hk]

/-! ### Counting -/

section Counting

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Double counting over darts. -/
theorem sum_swap (f : V → V → ℚ) :
    ∑ v, ∑ u ∈ G.neighborFinset v, f v u = ∑ v, ∑ u ∈ G.neighborFinset v, f u v := by
  classical
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ G.Adj v u := fun h'' => h h''.symm
    simp [h, h']

omit [DecidableEq V] in
theorem sum_ite_const (v : V) (p : V → Prop) [DecidablePred p] (c : ℚ) :
    ∑ u ∈ G.neighborFinset v, (if p u then c else 0) =
      ((G.neighborFinset v).filter p).card * c := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq V] in
/-- A sum over the neighbours of a function of the degree, by degree classes. -/
theorem sum_deg (v : V) (hdeg : ∀ u ∈ G.neighborFinset v, 2 ≤ G.degree u ∧ G.degree u ≤ 7)
    (g : ℕ → ℚ) :
    ∑ u ∈ G.neighborFinset v, g (G.degree u) =
      cnt G v 2 * g 2 + cnt G v 3 * g 3 + cnt G v 4 * g 4 + cnt G v 5 * g 5 + cnt G v 6 * g 6 +
        cnt G v 7 * g 7 := by
  classical
  have hmaps : ∀ u ∈ G.neighborFinset v,
      G.degree u ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ) := by
    intro u hu
    have := hdeg u hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps g]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [cnt]
  ring

variable {G}

theorem deg_expand (H : Hyp G) (v : V) :
    G.degree v = cnt G v 2 + cnt G v 3 + cnt G v 4 + cnt G v 5 + cnt G v 6 + cnt G v 7 := by
  have h := sum_deg G v (H.nbr v) (fun _ => (1 : ℚ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
    SimpleGraph.card_neighborFinset_eq_degree] at h
  exact_mod_cast h

theorem Wn_cast (H : Hyp G) (v : V) : (Wn G v : ℚ) = 840 * sv G v := by
  rw [sv, sum_deg G v (H.nbr v) xw, xw_val2, xw_val3, xw_val4, xw_val5, xw_val6, xw_val7]
  simp only [Wn]
  push_cast
  ring

theorem Rn_cast (H : Hyp G) (v : V) : (Rn G v : ℚ) = 1000 * R1 G v := by
  rw [R1, sum_deg G v (H.nbr v) aw, aw2, aw3, aw4, aw_zero (le_refl 5),
    aw_zero (show 5 ≤ 6 by norm_num), aw_zero (show 5 ≤ 7 by norm_num)]
  simp only [Rn]
  push_cast
  ring

theorem hcnt_cast (H : Hyp G) (v : V) :
    (hcnt G v : ℚ) = cnt G v 5 + cnt G v 6 + cnt G v 7 := by
  have h1 : (hcnt G v : ℚ) =
      ∑ u ∈ G.neighborFinset v, (if 5 ≤ G.degree u then (1 : ℚ) else 0) := by
    rw [sum_ite_const G v (fun u => 5 ≤ G.degree u), mul_one]
    rfl
  rw [h1, sum_deg G v (H.nbr v) (fun j => if 5 ≤ j then (1 : ℚ) else 0)]
  norm_num

theorem n67_nat (H : Hyp G) (v : V) : n67 G v = cnt G v 6 + cnt G v 7 := by
  have h1 : (n67 G v : ℚ) =
      ∑ u ∈ G.neighborFinset v, (if 6 ≤ G.degree u then (1 : ℚ) else 0) := by
    rw [sum_ite_const G v (fun u => 6 ≤ G.degree u), mul_one]
    rfl
  rw [sum_deg G v (H.nbr v) (fun j => if 6 ≤ j then (1 : ℚ) else 0)] at h1
  norm_num at h1
  exact_mod_cast h1

omit [DecidableEq V] in
theorem cnt_pos {v w : V} (h : G.Adj v w) : 1 ≤ cnt G v (G.degree w) := by
  classical
  have : 0 < ((G.neighborFinset v).filter (fun u => G.degree u = G.degree w)).card :=
    Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨(G.mem_neighborFinset v w).2 h, rfl⟩⟩
  exact this

omit [DecidableEq V] in
theorem n67_pos {u v : V} (h : G.Adj u v) (hv : 6 ≤ G.degree v) : 1 ≤ n67 G u := by
  classical
  have : 0 < ((G.neighborFinset u).filter (fun w => 6 ≤ G.degree w)).card :=
    Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(G.mem_neighborFinset u v).2 h, hv⟩⟩
  exact this

omit [DecidableEq V] in
theorem rcnt_le (v : V) : rcnt G v ≤ cnt G v 5 := by
  classical
  unfold rcnt cnt
  exact Finset.card_le_card fun u hu => by
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.1⟩

end Counting

/-! ### The edge condition -/

section Edge

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem sigma_eq {u v : V} (h : G.Adj u v) : sigma G u v = sv G u - xw (G.degree v) := by
  rw [sigma, sv, Finset.sum_erase_eq_sub ((G.mem_neighborFinset u v).2 h)]

theorem t_eq {u v : V} (h : G.Adj u v) : 1 - sigma G u v = 1 - sv G u + xw (G.degree v) := by
  rw [sigma_eq h]
  ring

theorem t_pos (H : Hyp G) {u v : V} (h : G.Adj u v) : 0 < 1 - sigma G u v := by
  rw [t_eq h]
  have h1 := H.vtx u
  have h2 := xw_pos (H.le7 v)
  linarith

theorem e_trans {t t' α : ℚ} (ht : 0 < t) (hα : t ≤ α) (hE : 1 < 9 * t * t') :
    1 < 9 * α * t' := by
  have ht' : 0 < t' := by
    by_contra h
    push Not at h
    have h9 : 0 ≤ 9 * t := by linarith
    have : 9 * t * t' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h9 h
    linarith
  have h9 : 9 * t ≤ 9 * α := by linarith
  have : 9 * t * t' ≤ 9 * α * t' := mul_le_mul_of_nonneg_right h9 ht'.le
  linarith

theorem Rn_lt (H : Hyp G) {v : V} (hv : Deficient G v) : Rn G v < 540 := by
  have h1 : (Rn G v : ℚ) < 540 := by
    rw [Rn_cast H v]
    linarith [hv.2]
  exact_mod_cast h1

/-- A deficient vertex has `1 - σ_u^w ≤ 1/3` towards each neighbour `w` of degree at least 5. -/
theorem defic_sigma (H : Hyp G) {u w : V} (hu : Deficient G u) (hadj : G.Adj u w)
    (hw : 5 ≤ G.degree w) : 1 - sigma G u w ≤ 1/3 := by
  have hd := deg_expand H u
  rw [hu.1] at hd
  have hc := core_def_sigma _ _ _ _ _ _ hd.symm (Rn_lt H hu)
  have hpos := cnt_pos (G := G) hadj
  rw [t_eq hadj]
  have hWc := Wn_cast H u
  have hw7 := H.le7 w
  rcases (show G.degree w = 5 ∨ G.degree w = 6 ∨ G.degree w = 7 by omega) with h | h | h
  · rw [h] at hpos ⊢
    have h1 : 728 ≤ Wn G u := hc.1 hpos
    have h2 : (728 : ℚ) ≤ Wn G u := by exact_mod_cast h1
    rw [xw_val5]
    linarith
  · rw [h] at hpos ⊢
    have h1 : 770 ≤ Wn G u := hc.2.1 hpos
    have h2 : (770 : ℚ) ≤ Wn G u := by exact_mod_cast h1
    rw [xw_val6]
    linarith
  · rw [h] at hpos ⊢
    have h1 : 840 ≤ Wn G u := hc.2.2 hpos
    have h2 : (840 : ℚ) ≤ Wn G u := by exact_mod_cast h1
    rw [xw_val7]
    linarith

/-- A neighbour of degree at least 5 of a deficient vertex has `s < 13/15` and is not deficient. -/
theorem nbr_of_def (H : Hyp G) {u w : V} (hu : Deficient G u) (hadj : G.Adj u w)
    (hw : 5 ≤ G.degree w) : sv G w < 13/15 ∧ ¬ Deficient G w := by
  have h1 := defic_sigma H hu hadj hw
  have h0 := t_pos H hadj
  have h2 := e_trans h0 h1 (H.edge u w hadj)
  have key : 1/3 < 1 - sigma G w u := by linarith
  refine ⟨?_, fun hw' => ?_⟩
  · rw [t_eq hadj.symm, hu.1, xw_val5] at key
    linarith
  · have h3 := defic_sigma H hw' hadj.symm (le_of_eq hu.1.symm)
    linarith

theorem def_ratio (H : Hyp G) {v : V} (hv : Deficient G v) :
    0 < (hcnt G v : ℚ) ∧ (27/50 - R1 G v) / hcnt G v ≤ 27/250 := by
  have hd := deg_expand H v
  rw [hv.1] at hd
  have hc := core_def_h _ _ _ _ _ _ hd.symm (Rn_lt H hv)
  have hh := hcnt_cast H v
  have hRc := Rn_cast H v
  have h1 : (1 : ℚ) ≤ cnt G v 5 + cnt G v 6 + cnt G v 7 := by exact_mod_cast hc.1
  have h2' : 540 ≤ Rn G v + 108 * (cnt G v 5 + cnt G v 6 + cnt G v 7) := hc.2
  have h2 : (540 : ℚ) ≤ Rn G v + 108 * (cnt G v 5 + cnt G v 6 + cnt G v 7) := by
    exact_mod_cast h2'
  have hpos : 0 < (hcnt G v : ℚ) := by
    rw [hh]
    linarith
  refine ⟨hpos, ?_⟩
  rw [div_le_iff₀ hpos, hh]
  linarith

theorem rcnt_W (H : Hyp G) {v : V} (hv : 5 ≤ G.degree v) (hr : 1 ≤ rcnt G v) : Wn G v < 728 := by
  have hr' : 0 < ((G.neighborFinset v).filter (fun u => Deficient G u)).card := hr
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hr'
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
  have h := (nbr_of_def H hu.2 hu.1.symm hv).1
  have h2 : (Wn G v : ℚ) < 728 := by
    rw [Wn_cast H v]
    linarith
  exact_mod_cast h2

/-- Next to a vertex of degree 6 with `s ≥ 17/18`, a neighbour of degree 4 has exactly one neighbour
of degree at least 6 and at most one of degree 5. -/
theorem refine4 (H : Hyp G) {v u : V} (hv6 : G.degree v = 6) (hs : 17 / 18 ≤ sv G v)
    (hadj : G.Adj v u) (hu4 : G.degree u = 4) : n67 G u = 1 ∧ cnt G u 5 ≤ 1 := by
  have h0 := t_pos H hadj
  have h1 : 1 - sigma G v u ≤ 2/9 := by
    rw [t_eq hadj, hu4, xw_val4]
    linarith
  have h2 := e_trans h0 h1 (H.edge v u hadj)
  have h3 : 1/2 < 1 - sigma G u v := by linarith
  rw [t_eq hadj.symm, hv6, xw_val6] at h3
  have hW : Wn G u < 630 := by
    have : (Wn G u : ℚ) < 630 := by
      rw [Wn_cast H u]
      linarith
    exact_mod_cast this
  have hd := deg_expand H u
  rw [hu4] at hd
  have hc6 : 1 ≤ cnt G u 6 := by
    have := cnt_pos (G := G) hadj.symm
    rwa [hv6] at this
  have hn := n67_nat H u
  have := core_refine _ _ _ _ _ _ hd.symm hc6 hW
  omega

end Edge

/-! ### Transfers -/

section Transfers

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem tau_sink_out {v : V} (hv : G.degree v ≤ 4) (u : V) : tau G v u = 0 := by
  classical
  have h5 : G.degree v ≠ 5 := by omega
  have h6 : ¬ 6 ≤ G.degree v := by omega
  have hd : ¬ Deficient G v := fun h => h5 h.1
  simp [tau, h5, h6, hd]

omit [DecidableEq V] in
theorem tau_sink_in {v : V} (hv : G.degree v ≤ 4) (u : V) :
    tau G u v = (if G.degree u = 5 then aw (G.degree v) else 0) +
      (if 6 ≤ G.degree u then res G v / n67 G v else 0) := by
  classical
  rw [tau, if_pos hv]
  split_ifs <;> first | (exfalso; omega) | ring

omit [DecidableEq V] in
theorem tau_def_out {v : V} (hv : Deficient G v) (u : V) :
    tau G v u = aw (G.degree u) +
      (if 5 ≤ G.degree u then (27/50 - R1 G v) / hcnt G v else 0) := by
  classical
  by_cases h : G.degree u ≤ 4
  · have h' : ¬ 5 ≤ G.degree u := by omega
    rw [tau, if_pos h, if_pos hv.1, if_neg h']
    ring
  · have h' : 5 ≤ G.degree u := by omega
    rw [tau, if_neg h, if_pos hv, if_pos h', aw_zero h']
    ring

omit [DecidableEq V] in
theorem tau_nd_out {v : V} (hv5 : G.degree v = 5) (hv : ¬ Deficient G v) (u : V) :
    tau G v u = aw (G.degree u) := by
  classical
  by_cases h : G.degree u ≤ 4
  · rw [tau, if_pos h, if_pos hv5]
  · have h' : 5 ≤ G.degree u := by omega
    rw [tau, if_neg h, if_neg hv, aw_zero h']

omit [DecidableEq V] in
theorem tau_high_out {v : V} (hv : 6 ≤ G.degree v) (u : V) :
    tau G v u = if G.degree u ≤ 4 then res G u / n67 G u else 0 := by
  classical
  have h5 : G.degree v ≠ 5 := by omega
  have hd : ¬ Deficient G v := fun h => h5 h.1
  by_cases h : G.degree u ≤ 4
  · rw [tau, if_pos h, if_pos h, if_neg h5, if_pos hv]
  · rw [tau, if_neg h, if_neg h, if_neg hd]

omit [DecidableEq V] in
theorem tau_in_high {v : V} (hv : 5 ≤ G.degree v) (u : V) :
    tau G u v = if Deficient G u then (27/50 - R1 G u) / hcnt G u else 0 := by
  classical
  have h : ¬ G.degree v ≤ 4 := by omega
  rw [tau, if_neg h]

omit [DecidableEq V] in
theorem out_sink {v : V} (hv : G.degree v ≤ 4) : out G v = 0 :=
  Finset.sum_eq_zero fun u _ => tau_sink_out hv u

omit [DecidableEq V] in
theorem inn_sink {v : V} (hv : G.degree v ≤ 4) :
    inn G v = cnt G v 5 * aw (G.degree v) + n67 G v * (res G v / n67 G v) := by
  classical
  classical
  unfold inn
  rw [Finset.sum_congr rfl fun u _ => tau_sink_in hv u, Finset.sum_add_distrib,
    sum_ite_const G v (fun u => G.degree u = 5), sum_ite_const G v (fun u => 6 ≤ G.degree u)]
  rfl

theorem out_def (H : Hyp G) {v : V} (hv : Deficient G v) : out G v = 27/50 := by
  have hpos := (def_ratio H hv).1
  unfold out
  rw [Finset.sum_congr rfl fun u _ => tau_def_out hv u, Finset.sum_add_distrib,
    sum_ite_const G v (fun u => 5 ≤ G.degree u)]
  have e : ((G.neighborFinset v).filter (fun u => 5 ≤ G.degree u)).card = hcnt G v := rfl
  have e2 : ∑ u ∈ G.neighborFinset v, aw (G.degree u) = R1 G v := rfl
  rw [e, e2, mul_div_cancel₀ _ hpos.ne']
  ring

omit [DecidableEq V] in
theorem out_nd {v : V} (hv5 : G.degree v = 5) (hv : ¬ Deficient G v) : out G v = R1 G v :=
  Finset.sum_congr rfl fun u _ => tau_nd_out hv5 hv u

theorem inn_le (H : Hyp G) {v : V} (hv : 5 ≤ G.degree v) : inn G v ≤ 27/250 * rcnt G v := by
  classical
  unfold inn
  calc ∑ u ∈ G.neighborFinset v, tau G u v
      ≤ ∑ u ∈ G.neighborFinset v, (if Deficient G u then (27/250 : ℚ) else 0) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [tau_in_high hv u]
        split_ifs with h
        · exact (def_ratio H h).2
        · exact le_refl _
    _ = 27/250 * rcnt G v := by
        rw [sum_ite_const G v (fun u => Deficient G u)]
        unfold rcnt
        ring

omit [DecidableEq V] in
/-- What a vertex of degree 6 or 7 sends, from below. -/
theorem out_ge {v : V} (hv : 6 ≤ G.degree v) (L : ℕ → ℚ) (hL5 : ∀ j, 5 ≤ j → L j = 0)
    (hL : ∀ u, G.Adj v u → G.degree u ≤ 4 → L (G.degree u) ≤ res G u / n67 G u) :
    ∑ u ∈ G.neighborFinset v, L (G.degree u) ≤ out G v := by
  classical
  unfold out
  refine Finset.sum_le_sum fun u hu => ?_
  rw [tau_high_out hv u]
  have hadj := (G.mem_neighborFinset v u).1 hu
  split_ifs with h
  · exact hL u hadj h
  · exact le_of_eq (hL5 (G.degree u) (by omega))

theorem sink_lb (H : Hyp G) {v u : V} (hv : 6 ≤ G.degree v) (hadj : G.Adj v u)
    (hu : G.degree u ≤ 4) : L0 (G.degree u) ≤ res G u / n67 G u := by
  have hm : 1 ≤ n67 G u := n67_pos hadj.symm hv
  have hd := deg_expand H u
  have hn := n67_nat H u
  have hsum : cnt G u 5 + n67 G u ≤ G.degree u := by omega
  have hmq : (0 : ℚ) < n67 G u := Nat.cast_pos.2 (by omega)
  rw [le_div_iff₀ hmq]
  have h2 := (H.nbr v u ((G.mem_neighborFinset v u).2 hadj)).1
  rcases (show G.degree u = 2 ∨ G.degree u = 3 ∨ G.degree u = 4 by omega) with h | h | h
  · have c := core_res2 (cnt G u 5) (n67 G u) hm (by omega)
    have cq : (1230 : ℚ) * n67 G u + 1200 * cnt G u 5 ≤ 2460 := by exact_mod_cast c
    rw [res, h, L0_2, aw2]
    push_cast
    linarith
  · have c := core_res3 (cnt G u 5) (n67 G u) hm (by omega)
    have cq : (1460 : ℚ) * n67 G u + 1350 * cnt G u 5 ≤ 4380 := by exact_mod_cast c
    rw [res, h, L0_3, aw3]
    push_cast
    linarith
  · have c := core_res4 (cnt G u 5) (n67 G u) hm (by omega)
    have cq : (115 : ℚ) * n67 G u + 108 * cnt G u 5 ≤ 460 := by exact_mod_cast c
    rw [res, h, L0_4, aw4]
    push_cast
    linarith

theorem sink_lb1 (H : Hyp G) {v u : V} (hv6 : G.degree v = 6) (hs : 17 / 18 ≤ sv G v)
    (hadj : G.Adj v u) (hu : G.degree u ≤ 4) : L1 (G.degree u) ≤ res G u / n67 G u := by
  by_cases h4 : G.degree u = 4
  · obtain ⟨hn, h5⟩ := refine4 H hv6 hs hadj h4
    have h5q : (cnt G u 5 : ℚ) ≤ 1 := by exact_mod_cast h5
    rw [hn, res, h4, L1_4, aw4, Nat.cast_one, div_one]
    push_cast
    linarith
  · rw [L1_eq_L0 h4]
    exact sink_lb H (by omega) hadj hu

theorem sum_L0 (H : Hyp G) (v : V) :
    ∑ u ∈ G.neighborFinset v, L0 (G.degree u) =
      cnt G v 2 * (123/100) + cnt G v 3 * (73/150) + cnt G v 4 * (23/200) := by
  rw [sum_deg G v (H.nbr v) L0, L0_2, L0_3, L0_4, L0_zero (le_refl 5),
    L0_zero (show 5 ≤ 6 by norm_num), L0_zero (show 5 ≤ 7 by norm_num)]
  ring

theorem sum_L1 (H : Hyp G) (v : V) :
    ∑ u ∈ G.neighborFinset v, L1 (G.degree u) =
      cnt G v 2 * (123/100) + cnt G v 3 * (73/150) + cnt G v 4 * (44/125) := by
  rw [sum_deg G v (H.nbr v) L1, L1_eq_L0 (show (2 : ℕ) ≠ 4 by norm_num),
    L1_eq_L0 (show (3 : ℕ) ≠ 4 by norm_num), L0_2, L0_3, L1_4, L1_zero (le_refl 5),
    L1_zero (show 5 ≤ 6 by norm_num), L1_zero (show 5 ≤ 7 by norm_num)]
  ring

end Transfers

/-! ### Every vertex ends with nonpositive charge -/

section Final

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Wn_lt_840 (H : Hyp G) (v : V) : Wn G v < 840 := by
  have : (Wn G v : ℚ) < 840 := by
    rw [Wn_cast H v]
    linarith [H.vtx v]
  exact_mod_cast this

theorem final_le (H : Hyp G) (v : V) :
    final G v ≤ if G.degree v = 0 then -(223/50) else 0 := by
  rcases H.deg v with h0 | hdeg
  · have hN : G.neighborFinset v = ∅ := by
      rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree]
      exact h0
    rw [if_pos h0]
    unfold final out inn
    rw [hN, Finset.sum_empty, Finset.sum_empty, h0]
    norm_num
  rw [if_neg (by omega)]
  unfold final
  have hd := deg_expand H v
  rcases (show G.degree v ≤ 4 ∨ G.degree v = 5 ∨ G.degree v = 6 ∨ G.degree v = 7 by omega) with
    h | h | h | h
  · -- degree at most 4
    rw [out_sink h, inn_sink h]
    by_cases hn : n67 G v = 0
    · rw [hn, Nat.cast_zero, zero_mul, add_zero]
      rcases (show G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 by omega) with h' | h' | h'
      · have c := core_sink2 (cnt G v 5) (by omega)
        have cq : (1200 : ℚ) * cnt G v 5 ≤ 2460 := by exact_mod_cast c
        rw [h', aw2]
        push_cast
        linarith
      · have c := core_sink3 (cnt G v 5) (by omega)
        have cq : (450 : ℚ) * cnt G v 5 ≤ 1460 := by exact_mod_cast c
        rw [h', aw3]
        push_cast
        linarith
      · have c := core_sink4 (cnt G v 5) (by omega)
        have cq : (108 : ℚ) * cnt G v 5 ≤ 460 := by exact_mod_cast c
        rw [h', aw4]
        push_cast
        linarith
    · have hq : (n67 G v : ℚ) ≠ 0 := by exact_mod_cast hn
      rw [mul_div_cancel₀ _ hq, res]
      linarith
  · -- degree 5
    have hv5 : 5 ≤ G.degree v := by omega
    by_cases hdef : Deficient G v
    · have hin : inn G v = 0 := by
        unfold inn
        refine Finset.sum_eq_zero fun u hu => ?_
        have hadj := (G.mem_neighborFinset v u).1 hu
        rw [tau_in_high hv5 u, if_neg]
        intro hu'
        exact (nbr_of_def H hdef hadj (le_of_eq hu'.1.symm)).2 hu'
      rw [out_def H hdef, hin, h]
      norm_num
    · have hR : 27/50 ≤ R1 G v := by
        by_contra hc
        push Not at hc
        exact hdef ⟨h, hc⟩
      have hRn : 540 ≤ Rn G v := by
        have : (540 : ℚ) ≤ Rn G v := by
          rw [Rn_cast H v]
          linarith
        exact_mod_cast this
      rw [h] at hd
      have c : 540 + 108 * rcnt G v ≤ Rn G v :=
        core5 _ _ _ _ _ _ _ hd.symm hRn (rcnt_le v) (fun hr => rcnt_W H hv5 hr)
      have cq : (540 : ℚ) + 108 * rcnt G v ≤ Rn G v := by exact_mod_cast c
      have hRc := Rn_cast H v
      have hin := inn_le H hv5
      rw [out_nd h hdef, h]
      push_cast
      linarith
  · -- degree 6
    have hv5 : 5 ≤ G.degree v := by omega
    have hin := inn_le H hv5
    rw [h] at hd
    by_cases hbig : 17/18 ≤ sv G v
    · have hout := out_ge (G := G) (v := v) (by omega) L1 (fun j hj => L1_zero hj)
        (fun u hadj hu => sink_lb1 H h hbig hadj hu)
      rw [sum_L1 H v] at hout
      have hW : 14280 ≤ 18 * Wn G v := by
        have : (14280 : ℚ) ≤ 18 * Wn G v := by
          rw [Wn_cast H v]
          linarith
        exact_mod_cast this
      have c : 4620 + 324 * rcnt G v ≤ 3690 * cnt G v 2 + 1460 * cnt G v 3 + 1056 * cnt G v 4 :=
        core6a _ _ _ _ _ _ _ hd.symm (Wn_lt_840 H v) (rcnt_le v) (fun hr => rcnt_W H hv5 hr) hW
      have cq : (4620 : ℚ) + 324 * rcnt G v ≤
          3690 * cnt G v 2 + 1460 * cnt G v 3 + 1056 * cnt G v 4 := by exact_mod_cast c
      rw [h]
      push_cast
      linarith
    · have hout := out_ge (G := G) (v := v) (by omega) L0 (fun j hj => L0_zero hj)
        (fun u hadj hu => sink_lb H (by omega) hadj hu)
      rw [sum_L0 H v] at hout
      have hW : 18 * Wn G v < 14280 := by
        have : (18 * Wn G v : ℚ) < 14280 := by
          rw [Wn_cast H v]
          push Not at hbig
          linarith
        exact_mod_cast this
      have c : 4620 + 324 * rcnt G v ≤ 3690 * cnt G v 2 + 1460 * cnt G v 3 + 345 * cnt G v 4 :=
        core6b _ _ _ _ _ _ _ hd.symm (Wn_lt_840 H v) (rcnt_le v) (fun hr => rcnt_W H hv5 hr) hW
      have cq : (4620 : ℚ) + 324 * rcnt G v ≤
          3690 * cnt G v 2 + 1460 * cnt G v 3 + 345 * cnt G v 4 := by exact_mod_cast c
      rw [h]
      push_cast
      linarith
  · -- degree 7
    have hv5 : 5 ≤ G.degree v := by omega
    have hin := inn_le H hv5
    rw [h] at hd
    have hout := out_ge (G := G) (v := v) (by omega) L0 (fun j hj => L0_zero hj)
      (fun u hadj hu => sink_lb H (by omega) hadj hu)
    rw [sum_L0 H v] at hout
    have c : 7620 + 324 * rcnt G v ≤ 3690 * cnt G v 2 + 1460 * cnt G v 3 + 345 * cnt G v 4 :=
      core7 _ _ _ _ _ _ _ hd.symm (Wn_lt_840 H v) (rcnt_le v) (fun hr => rcnt_W H hv5 hr)
    have cq : (7620 : ℚ) + 324 * rcnt G v ≤
        3690 * cnt G v 2 + 1460 * cnt G v 3 + 345 * cnt G v 4 := by exact_mod_cast c
    rw [h]
    push_cast
    linarith

theorem sum_le (H : Hyp G) :
    ∑ v, (G.degree v : ℚ) ≤ 223/50 * (univ.filter (fun v => G.degree v ≠ 0)).card := by
  have hswap : ∑ v, out G v = ∑ v, inn G v := sum_swap G (tau G)
  have hfin : ∑ v, final G v ≤ ∑ v, (if G.degree v = 0 then -(223/50 : ℚ) else 0) :=
    Finset.sum_le_sum fun v _ => final_le H v
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hfin
  have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => G.degree v = 0)
  have hcard' : ((univ.filter (fun v => G.degree v = 0)).card : ℚ) +
      (univ.filter (fun v => G.degree v ≠ 0)).card = Fintype.card V := by
    exact_mod_cast hcard
  have e : ∑ v, final G v =
      ∑ v, (G.degree v : ℚ) - 223/50 * Fintype.card V - ∑ v, out G v + ∑ v, inn G v := by
    simp only [final, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  linarith

end Final

/-! ### Lemma A -/

/-- **Lemma A.** A finite simple graph with `2 ≤ deg ≤ 7`, strict vertex test
`∑_{u ~ v} 1/(10 - d_u) < 1` and strict edge test `9 (1 - σ_u^v)(1 - σ_v^u) > 1`, where
`σ_u^v = ∑_{x ~ u, x ≠ v} 1/(10 - d_x)`, has `∑_v d_v ≤ (223/50) n`. -/
theorem lemmaA (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v, 2 ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ 7)
    (hV : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree u) < 1)
    (hE : ∀ u v, G.Adj u v →
      1 < 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℚ) / (10 - G.degree x)) *
        (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℚ) / (10 - G.degree x))) :
    ∑ v, (G.degree v : ℚ) ≤ 223/50 * Fintype.card V := by
  have h := sum_le (G := G) ⟨fun u => Or.inr ⟨hmin u, hmax u⟩, hV, hE⟩
  have h2 : ((univ.filter (fun v => G.degree v ≠ 0)).card : ℚ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith

/-- **Lemma A with isolated vertices allowed:** `∑_v d_v ≤ (223/50) · #{v : d_v ≠ 0}`. -/
theorem lemmaA0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 0 ∨ (2 ≤ G.degree v ∧ G.degree v ≤ 7))
    (hV : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree u) < 1)
    (hE : ∀ u v, G.Adj u v →
      1 < 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℚ) / (10 - G.degree x)) *
        (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℚ) / (10 - G.degree x))) :
    ∑ v, (G.degree v : ℚ) ≤ 223/50 * (univ.filter (fun v => G.degree v ≠ 0)).card :=
  sum_le ⟨hdeg, hV, hE⟩

/-- **Lemma A, edge form:** `2 e ≤ (223/50) n`. -/
theorem lemmaA_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v, 2 ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ 7)
    (hV : ∀ v, ∑ u ∈ G.neighborFinset v, (1 : ℚ) / (10 - G.degree u) < 1)
    (hE : ∀ u v, G.Adj u v →
      1 < 9 * (1 - ∑ x ∈ (G.neighborFinset u).erase v, (1 : ℚ) / (10 - G.degree x)) *
        (1 - ∑ x ∈ (G.neighborFinset v).erase u, (1 : ℚ) / (10 - G.degree x))) :
    (2 * G.edgeFinset.card : ℚ) ≤ 223/50 * Fintype.card V := by
  have h := lemmaA G hmin hmax hV hE
  have e := G.sum_degrees_eq_twice_card_edges
  have e' : ∑ v, (G.degree v : ℚ) = 2 * G.edgeFinset.card := by exact_mod_cast e
  linarith

end EquiangularSeventh.Discharging
