import Mathlib

/-!
# Weighted colourings of rooted trees

Let `η * η = 0` and give the colours `0, 1, 2` the values `-2 η`, `1 + η`, `-1 + η`, all other
colours the value `0`. The sum of the values is `0`.
-/

set_option autoImplicit false

namespace SubdividedTrees

open Finset

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The value of a colour. -/
def val (η : R) (i : Fin N) : R :=
  if (i : ℕ) = 0 then -2 * η else if (i : ℕ) = 1 then 1 + η else if (i : ℕ) = 2 then -1 + η else 0

theorem val_eq_zero (η : R) {i : Fin N} (hi : 3 ≤ (i : ℕ)) : val η i = 0 := by
  rw [val, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- A sum over the colours in which only the first three occur. -/
theorem sum_three (hN : 3 ≤ N) (F : Fin N → R) (hF : ∀ j : Fin N, 3 ≤ (j : ℕ) → F j = 0) :
    ∑ j, F j = F ⟨0, by omega⟩ + F ⟨1, by omega⟩ + F ⟨2, by omega⟩ := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h : ∑ j : Fin M, F j.succ.succ.succ = 0 := by
    refine sum_eq_zero fun j _ => hF _ ?_
    simp only [Fin.val_succ]
    omega
  rw [h, add_zero, ← add_assoc]
  rfl

theorem sum_val (hN : 3 ≤ N) (η : R) : ∑ j : Fin N, val η j = 0 := by
  rw [sum_three hN _ fun j hj => val_eq_zero η hj]
  simp only [val, if_true]
  norm_num
  ring

/-- The sum of the values of the colours different from two given ones. -/
def both (η : R) (i j : Fin N) : R := ∑ c : Fin N, if c ≠ i ∧ c ≠ j then val η c else 0

theorem both_eq (hN : 3 ≤ N) (η : R) (i j : Fin N) :
    both η i j = -val η i - val η j + if i = j then val η i else 0 := by
  have h1 : ∀ c : Fin N, (if c ≠ i ∧ c ≠ j then val η c else 0) =
      val η c - (if c = i then val η i else 0) - (if c = j then val η j else 0) +
        if c = i then (if i = j then val η i else 0) else 0 := by
    intro c
    by_cases hi : c = i
    · subst hi
      by_cases hj : c = j
      · subst hj
        simp
      · simp [hj]
    · by_cases hj : c = j
      · subst hj
        simp [hi]
      · simp [hi, hj]
  rw [both, sum_congr rfl fun c _ => h1 c]
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  rw [sum_val hN]
  ring

/-- The transfer through a subdivided edge. -/
theorem transfer_eq (hN : 3 ≤ N) (η : R) (φ : Fin N → R) (i : Fin N) :
    ∑ j, φ j * both η j i = -val η i * ∑ j, φ j - ∑ j, val η j * φ j + val η i * φ i := by
  have h1 : ∀ j : Fin N, φ j * both η j i =
      -val η i * φ j - val η j * φ j + if j = i then val η i * φ i else 0 := by
    intro j
    rw [both_eq hN]
    by_cases h : j = i
    · subst h
      simp only [if_true]
      ring
    · rw [if_neg h, if_neg h]
      ring
  rw [sum_congr rfl fun j _ => h1 j]
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  rw [← mul_sum]

/-- The factor of a colour: `B`, `1 - 2 η A`, `1 + 2 η A`. -/
def factor (η A B : R) (i : Fin N) : R :=
  if (i : ℕ) = 0 then B else if (i : ℕ) = 1 then 1 - 2 * η * A else 1 + 2 * η * A

theorem val_zero (η : R) (h : 0 < N) : val η (⟨0, h⟩ : Fin N) = -2 * η := by simp [val]

theorem val_one (η : R) (h : 1 < N) : val η (⟨1, h⟩ : Fin N) = 1 + η := by simp [val]

theorem val_two (η : R) (h : 2 < N) : val η (⟨2, h⟩ : Fin N) = -1 + η := by simp [val]

theorem factor_zero (η A B : R) (h : 0 < N) : factor η A B (⟨0, h⟩ : Fin N) = B := by simp [factor]

theorem factor_one (η A B : R) (h : 1 < N) : factor η A B (⟨1, h⟩ : Fin N) = 1 - 2 * η * A := by
  simp [factor]

theorem factor_two (η A B : R) (h : 2 < N) : factor η A B (⟨2, h⟩ : Fin N) = 1 + 2 * η * A := by
  simp [factor]

/-- The transfer of a weight `s x_j factor(A, B)`. -/
theorem transfer_weight (hN : 3 ≤ N) {η : R} (hη : η * η = 0) (s A B : R) {i : Fin N}
    (hi : (i : ℕ) < 3) :
    ∑ j, s * val η j * factor η A B j * both η j i = -s * factor η (A + B) 2 i := by
  rw [transfer_eq hN]
  rw [sum_three hN (fun j => s * val η j * factor η A B j) fun j hj => by
      rw [val_eq_zero η hj]; ring,
    sum_three hN (fun j => val η j * (s * val η j * factor η A B j)) fun j hj => by
      rw [val_eq_zero η hj]; ring]
  simp only [val_zero, val_one, val_two, factor_zero, factor_one, factor_two]
  obtain ⟨m, hm⟩ := i
  have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by
    have : m < 3 := hi
    omega
  rcases hm3 with rfl | rfl | rfl
  · rw [val_zero, factor_zero, factor_zero]
    linear_combination (2 * s - 4 * B * s) * hη
  · rw [val_one, factor_one, factor_one]
    linear_combination (-3 * s - 2 * B * s + 8 * A * s - 2 * η * A * s) * hη
  · rw [val_two, factor_two, factor_two]
    linear_combination (-3 * s - 2 * B * s + 8 * A * s + 2 * η * A * s) * hη

/-- The weight of a colour at the vertex `w`; the vertex `0` carries two leaves. -/
def weight (η : R) (s A B : ℕ → R) (w : ℕ) (i : Fin N) : R :=
  s w * val η i ^ (if w = 0 then 3 else 1) * factor η (A w) (if w = 0 then 1 else B w) i

theorem weight_eq_zero (η : R) (s A B : ℕ → R) (w : ℕ) {i : Fin N} (hi : 3 ≤ (i : ℕ)) :
    weight η s A B w i = 0 := by
  rw [weight, val_eq_zero η hi]
  split_ifs <;> simp

/-- The factor of a child is absorbed by the parameters of the parent. -/
theorem merge_weight {η : R} (hη : η * η = 0) (s A B : ℕ → R) (w : ℕ) (u a : R) (i : Fin N) :
    weight η s A B w i * (-u * factor η a 2 i) =
      weight η (Function.update s w (-(s w * u))) (Function.update A w (A w + a))
        (Function.update B w (2 * B w)) w i := by
  rcases Nat.lt_or_ge (i : ℕ) 3 with hi | hi
  · simp only [weight, Function.update_self]
    obtain ⟨m, hm⟩ := i
    have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by
      have : m < 3 := hi
      omega
    by_cases hw : w = 0
    · rw [if_pos hw, if_pos hw, if_pos hw]
      rcases hm3 with rfl | rfl | rfl
      · rw [val_zero, factor_zero, factor_zero, factor_zero]
        linear_combination (s w * u * 8 * η) * hη
      · rw [val_one, factor_one, factor_one, factor_one]
        linear_combination (-(s w * u) * (4 * a * A w + 12 * η * a * A w +
          12 * η ^ 2 * a * A w + 4 * η ^ 3 * a * A w)) * hη
      · rw [val_two, factor_two, factor_two, factor_two]
        linear_combination (-(s w * u) * (-4 * a * A w + 12 * η * a * A w -
          12 * η ^ 2 * a * A w + 4 * η ^ 3 * a * A w)) * hη
    · rw [if_neg hw, if_neg hw, if_neg hw]
      rcases hm3 with rfl | rfl | rfl
      · rw [val_zero, factor_zero, factor_zero, factor_zero]
        ring
      · rw [val_one, factor_one, factor_one, factor_one]
        linear_combination (-(s w * u) * (4 * a * A w + 4 * η * a * A w)) * hη
      · rw [val_two, factor_two, factor_two, factor_two]
        linear_combination (-(s w * u) * (-4 * a * A w + 4 * η * a * A w)) * hη
  · rw [weight_eq_zero η s A B w hi, weight_eq_zero _ _ _ _ w hi, zero_mul]

/-- The weighted sum over the colourings of the vertices `0, …, t`. -/
def total (N : ℕ) (η : R) (par : ℕ → ℕ) (hpar : ∀ k, par k ≤ k) (t : ℕ) (s A B : ℕ → R) : R :=
  ∑ κ : Fin (t + 1) → Fin N, (∏ w : Fin (t + 1), weight η s A B w (κ w)) *
    ∏ k : Fin t, both η (κ k.succ) (κ ⟨par k, by have := hpar k; omega⟩)

/-- Removing the last vertex. -/
theorem total_succ (hN : 3 ≤ N) {η : R} (hη : η * η = 0) (par : ℕ → ℕ) (hpar : ∀ k, par k ≤ k)
    (t : ℕ) (s A B : ℕ → R) :
    total N η par hpar (t + 1) s A B =
      total N η par hpar t (Function.update s (par t) (-(s (par t) * s (t + 1))))
        (Function.update A (par t) (A (par t) + (A (t + 1) + B (t + 1))))
        (Function.update B (par t) (2 * B (par t))) := by
  have hp : par t < t + 1 := by have := hpar t; omega
  set p : Fin (t + 1) := ⟨par t, hp⟩ with hpdef
  rw [total, ← (Fin.snocEquiv fun _ : Fin (t + 2) => Fin N).sum_comp, Fintype.sum_prod_type,
    sum_comm, total]
  refine sum_congr rfl fun κ _ => ?_
  have h1 : ∀ c : Fin N, (∏ w : Fin (t + 2), weight η s A B w
      ((Fin.snocEquiv fun _ : Fin (t + 2) => Fin N) (c, κ) w)) *
      ∏ k : Fin (t + 1), both η ((Fin.snocEquiv fun _ : Fin (t + 2) => Fin N) (c, κ) k.succ)
        ((Fin.snocEquiv fun _ : Fin (t + 2) => Fin N) (c, κ)
          ⟨par k, by have := hpar k; omega⟩) =
      ((∏ w : Fin (t + 1), weight η s A B w (κ w)) *
        ∏ k : Fin t, both η (κ k.succ) (κ ⟨par k, by have := hpar k; omega⟩)) *
        (s (t + 1) * val η c * factor η (A (t + 1)) (B (t + 1)) c * both η c (κ p)) := by
    intro c
    have e : ∀ w : Fin (t + 1), (Fin.snocEquiv fun _ : Fin (t + 2) => Fin N) (c, κ) w.castSucc =
        κ w := fun w => by simp [Fin.snocEquiv]
    have el : (Fin.snocEquiv fun _ : Fin (t + 2) => Fin N) (c, κ) (Fin.last (t + 1)) = c := by
      simp [Fin.snocEquiv]
    have p1 : ∏ w : Fin (t + 2), weight η s A B w
        ((Fin.snocEquiv fun _ : Fin (t + 2) => Fin N) (c, κ) w) =
        (∏ w : Fin (t + 1), weight η s A B w (κ w)) *
          (s (t + 1) * val η c * factor η (A (t + 1)) (B (t + 1)) c) := by
      rw [Fin.prod_univ_castSucc, el]
      have h5 : weight η s A B (Fin.last (t + 1) : Fin (t + 2)) c =
          s (t + 1) * val η c * factor η (A (t + 1)) (B (t + 1)) c := by
        simp [weight]
      rw [h5]
      congr 1
      exact prod_congr rfl fun w _ => by rw [e w, Fin.val_castSucc]
    have p2 : ∏ k : Fin (t + 1), both η
        ((Fin.snocEquiv fun _ : Fin (t + 2) => Fin N) (c, κ) k.succ)
        ((Fin.snocEquiv fun _ : Fin (t + 2) => Fin N) (c, κ)
          ⟨par k, by have := hpar k; omega⟩) =
        (∏ k : Fin t, both η (κ k.succ) (κ ⟨par k, by have := hpar k; omega⟩)) *
          both η c (κ p) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine prod_congr rfl fun k _ => ?_
        rw [Fin.succ_castSucc, e]
        congr 1
        exact e ⟨par k, by have := hpar k; omega⟩
      · rw [Fin.succ_last, el]
        congr 1
        exact e p
    rw [p1, p2]
    ring
  rw [sum_congr rfl fun c _ => h1 c, ← mul_sum]
  have hmerge : (∏ w : Fin (t + 1), weight η s A B w (κ w)) *
      (∑ c, s (t + 1) * val η c * factor η (A (t + 1)) (B (t + 1)) c * both η c (κ p)) =
      ∏ w : Fin (t + 1), weight η (Function.update s (par t) (-(s (par t) * s (t + 1))))
        (Function.update A (par t) (A (par t) + (A (t + 1) + B (t + 1))))
        (Function.update B (par t) (2 * B (par t))) w (κ w) := by
    rw [← mul_prod_erase univ _ (mem_univ p), ← mul_prod_erase univ
      (fun w : Fin (t + 1) => weight η (Function.update s (par t) (-(s (par t) * s (t + 1))))
        (Function.update A (par t) (A (par t) + (A (t + 1) + B (t + 1))))
        (Function.update B (par t) (2 * B (par t))) w (κ w)) (mem_univ p)]
    have hrest : ∏ w ∈ univ.erase p, weight η s A B w (κ w) = ∏ w ∈ univ.erase p,
        weight η (Function.update s (par t) (-(s (par t) * s (t + 1))))
          (Function.update A (par t) (A (par t) + (A (t + 1) + B (t + 1))))
          (Function.update B (par t) (2 * B (par t))) w (κ w) := by
      refine prod_congr rfl fun w hw => ?_
      have hne : (w : ℕ) ≠ par t := fun h => ne_of_mem_erase hw (Fin.ext h)
      simp only [weight, Function.update_of_ne hne]
    rw [hrest, mul_right_comm]
    congr 1
    have hpv : (p : ℕ) = par t := rfl
    rcases Nat.lt_or_ge (κ p : ℕ) 3 with h | h
    · rw [transfer_weight hN hη _ _ _ h, hpv]
      exact merge_weight hη s A B (par t) (s (t + 1)) (A (t + 1) + B (t + 1)) (κ p)
    · rw [weight_eq_zero _ _ _ _ _ h, weight_eq_zero _ _ _ _ _ h, zero_mul]
  rw [mul_right_comm, hmerge]

/-- The number of children of `w` among the vertices `1, …, t`. -/
def children (par : ℕ → ℕ) (t w : ℕ) : ℕ := #{k ∈ range t | par k = w}

/-- The accumulated parameter. -/
def accum (par : ℕ → ℕ) (t : ℕ) (A B : ℕ → R) : R :=
  ∑ w ∈ range (t + 1), (A w + if w = 0 then 0 else B w * 2 ^ children par t w)

theorem children_succ (par : ℕ → ℕ) (t w : ℕ) :
    children par (t + 1) w = children par t w + if par t = w then 1 else 0 := by
  rw [children, children, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]
    simp
  · rfl

theorem accum_succ (par : ℕ → ℕ) (hpar : ∀ k, par k ≤ k) (t : ℕ) (A B : ℕ → R) :
    accum par (t + 1) A B = accum par t
      (Function.update A (par t) (A (par t) + (A (t + 1) + B (t + 1))))
      (Function.update B (par t) (2 * B (par t))) := by
  have hp : par t ∈ range (t + 1) := by rw [mem_range]; have := hpar t; omega
  have hlast : children par (t + 1) (t + 1) = 0 := by
    rw [children, card_eq_zero, filter_eq_empty_iff]
    intro k hk
    have := hpar k
    have := mem_range.1 hk
    omega
  rw [accum, sum_range_succ, hlast, pow_zero, mul_one, if_neg (Nat.succ_ne_zero t), accum]
  have hterm : ∀ w ∈ range (t + 1),
      (Function.update A (par t) (A (par t) + (A (t + 1) + B (t + 1))) w +
        if w = 0 then 0 else Function.update B (par t) (2 * B (par t)) w * 2 ^ children par t w) =
      (A w + if w = 0 then 0 else B w * 2 ^ children par (t + 1) w) +
        if w = par t then A (t + 1) + B (t + 1) else 0 := by
    intro w _
    rw [children_succ]
    by_cases h : w = par t
    · subst h
      rw [Function.update_self, Function.update_self, if_pos rfl, if_pos rfl]
      by_cases h0 : par t = 0
      · rw [if_pos h0, if_pos h0]
        ring
      · rw [if_neg h0, if_neg h0]
        ring
    · rw [Function.update_of_ne h, Function.update_of_ne h, if_neg h, if_neg (Ne.symm h), add_zero,
        add_zero]
  have hsum : ∑ w ∈ range (t + 1), (if w = par t then A (t + 1) + B (t + 1) else 0) =
      A (t + 1) + B (t + 1) := by
    rw [sum_ite_eq' (range (t + 1)) (par t) fun _ => A (t + 1) + B (t + 1), if_pos hp]
  rw [sum_congr rfl hterm, sum_add_distrib (f := fun w =>
    A w + if w = 0 then 0 else B w * 2 ^ children par (t + 1) w), hsum]

/-- The value of the weighted sum. -/
theorem total_eq (hN : 3 ≤ N) {η : R} (hη : η * η = 0) (par : ℕ → ℕ) (hpar : ∀ k, par k ≤ k)
    (t : ℕ) (s A B : ℕ → R) :
    total N η par hpar t s A B =
      (-1) ^ t * (∏ w ∈ range (t + 1), s w) * (2 * η * (3 - 2 * accum par t A B)) := by
  induction t generalizing s A B with
  | zero =>
    have h1 : total N η par hpar 0 s A B = ∑ i : Fin N, weight η s A B 0 i := by
      rw [total, ← (Equiv.funUnique (Fin 1) (Fin N)).symm.sum_comp]
      refine sum_congr rfl fun i _ => ?_
      simp
    rw [h1, sum_three hN _ fun j hj => weight_eq_zero η s A B 0 hj]
    simp only [weight, val, factor, accum, if_true, one_ne_zero, if_false]
    norm_num
    linear_combination (-6 * η * s 0 - 12 * η * A 0 * s 0) * hη
  | succ t ih =>
    have hp : par t ∈ range (t + 1) := by rw [mem_range]; have := hpar t; omega
    rw [total_succ hN hη, ih, ← accum_succ par hpar, prod_update_of_mem hp]
    have h2 : ∏ w ∈ range (t + 1 + 1), s w = s (t + 1) * (s (par t) *
        ∏ w ∈ range (t + 1) \ {par t}, s w) := by
      rw [prod_range_succ, mul_comm]
      congr 1
      rw [← mul_prod_erase (range (t + 1)) s hp, sdiff_singleton_eq_erase]
    rw [h2, pow_succ]
    ring

end SubdividedTrees
