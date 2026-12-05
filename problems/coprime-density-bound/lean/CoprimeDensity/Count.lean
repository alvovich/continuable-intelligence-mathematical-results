import CoprimeDensity.Poly

/-!
# The uncovered density

The density of the uncovered integers satisfies an inequality of the form of the recurrence.
-/

set_option autoImplicit false

open Finset

namespace CoprimeDensity

/-- Shifts by a period do not change the number of elements in a class. -/
theorem card_class_le {L m Q a j : ℕ} {p : ℕ → Prop} [DecidablePred p] (hL : 0 < L) (hm : m ∣ L)
    (hm1 : 1 < m) (hQ : m.Coprime Q) (hp : ∀ x y, x ≡ y [MOD Q] → p x → p y)
    (hpL : ∀ x y, x ≡ y [MOD L] → p x → p y) :
    #{x ∈ range L | x ≡ j [MOD m] ∧ p x} ≤ #{x ∈ range L | x ≡ a [MOD m] ∧ p x} := by
  obtain ⟨q, hq⟩ : ∃ q, Q * q ≡ 1 [MOD m] := by
    obtain ⟨q, -, hq⟩ := Nat.exists_mul_mod_eq_one_of_coprime hQ.symm hm1
    exact ⟨q, by rw [Nat.ModEq, hq, Nat.mod_eq_of_lt hm1]⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Q * (q * (a + (m - 1) * j)) := ⟨_, rfl⟩
  have hsQ : s ≡ 0 [MOD Q] := by
    rw [hs]
    exact (Nat.modEq_zero_iff_dvd).2 (dvd_mul_right _ _)
  have hsm : j + s ≡ a [MOD m] := by
    have h1 : s ≡ 1 * (a + (m - 1) * j) [MOD m] := by
      rw [hs, ← mul_assoc]
      exact hq.mul_right _
    have h2 : j + 1 * (a + (m - 1) * j) = a + m * j := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    have h3 := (Nat.ModEq.refl j).add h1
    rw [h2] at h3
    refine h3.trans ?_
    simp [Nat.ModEq]
  refine card_le_card_of_injOn (fun x => (x + s) % L) ?_ ?_
  · intro x hx
    have hx' : x ∈ {x ∈ range L | x ≡ j [MOD m] ∧ p x} := hx
    rw [mem_filter, mem_range] at hx'
    obtain ⟨-, h2, h3⟩ := hx'
    have e1 : (x + s) % L ≡ x + s [MOD L] := Nat.mod_modEq _ _
    have goal : (x + s) % L ∈ {x ∈ range L | x ≡ a [MOD m] ∧ p x} := by
      rw [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ hL, ?_, ?_⟩
      · exact (e1.of_dvd hm).trans ((h2.add_right s).trans hsm)
      · refine hpL _ _ e1.symm (hp x _ ?_ h3)
        exact ((Nat.ModEq.refl x).add hsQ).symm
    exact goal
  · intro x hx y hy hxy
    have hx' : x ∈ {x ∈ range L | x ≡ j [MOD m] ∧ p x} := hx
    have hy' : y ∈ {x ∈ range L | x ≡ j [MOD m] ∧ p x} := hy
    rw [mem_filter, mem_range] at hx' hy'
    have h1 : x + s ≡ y + s [MOD L] := hxy
    have h2 := h1.add_right_cancel'
    exact Nat.ModEq.eq_of_lt_of_lt h2 hx'.1 hy'.1

/-- A class and a periodic set with a coprime period are independent. -/
theorem card_class {L m Q a : ℕ} {p : ℕ → Prop} [DecidablePred p] (hL : 0 < L) (hm : m ∣ L)
    (hm1 : 1 < m) (hQ : m.Coprime Q) (hp : ∀ x y, x ≡ y [MOD Q] → p x → p y)
    (hpL : ∀ x y, x ≡ y [MOD L] → p x → p y) :
    m * #{x ∈ range L | x ≡ a [MOD m] ∧ p x} = #{x ∈ range L | p x} := by
  have hm0 : 0 < m := by omega
  have h1 : #{x ∈ range L | p x} =
      ∑ j ∈ range m, #{x ∈ {x ∈ range L | p x} | x % m = j} :=
    card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ hm0))
  have h2 : ∀ j ∈ range m, #{x ∈ {x ∈ range L | p x} | x % m = j} =
      #{x ∈ range L | x ≡ a [MOD m] ∧ p x} := by
    intro j hj
    have e : {x ∈ {x ∈ range L | p x} | x % m = j} = {x ∈ range L | x ≡ j [MOD m] ∧ p x} := by
      rw [filter_filter]
      refine filter_congr fun x _ => ?_
      rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hj), and_comm]
    rw [e]
    exact le_antisymm (card_class_le hL hm hm1 hQ hp hpL) (card_class_le hL hm hm1 hQ hp hpL)
  rw [h1, sum_congr rfl h2, sum_const, card_range, smul_eq_mul]

/-- The density of the integers that are not covered by the classes with moduli in `F`. -/
def uncovered (L : ℕ) (r : ℕ → ℕ) (F : Finset ℕ) : ℚ :=
  (#{x ∈ range L | ∀ m ∈ F, ¬ x ≡ r m [MOD m]} : ℚ) / L

theorem uncovered_nonneg (L : ℕ) (r : ℕ → ℕ) (F : Finset ℕ) : 0 ≤ uncovered L r F := by
  unfold uncovered
  positivity

theorem uncovered_empty {L : ℕ} (hL : 0 < L) (r : ℕ → ℕ) : uncovered L r ∅ = 1 := by
  unfold uncovered
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  simp [hL']

/-- The inequality for the uncovered density. -/
theorem uncovered_insert {L : ℕ} (hL : 0 < L) (r : ℕ → ℕ) {F : Finset ℕ} {m : ℕ}
    (hdvd : ∀ n ∈ insert m F, n ∣ L) (hm1 : 1 < m) :
    uncovered L r F - 1 / m * uncovered L r (coprimeTo F m) ≤ uncovered L r (insert m F) := by
  have hm : m ∣ L := hdvd m (mem_insert_self _ _)
  have hm0 : 0 < m := by omega
  have hcount := card_class (L := L) (m := m) (Q := ∏ n ∈ coprimeTo F m, n) (a := r m)
    (p := fun x => ∀ n ∈ coprimeTo F m, ¬ x ≡ r n [MOD n]) hL hm hm1
    (Nat.Coprime.prod_right fun n hn => (mem_filter.1 hn).2)
    (fun x y hxy hx n hn h => hx n hn ((hxy.of_dvd (dvd_prod_of_mem _ hn)).trans h))
    (fun x y hxy hx n hn h => hx n hn ((hxy.of_dvd (hdvd n
      (mem_insert_of_mem (coprimeTo_subset F m hn)))).trans h))
  have hle : #{x ∈ range L | ∀ n ∈ F, ¬ x ≡ r n [MOD n]} ≤
      #{x ∈ range L | ∀ n ∈ insert m F, ¬ x ≡ r n [MOD n]} +
        #{x ∈ range L | x ≡ r m [MOD m] ∧ ∀ n ∈ coprimeTo F m, ¬ x ≡ r n [MOD n]} := by
    refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
    rw [mem_filter] at hx
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : x ≡ r m [MOD m]
    · exact Or.inr ⟨hx.1, h, fun n hn => hx.2 n (coprimeTo_subset F m hn)⟩
    · refine Or.inl ⟨hx.1, fun n hn => ?_⟩
      rcases mem_insert.1 hn with rfl | hn
      · exact h
      · exact hx.2 n hn
  unfold uncovered
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm0
  have hcount' : (m : ℚ) * (#{x ∈ range L | x ≡ r m [MOD m] ∧
      ∀ n ∈ coprimeTo F m, ¬ x ≡ r n [MOD n]} : ℚ) =
      (#{x ∈ range L | ∀ n ∈ coprimeTo F m, ¬ x ≡ r n [MOD n]} : ℚ) := by exact_mod_cast hcount
  have hle' : (#{x ∈ range L | ∀ n ∈ F, ¬ x ≡ r n [MOD n]} : ℚ) ≤
      (#{x ∈ range L | ∀ n ∈ insert m F, ¬ x ≡ r n [MOD n]} : ℚ) +
        (#{x ∈ range L | x ≡ r m [MOD m] ∧ ∀ n ∈ coprimeTo F m, ¬ x ≡ r n [MOD n]} : ℚ) := by
    exact_mod_cast hle
  rw [← hcount', one_div, mul_div_assoc, inv_mul_cancel_left₀ hm'.ne', ← sub_div]
  gcongr
  linarith

theorem lcm_pos {M : Finset ℕ} (hM : ∀ m ∈ M, 1 < m) : 0 < M.lcm id := by
  rw [Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨m, hm, h⟩
  have := hM m hm
  simp only [id_eq] at h
  omega

/-- The density is the complement of the uncovered density. -/
theorem density_eq {M : Finset ℕ} (hM : ∀ m ∈ M, 1 < m) (r : ℕ → ℕ) :
    density M r = 1 - uncovered (M.lcm id) r M := by
  have hL := lcm_pos hM
  have hL' : (0 : ℚ) < ((M.lcm id : ℕ) : ℚ) := by exact_mod_cast hL
  have h := card_filter_add_card_filter_not (s := range (M.lcm id))
    (fun x => ∃ m ∈ M, x ≡ r m [MOD m])
  have e : {x ∈ range (M.lcm id) | ¬ ∃ m ∈ M, x ≡ r m [MOD m]} =
      {x ∈ range (M.lcm id) | ∀ m ∈ M, ¬ x ≡ r m [MOD m]} :=
    filter_congr fun x _ => by push Not; rfl
  rw [e, card_range] at h
  have h' : (#{x ∈ range (M.lcm id) | ∃ m ∈ M, x ≡ r m [MOD m]} : ℚ) +
      (#{x ∈ range (M.lcm id) | ∀ m ∈ M, ¬ x ≡ r m [MOD m]} : ℚ) = ((M.lcm id : ℕ) : ℚ) := by
    exact_mod_cast h
  unfold density uncovered
  rw [eq_sub_iff_add_eq, ← add_div, h', div_self hL'.ne']

end CoprimeDensity
