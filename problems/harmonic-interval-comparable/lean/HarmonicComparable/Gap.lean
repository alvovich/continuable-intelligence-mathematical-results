import HarmonicComparable.DD

set_option autoImplicit false

/-!
# Theorem 10 of the note, gap form

Nodes `x ∈ S`, `|S| = j + 1`, in `(d/2, d]`, pairwise at distance at least `g` and at most `W`,
with `(B + x) mod x^2 ≤ h` for every node, `2 h ≤ d ≤ B`. Then the two inequalities
`2 d^(j+1) < B g^j` and `2^(j+2) (2j+3) W^(j(j+1)) B ≤ d^(j+2)` cannot hold together.

The integers of `dd_core` are `k x = (B + x) / x^2` and `s x = (B + x) mod x^2`. The first
inequality gives `(hL)`: every term of the perturbation is at most `2 / (d g^j)`, the main term
is at least `(j+1) B / d^(j+2)`. The second gives `(hU)`: the common denominator is at most
`W^(j(j+1))`, the main term at most `2^(j+1) (2j+3) B / d^(j+2)`.
-/

namespace HarmonicComparable

open Finset

theorem abs_cast_sub_ge {g x y : ℕ} (h : x < y → x + g ≤ y) (h' : y < x → y + g ≤ x)
    (hne : x ≠ y) : (g : ℚ) ≤ |(x : ℚ) - y| := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : (x : ℚ) + g ≤ y := by exact_mod_cast h hlt
    exact le_abs.2 (Or.inr (by linarith))
  · have : (y : ℚ) + g ≤ x := by exact_mod_cast h' hlt
    exact le_abs.2 (Or.inl (by linarith))

theorem abs_cast_sub_le {W x y : ℕ} (h : y ≤ x + W) (h' : x ≤ y + W) :
    |(x : ℚ) - y| ≤ W := by
  rw [abs_le]
  have h1 : (y : ℚ) ≤ x + W := by exact_mod_cast h
  have h2 : (x : ℚ) ≤ y + W := by exact_mod_cast h'
  constructor <;> linarith

/-- **Theorem 10, gap form.** -/
theorem dd_gap (S : Finset ℕ) (j d h B g W : ℕ) (hcard : S.card = j + 1)
    (hd : ∀ x ∈ S, d < 2 * x ∧ x ≤ d) (hg : 1 ≤ g)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + g ≤ y) (hspan : ∀ x ∈ S, ∀ y ∈ S, y ≤ x + W)
    (hh : 2 * h ≤ d) (hdB : d ≤ B) (hres : ∀ x ∈ S, (B + x) % x ^ 2 ≤ h)
    (hlow : 2 * d ^ (j + 1) < B * g ^ j)
    (hup : 2 ^ (j + 2) * (2 * j + 3) * W ^ (j * (j + 1)) * B ≤ d ^ (j + 2)) : False := by
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hS
  have hd1 : 1 ≤ d := by have := hd x0 hx0; omega
  have hpos : ∀ x ∈ S, 0 < x := fun x hx => by have := hd x hx; omega
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd1
  have hgQ : (0 : ℚ) < g := by exact_mod_cast hg
  -- the integers
  set k : ℕ → ℤ := fun x => (((B + x) / x ^ 2 : ℕ) : ℤ) with hk
  set s : ℕ → ℤ := fun x => (((B + x) % x ^ 2 : ℕ) : ℤ) with hs
  have hkx : ∀ x ∈ S, ((x : ℚ)) ^ 2 * k x = B + x - s x := by
    intro x _
    have e := Nat.div_add_mod (B + x) (x ^ 2)
    simp only [hk, hs, Int.cast_natCast]
    have e' : ((x ^ 2 * ((B + x) / x ^ 2) + (B + x) % x ^ 2 : ℕ) : ℚ) = ((B + x : ℕ) : ℚ) := by
      rw [e]
    push_cast at e'
    linarith
  have hsx : ∀ x ∈ S, 0 ≤ s x ∧ s x ≤ h := by
    intro x hx
    refine ⟨by positivity, ?_⟩
    simp only [hs]
    exact_mod_cast hres x hx
  -- separation and span in `ℚ`
  have hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (g : ℚ) ≤ |(x : ℚ) - y| := fun x hx y hy hne =>
    abs_cast_sub_ge (hsep x hx y hy) (hsep y hy x hx) hne
  have hwid : ∀ x ∈ S, ∀ y ∈ S, |(x : ℚ) - y| ≤ W := fun x hx y hy =>
    abs_cast_sub_le (hspan x hx y hy) (hspan y hy x hx)
  have hcardE : ∀ x ∈ S, (S.erase x).card = j := fun x hx => by
    rw [Finset.card_erase_of_mem hx, hcard]; rfl
  have hcl : ∀ x ∈ S, (g : ℚ) ^ j ≤ |∏ y ∈ S.erase x, ((x : ℚ) - y)| := by
    intro x hx
    rw [Finset.abs_prod, ← hcardE x hx, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => hgQ.le) fun y hy => ?_
    exact hgap x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
  have hcu : ∀ x ∈ S, |∏ y ∈ S.erase x, ((x : ℚ) - y)| ≤ (W : ℚ) ^ j := by
    intro x hx
    rw [Finset.abs_prod, ← hcardE x hx, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun y hy =>
      hwid x hx y (Finset.mem_of_mem_erase hy)
  -- bounds on the main term
  set sY : ℚ := ∑ y ∈ S, (1 : ℚ) / y with hsY
  set pY : ℚ := ∏ y ∈ S, (y : ℚ) with hpY
  have hpYpos : 0 < pY := Finset.prod_pos fun y hy => by exact_mod_cast hpos y hy
  have hpYle : pY ≤ (d : ℚ) ^ (j + 1) := by
    rw [hpY, ← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun y hy => by
      exact_mod_cast (hd y hy).2
  have hpYge : (d : ℚ) ^ (j + 1) ≤ 2 ^ (j + 1) * pY := by
    have e : (2 : ℚ) ^ (j + 1) * pY = ∏ y ∈ S, (2 * (y : ℚ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [e, ← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun y hy => by
      have := (hd y hy).1
      have : (d : ℚ) < 2 * y := by exact_mod_cast this
      linarith
  have hsYge : ((j + 1 : ℕ) : ℚ) / d ≤ sY := by
    rw [hsY, ← hcard, div_eq_mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun y hy => by
      have hy0 : (0 : ℚ) < y := by exact_mod_cast hpos y hy
      exact one_div_le_one_div_of_le hy0 (by exact_mod_cast (hd y hy).2)
  have hsYle : sY ≤ ((j + 1 : ℕ) : ℚ) * (2 / d) := by
    rw [hsY, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun y hy => by
      have hy0 : (0 : ℚ) < y := by exact_mod_cast hpos y hy
      have := (hd y hy).1
      have : (d : ℚ) < 2 * y := by exact_mod_cast this
      rw [div_le_div_iff₀ hy0 hdQ]
      linarith
  have hBQ : (d : ℚ) ≤ B := by exact_mod_cast hdB
  have hBpos : (0 : ℚ) < B := lt_of_lt_of_le hdQ hBQ
  refine dd_core S ⟨x0, hx0⟩ hpos B h k s hkx hsx ?_ ?_
  · -- `(hL)`
    have hterm : ∀ x ∈ S, (h : ℚ) / ((x : ℚ) ^ 2 * |∏ y ∈ S.erase x, ((x : ℚ) - y)|)
        ≤ 2 / (d * (g : ℚ) ^ j) := by
      intro x hx
      have hx0 : (0 : ℚ) < x := by exact_mod_cast hpos x hx
      have hc := hcl x hx
      have hgj : (0 : ℚ) < (g : ℚ) ^ j := by positivity
      have hcpos : 0 < |∏ y ∈ S.erase x, ((x : ℚ) - y)| := lt_of_lt_of_le hgj hc
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (h : ℚ) * d ≤ 2 * x ^ 2 := by
        have := (hd x hx).1
        have e1 : (2 * h : ℚ) ≤ d := by exact_mod_cast hh
        have e2 : (d : ℚ) < 2 * x := by exact_mod_cast this
        have e3 : (0 : ℚ) ≤ h := by positivity
        nlinarith
      calc (h : ℚ) * (d * (g : ℚ) ^ j) = (h * d) * (g : ℚ) ^ j := by ring
        _ ≤ (2 * x ^ 2) * |∏ y ∈ S.erase x, ((x : ℚ) - y)| := by
          gcongr
        _ = 2 * ((x : ℚ) ^ 2 * |∏ y ∈ S.erase x, ((x : ℚ) - y)|) := by ring
    have hsum : ∑ x ∈ S, (h : ℚ) / ((x : ℚ) ^ 2 * |∏ y ∈ S.erase x, ((x : ℚ) - y)|)
        ≤ ((j + 1 : ℕ) : ℚ) * (2 / (d * (g : ℚ) ^ j)) := by
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hterm
    refine lt_of_le_of_lt hsum ?_
    have hlowQ : (2 : ℚ) * d ^ (j + 1) < B * g ^ j := by exact_mod_cast hlow
    have hgj : (0 : ℚ) < (g : ℚ) ^ j := by positivity
    have hj1 : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
    calc ((j + 1 : ℕ) : ℚ) * (2 / (d * (g : ℚ) ^ j))
        < ((j + 1 : ℕ) : ℚ) * B / d ^ (j + 2) := by
          rw [mul_div_assoc]
          refine mul_lt_mul_of_pos_left ?_ hj1
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          calc (2 : ℚ) * d ^ (j + 2) = (2 * d ^ (j + 1)) * d := by ring
            _ < (B * g ^ j) * d := by gcongr
            _ = B * (d * g ^ j) := by ring
      _ = (B * (((j + 1 : ℕ) : ℚ) / d)) / d ^ (j + 1) := by
          field_simp
          ring
      _ ≤ (B * sY) / pY := by
          gcongr
      _ ≤ (B * sY + 1) / pY := by gcongr; linarith
  · -- `(hU)`
    have hupQ : (2 : ℚ) ^ (j + 2) * (2 * j + 3) * (W : ℚ) ^ (j * (j + 1)) * B
        ≤ (d : ℚ) ^ (j + 2) := by exact_mod_cast hup
    have hN : |∏ x ∈ S, ∏ y ∈ S.erase x, ((x : ℚ) - y)| ≤ (W : ℚ) ^ (j * (j + 1)) := by
      rw [Finset.abs_prod, pow_mul, ← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun x hx => hcu x hx
    have hnum : (B : ℚ) * sY + 1 ≤ (2 * j + 3) * B / d := by
      have e1 : (B : ℚ) * sY ≤ B * (((j + 1 : ℕ) : ℚ) * (2 / d)) := by gcongr
      have e2 : (1 : ℚ) ≤ B / d := by rw [le_div_iff₀ hdQ]; linarith
      calc (B : ℚ) * sY + 1 ≤ B * (((j + 1 : ℕ) : ℚ) * (2 / d)) + B / d := by linarith
        _ = (2 * j + 3) * B / d := by push_cast; field_simp; ring
    have hM : ((B : ℚ) * sY + 1) / pY ≤ 2 ^ (j + 1) * (2 * j + 3) * B / d ^ (j + 2) := by
      rw [div_le_div_iff₀ hpYpos (by positivity)]
      have hnn : (0 : ℚ) ≤ (2 * j + 3) * B / d := by positivity
      calc ((B : ℚ) * sY + 1) * d ^ (j + 2) ≤ ((2 * j + 3) * B / d) * d ^ (j + 2) := by
            gcongr
        _ = ((2 * j + 3) * B) * d ^ (j + 1) := by field_simp; ring
        _ ≤ ((2 * j + 3) * B) * (2 ^ (j + 1) * pY) := by gcongr
        _ = 2 ^ (j + 1) * (2 * j + 3) * B * pY := by ring
    have hMnn : (0 : ℚ) ≤ ((B : ℚ) * sY + 1) / pY := by positivity
    calc 2 * |∏ x ∈ S, ∏ y ∈ S.erase x, ((x : ℚ) - y)| * (((B : ℚ) * sY + 1) / pY)
        ≤ 2 * (W : ℚ) ^ (j * (j + 1)) * (2 ^ (j + 1) * (2 * j + 3) * B / d ^ (j + 2)) := by
          gcongr
      _ = (2 ^ (j + 2) * (2 * j + 3) * (W : ℚ) ^ (j * (j + 1)) * B) / d ^ (j + 2) := by
          ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hupQ

end HarmonicComparable
