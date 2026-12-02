import ModularFlowLifting.Direct

/-!
# Support of an adjacent lift pair, and small moduli

Proof of Proposition 1: an adjacent lift pair of a modular edge on `C` has the same support as
its modular difference. If the integer difference is a nonzero multiple `t` of a signed edge
indicator, reduction modulo `k` either erases the support (when `k ∣ t`) or preserves it; since
the modular step `c` is nonzero modulo `k`, the support is preserved and equals `C`.

Paragraph after Proposition 1: for `k = 3, 4, 5` every modular step has signed value `±1` or
`±2`, and for `k = 2` there is at most one nowhere-zero modular flow.
-/

namespace ModularFlowLifting

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The integer difference of two lifts reduces to the modular step `c` on `C`. -/
theorem lift_difference_congr {G : OrientedGraph V E} {k c : ℤ} {C : Finset E}
    {r x x' : E → ℤ} (hx : Lift G k r x) (hx' : Lift G k (shiftedResidues k c C r) x')
    (e : E) : x' e - x e ≡ c * indicator C e [ZMOD k] := by
  have h := (hx'.2 e).trans (shifted_congr C r e)
  have h2 := h.sub (hx.2 e)
  simpa using h2

theorem not_dvd_step {k c : ℤ} (hc : 1 ≤ c ∧ c ≤ k - 1) : ¬ k ∣ c := by
  intro h
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) h
  omega

/-- An adjacent lift pair of a modular edge on a nonempty `C` has the same support as its
modular difference: if `x` lifts `r`, `x'` lifts the shifted residues, and `x' - x = t χ` for a
signed edge indicator `χ` (values `-1`, `0`, `1`), then `k ∤ t` and the support of `x' - x` is
exactly `C`. -/
theorem adjacent_lift_support {G : OrientedGraph V E} {k c : ℤ} {C : Finset E}
    {r x x' χ : E → ℤ} {t : ℤ} (hC : C.Nonempty) (hc : 1 ≤ c ∧ c ≤ k - 1)
    (hx : Lift G k r x) (hx' : Lift G k (shiftedResidues k c C r) x')
    (hχ : ∀ e, χ e = -1 ∨ χ e = 0 ∨ χ e = 1) (hd : ∀ e, x' e = x e + t * χ e) :
    ¬ k ∣ t ∧ ∀ e, x' e ≠ x e ↔ e ∈ C := by
  have hcong (e : E) : t * χ e ≡ c * indicator C e [ZMOD k] := by
    have h := lift_difference_congr hx hx' e
    rwa [hd e, add_sub_cancel_left] at h
  have hnt : ¬ k ∣ t := by
    intro hkt
    obtain ⟨e, he⟩ := hC
    have h := hcong e
    simp only [indicator, if_pos he, mul_one] at h
    have h' : k ∣ c := by
      have h1 : k ∣ c - t * χ e := (Int.modEq_iff_dvd.mp h)
      have h2 : k ∣ t * χ e := dvd_mul_of_dvd_left hkt _
      have h3 := dvd_add h1 h2
      simpa using h3
    exact not_dvd_step hc h'
  refine ⟨hnt, fun e => ?_⟩
  rw [hd e]
  constructor
  · intro hne
    by_contra hnot
    have h := hcong e
    simp only [indicator, if_neg hnot, mul_zero] at h
    have hk : k ∣ t * χ e := (Int.modEq_zero_iff_dvd.mp h)
    rcases hχ e with h1 | h0 | h1
    · rw [h1] at hk
      exact hnt (by simpa using hk)
    · rw [h0, mul_zero, add_zero] at hne
      exact hne rfl
    · rw [h1, mul_one] at hk
      exact hnt hk
  · intro he heq
    have h0 : t * χ e = 0 := by linarith
    have h := hcong e
    simp only [indicator, if_pos he, mul_one, h0] at h
    exact not_dvd_step hc (Int.modEq_zero_iff_dvd.mp h.symm)

/-- For `k = 3, 4, 5` every modular step `c ∈ {1, …, k - 1}` has signed value `±1` or `±2`:
either `c ∈ {1, 2}` or `c - k ∈ {-1, -2}`. -/
theorem small_modulus_step {k c : ℤ} (hk : 3 ≤ k ∧ k ≤ 5) (hc : 1 ≤ c ∧ c ≤ k - 1) :
    (c = 1 ∨ c = 2) ∨ (c - k = -1 ∨ c - k = -2) := by
  omega

omit [DecidableEq E] in
/-- For `k = 2` there is at most one nowhere-zero modular flow: its canonical residues are all
`1`. -/
theorem modular_two_unique {G : OrientedGraph V E} {r r' : E → ℤ}
    (hr : IsModularFlow G 2 r) (hr' : IsModularFlow G 2 r') : r = r' := by
  funext e
  have h := hr.1 e
  have h' := hr'.1 e
  omega

end ModularFlowLifting
