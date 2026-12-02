import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators

namespace ModularFlowLifting

structure OrientedGraph (V E : Type*) where
  tail : E → V
  head : E → V

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Boundary uses the convention out minus in. -/
def boundary (G : OrientedGraph V E) (x : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if G.tail e = v then x e else 0) - (if G.head e = v then x e else 0))

def IsFlow (G : OrientedGraph V E) (x : E → ℤ) : Prop :=
  ∀ v, boundary G x v = 0

def InRange (k n : ℤ) : Prop := 1 - k ≤ n ∧ n ≤ k - 1 ∧ n ≠ 0

def IsKFlow (G : OrientedGraph V E) (k : ℤ) (x : E → ℤ) : Prop :=
  IsFlow G x ∧ ∀ e, InRange k (x e)

def Canonical (k : ℤ) (r : E → ℤ) : Prop := ∀ e, 1 ≤ r e ∧ r e ≤ k - 1

def IsModularFlow (G : OrientedGraph V E) (k : ℤ) (r : E → ℤ) : Prop :=
  Canonical k r ∧ ∀ v, k ∣ boundary G r v

def Lift (G : OrientedGraph V E) (k : ℤ) (r x : E → ℤ) : Prop :=
  IsKFlow G k x ∧ ∀ e, x e ≡ r e [ZMOD k]

theorem boundary_add (G : OrientedGraph V E) (x y : E → ℤ) (v : V) :
    boundary G (fun e => x e + y e) v = boundary G x v + boundary G y v := by
  unfold boundary
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem boundary_scale (G : OrientedGraph V E) (a : ℤ) (x : E → ℤ) (v : V) :
    boundary G (fun e => a * x e) v = a * boundary G x v := by
  unfold boundary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem boundary_sub (G : OrientedGraph V E) (x y : E → ℤ) (v : V) :
    boundary G (fun e => x e - y e) v = boundary G x v - boundary G y v := by
  simp only [sub_eq_add_neg]
  rw [boundary_add]
  simpa using boundary_scale G (-1) y v

theorem flow_add_scale {G : OrientedGraph V E} {x y : E → ℤ}
    (hx : IsFlow G x) (hy : IsFlow G y) (a : ℤ) :
    IsFlow G (fun e => x e + a * y e) := by
  intro v
  rw [boundary_add, boundary_scale, hx, hy, mul_zero, add_zero]

theorem modEq_dvd_sub {k r x : ℤ} : x ≡ r [ZMOD k] ↔ k ∣ x - r :=
  Int.modEq_comm.trans Int.modEq_iff_dvd

theorem bounded_representatives {k r x : ℤ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ k - 1)
    (hx : InRange k x) (hmod : x ≡ r [ZMOD k]) :
    x = r ∨ x = r - k := by
  obtain ⟨z, hz⟩ := modEq_dvd_sub.mp hmod
  have hk : 0 < k := by omega
  have hz₁ : -1 ≤ z := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show z ≤ -2 by omega) hk.le
    nlinarith [hx.1]
  have hz₂ : z ≤ 0 := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hk.le
    nlinarith [hx.2.1]
  rcases (show z = -1 ∨ z = 0 by omega) with h | h
  · right
    rw [h, mul_neg_one] at hz
    omega
  · left
    rw [h, mul_zero] at hz
    omega

def Binary (y : E → ℤ) : Prop := ∀ e, y e = 0 ∨ y e = 1

def Selector (G : OrientedGraph V E) (k : ℤ) (r y : E → ℤ) : Prop :=
  Binary y ∧ ∀ v, boundary G r v = k * boundary G y v

theorem lift_from_selector {G : OrientedGraph V E} {k : ℤ} {r y : E → ℤ}
    (hr : Canonical k r) (hy : Selector G k r y) :
    Lift G k r (fun e => r e - k * y e) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v
    rw [boundary_sub, boundary_scale, hy.2, sub_self]
  · intro e
    change InRange k (r e - k * y e)
    have h := hr e
    rcases hy.1 e with h₀ | h₁
    · rw [h₀, mul_zero, sub_zero]
      exact ⟨by omega, by omega, by omega⟩
    · rw [h₁, mul_one]
      exact ⟨by omega, by omega, by omega⟩
  · intro e
    rw [modEq_dvd_sub]
    exact ⟨-y e, by ring⟩

theorem selector_from_lift {G : OrientedGraph V E} {k : ℤ} {r x : E → ℤ}
    (hr : Canonical k r) (hx : Lift G k r x) :
    ∃ y, Selector G k r y ∧ ∀ e, x e = r e - k * y e := by
  classical
  let y (e : E) : ℤ := if x e = r e then 0 else 1
  have hy (e : E) : x e = r e - k * y e := by
    have h := bounded_representatives (hr e).1 (hr e).2 (hx.1.2 e) (hx.2 e)
    by_cases he : x e = r e
    · simp [y, he]
    · simp [y, h.resolve_left he]
  refine ⟨y, ⟨?_, ?_⟩, hy⟩
  · intro e
    unfold y
    split_ifs <;> simp
  · intro v
    have h := hx.1.1 v
    have heq : x = fun e => r e - k * y e := funext hy
    rw [heq, boundary_sub, boundary_scale, sub_eq_zero] at h
    exact h

variable [DecidableEq E]

def indicator (C : Finset E) (e : E) : ℤ := if e ∈ C then 1 else 0

def shiftedResidues (k c : ℤ) (C : Finset E) (r : E → ℤ) (e : E) : ℤ :=
  if e ∈ C then
    if k < r e + c then r e + c - k else r e + c
  else r e

def UpperTest (G : OrientedGraph V E) (k c : ℤ) (C : Finset E) (r : E → ℤ) : Prop :=
  ∃ y, Selector G k r y ∧ ∀ e ∈ C, k < r e + c → y e = 1

def LowerTest (G : OrientedGraph V E) (k c : ℤ) (C : Finset E) (r : E → ℤ) : Prop :=
  ∃ y, Selector G k r y ∧ ∀ e ∈ C, r e + c < k → y e = 0

def DirectLift (G : OrientedGraph V E) (k c : ℤ) (C : Finset E) (r : E → ℤ) : Prop :=
  ∃ (x x' : E → ℤ) (t : ℤ), t ≠ 0 ∧ Lift G k r x ∧
    Lift G k (shiftedResidues k c C r) x' ∧ ∀ e, x' e = x e + t * indicator C e

omit [Fintype E] in
theorem shifted_canonical {k c : ℤ} {C : Finset E} {r : E → ℤ}
    (hr : Canonical k r) (hc : 1 ≤ c ∧ c ≤ k - 1)
    (hnz : ∀ e ∈ C, r e + c ≠ k) : Canonical k (shiftedResidues k c C r) := by
  intro e
  have h := hr e
  by_cases he : e ∈ C
  · have hne := hnz e he
    simp only [shiftedResidues, if_pos he]
    split_ifs <;> omega
  · simpa [shiftedResidues, he] using h

omit [Fintype E] in
theorem shifted_congr {k c : ℤ} (C : Finset E) (r : E → ℤ) (e : E) :
    shiftedResidues k c C r e ≡ r e + c * indicator C e [ZMOD k] := by
  rw [modEq_dvd_sub]
  unfold shiftedResidues indicator
  split_ifs
  · exact ⟨-1, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩

theorem step_representatives {k c a b t : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : t = c + k * (a - b) ∨ t = c + k * (a - b - 1)) :
    t = c ∨ t = c - k ∨ t = c + k ∨ t = c - 2 * k := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases h with h | h <;> rw [ha, hb] at h <;> omega

theorem actual_step_choices {G : OrientedGraph V E} {k c : ℤ} {C : Finset E} {r x x' : E → ℤ}
    {t : ℤ} (hC : C.Nonempty) (hr : Canonical k r) (hc : 1 ≤ c ∧ c ≤ k - 1)
    (hnz : ∀ e ∈ C, r e + c ≠ k) (hx : Lift G k r x)
    (hx' : Lift G k (shiftedResidues k c C r) x')
    (ht : ∀ e, x' e = x e + t * indicator C e) :
    t = c ∨ t = c - k ∨ t = c + k ∨ t = c - 2 * k := by
  obtain ⟨e, he⟩ := hC
  obtain ⟨y, hy, hxy⟩ := selector_from_lift hr hx
  obtain ⟨z, hz, hxz⟩ := selector_from_lift (shifted_canonical hr hc hnz) hx'
  have ht' := ht e
  rw [hxy e, hxz e] at ht'
  simp only [indicator, shiftedResidues, if_pos he, mul_one] at ht'
  apply step_representatives (hy.1 e) (hz.1 e)
  split_ifs at ht' <;> first | (left; linarith) | (right; linarith)

theorem directLift_iff {G : OrientedGraph V E} {k c : ℤ} {C : Finset E} {r : E → ℤ}
    (hC : C.Nonempty) (hflow : IsFlow G (indicator C)) (hr : Canonical k r)
    (hc : 1 ≤ c ∧ c ≤ k - 1) (hnz : ∀ e ∈ C, r e + c ≠ k) :
    DirectLift G k c C r ↔ UpperTest G k c C r ∨ LowerTest G k c C r := by
  constructor
  · rintro ⟨x, x', t, _, hx, hx', ht⟩
    obtain ⟨y, hy, hxy⟩ := selector_from_lift hr hx
    have hm := actual_step_choices hC hr hc hnz hx hx' ht
    have hupper (hh : c ≤ t) : UpperTest G k c C r := by
      refine ⟨y, hy, fun e he he' => ?_⟩
      have hbound := (hx'.1.2 e).2.1
      have hstep := ht e
      simp only [indicator, if_pos he, mul_one, hxy e] at hstep
      rcases hy.1 e with hy₀ | hy₁
      · rw [hy₀, mul_zero, sub_zero] at hstep
        omega
      · exact hy₁
    have hlower (hh : t ≤ c - k) : LowerTest G k c C r := by
      refine ⟨y, hy, fun e he he' => ?_⟩
      have hbound := (hx'.1.2 e).1
      have hstep := ht e
      simp only [indicator, if_pos he, mul_one, hxy e] at hstep
      rcases hy.1 e with hy₀ | hy₁
      · exact hy₀
      · rw [hy₁, mul_one] at hstep
        omega
    rcases hm with h | h | h | h
    · exact Or.inl (hupper (by omega))
    · exact Or.inr (hlower (by omega))
    · exact Or.inl (hupper (by omega))
    · exact Or.inr (hlower (by omega))
  · intro h
    let makeFlow (y : E → ℤ) : E → ℤ := fun e => r e - k * y e
    have mk {t : ℤ} (hnt : t ≠ 0) {y : E → ℤ} (hy : Selector G k r y)
        (hdvd : k ∣ t - c)
        (hb : ∀ e ∈ C, InRange k (makeFlow y e + t)) :
        DirectLift G k c C r := by
      let x := makeFlow y
      let x' (e : E) := x e + t * indicator C e
      have hx : Lift G k r x := lift_from_selector hr hy
      refine ⟨x, x', t, hnt, hx, ⟨⟨flow_add_scale hx.1.1 hflow t, ?_⟩, ?_⟩, fun _ => rfl⟩
      · intro e
        by_cases he : e ∈ C
        · simpa [x', indicator, he, x] using hb e he
        · simpa [x', indicator, he] using hx.1.2 e
      · intro e
        have htmod : t ≡ c [ZMOD k] := modEq_dvd_sub.mpr hdvd
        exact ((hx.2 e).add (htmod.mul (Int.ModEq.refl (indicator C e)))).trans
          (shifted_congr C r e).symm
    rcases h with ⟨y, hy, hu⟩ | ⟨y, hy, hl⟩
    · apply mk (show c ≠ 0 by omega) hy (by simp)
      intro e he
      have hrange := hr e
      have hne := hnz e he
      rcases hy.1 e with h₀ | h₁
      · have hh : ¬ k < r e + c := fun hh => by
          have := hu e he hh
          omega
        simp only [makeFlow, h₀, mul_zero, sub_zero]
        exact ⟨by omega, by omega, by omega⟩
      · simp only [makeFlow, h₁, mul_one]
        exact ⟨by omega, by omega, by omega⟩
    · apply mk (show c - k ≠ 0 by omega) hy (show k ∣ c - k - c from ⟨-1, by ring⟩)
      intro e he
      have hrange := hr e
      have hne := hnz e he
      rcases hy.1 e with h₀ | h₁
      · simp only [makeFlow, h₀, mul_zero, sub_zero]
        exact ⟨by omega, by omega, by omega⟩
      · have hh : ¬ r e + c < k := fun hh => by
          have := hl e he hh
          omega
        simp only [makeFlow, h₁, mul_one]
        exact ⟨by omega, by omega, by omega⟩

end ModularFlowLifting
