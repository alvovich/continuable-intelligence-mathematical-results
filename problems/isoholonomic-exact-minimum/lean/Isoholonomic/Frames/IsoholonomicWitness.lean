import Isoholonomic.Frames.IsoholonomicInvariance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Closed horizontal loops with a prescribed gate, by one closed formula

This module constructs loops for every unitary gate `Γ` and every `N ≥ n + 1`.

For phases `p_j ∈ [0, 1]`, extra axes `ax j` and time slots `slot j`, the frame of `ℂ^(n+m)`
whose `j`-th column is `u(s) e_j + v(s) e_(ax j)`, with
`u(s) = ((1 - p) + p e^{2πis}) e^{-2πips}`, `v(s) = √(p(1-p)) (e^{2πis} - 1) e^{-2πips}`,
`s = smoothTransition (S t - slot j)`,
is orthonormal and horizontal at every time, provided two columns that share an axis have
different slots; its holonomy is `diag (e^{-2πi p_j})`. A unitary change of frame and an
isometric embedding give every unitary gate. The curve is smooth, in particular in the
bridge's class. One axis and `n` slots give a loop for every `N ≥ n + 1`
(`exists_loop_of_gate`); the lengths are computed in `IsoholonomicWitnessLength`.

`holonomy_eq_one_of_card_eq` (in `IsoholonomicInvariance`) shows that `N = n` admits only `Γ = 1`,
so `N ≥ n + 1` cannot be weakened. -/

namespace Isoholonomic.Frames.IsoholonomicWitness

open Matrix Set IsoholonomicSpectrum IsoholonomicBridge IsoholonomicArguments
  IsoholonomicInvariance
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

noncomputable section

/-! ### The unit complex number `exp (i c s)` -/

/-- The unit complex number `exp (i c s)`. -/
def E (c s : ℝ) : ℂ := Complex.exp (((c * s : ℝ) : ℂ) * Complex.I)

theorem E_eq (c s : ℝ) : E c s = Complex.exp ((c : ℂ) * Complex.I * (s : ℂ)) := by
  rw [E]
  congr 1
  push_cast
  ring

theorem E_zero (c : ℝ) : E c 0 = 1 := by
  rw [E, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

theorem E_two_pi_one : E (2 * Real.pi) 1 = 1 := by
  rw [E_eq, Complex.ofReal_one, mul_one]
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem E_one_eq (p : ℝ) :
    E (-(2 * Real.pi * p)) 1 = Complex.exp (-(2 * Real.pi * Complex.I) * (p : ℂ)) := by
  rw [E_eq]
  congr 1
  push_cast
  ring

theorem conj_E_mul (c s : ℝ) : conj (E c s) * E c s = 1 := by
  rw [E, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, neg_add_cancel, Complex.exp_zero]

theorem hasDerivAt_E (c s : ℝ) : HasDerivAt (E c) ((c : ℂ) * Complex.I * E c s) s := by
  have h := (((hasDerivAt_id (s : ℂ)).const_mul ((c : ℂ) * Complex.I)).cexp).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => Complex.exp ((c : ℂ) * Complex.I * id (y : ℂ)))
      ((c : ℂ) * Complex.I * E c s) s :=
    h.congr_deriv (by rw [E_eq]; simp only [id, mul_one]; ring)
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => E_eq c y)

theorem continuous_E (c : ℝ) : Continuous (E c) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_E c s).continuousAt

/-! ### One column: the loop of one eigenvalue -/

/-- The component of a moving column along its own axis. -/
def uFn (p s : ℝ) : ℂ := ((1 - p : ℂ) + p * E (2 * Real.pi) s) * E (-(2 * Real.pi * p)) s

/-- The component of a moving column along the extra axis. -/
def vFn (p s : ℝ) : ℂ :=
  (Real.sqrt (p * (1 - p)) : ℂ) * (E (2 * Real.pi) s - 1) * E (-(2 * Real.pi * p)) s

/-- The derivative of `uFn p`. -/
def duFn (p s : ℝ) : ℂ :=
  (2 * Real.pi : ℂ) * Complex.I * p * (1 - p) * (E (2 * Real.pi) s - 1) *
    E (-(2 * Real.pi * p)) s

/-- The derivative of `vFn p`. -/
def dvFn (p s : ℝ) : ℂ :=
  (2 * Real.pi : ℂ) * Complex.I * (Real.sqrt (p * (1 - p)) : ℂ) *
    ((1 - p) * E (2 * Real.pi) s + p) * E (-(2 * Real.pi * p)) s

theorem hasDerivAt_uFn (p s : ℝ) : HasDerivAt (uFn p) (duFn p s) s := by
  have ha := hasDerivAt_E (2 * Real.pi) s
  have hb := hasDerivAt_E (-(2 * Real.pi * p)) s
  have h := ((ha.const_mul (p : ℂ)).const_add (1 - p : ℂ)).mul hb
  refine h.congr_deriv ?_
  rw [duFn]
  push_cast
  ring

theorem hasDerivAt_vFn (p s : ℝ) : HasDerivAt (vFn p) (dvFn p s) s := by
  have ha := hasDerivAt_E (2 * Real.pi) s
  have hb := hasDerivAt_E (-(2 * Real.pi * p)) s
  have h := ((ha.sub_const (1 : ℂ)).const_mul (Real.sqrt (p * (1 - p)) : ℂ)).mul hb
  refine h.congr_deriv ?_
  rw [dvFn]
  push_cast
  ring

theorem continuous_duFn (p : ℝ) : Continuous (duFn p) := by
  unfold duFn
  exact (continuous_const.mul ((continuous_E _).sub continuous_const)).mul (continuous_E _)

theorem continuous_dvFn (p : ℝ) : Continuous (dvFn p) := by
  unfold dvFn
  exact (continuous_const.mul ((continuous_const.mul (continuous_E _)).add continuous_const)).mul
    (continuous_E _)

theorem uFn_zero (p : ℝ) : uFn p 0 = 1 := by
  rw [uFn, E_zero, E_zero]
  ring

theorem vFn_zero (p : ℝ) : vFn p 0 = 0 := by
  rw [vFn, E_zero, E_zero]
  ring

theorem uFn_one (p : ℝ) : uFn p 1 = E (-(2 * Real.pi * p)) 1 := by
  rw [uFn, E_two_pi_one]
  ring

theorem vFn_one (p : ℝ) : vFn p 1 = 0 := by
  rw [vFn, E_two_pi_one]
  ring

theorem sqrt_mul_self_cast {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((Real.sqrt (p * (1 - p)) : ℝ) : ℂ) * ((Real.sqrt (p * (1 - p)) : ℝ) : ℂ) =
      (p : ℂ) * (1 - p) := by
  have h := Real.mul_self_sqrt (mul_nonneg h0 (sub_nonneg.2 h1))
  exact_mod_cast congrArg Complex.ofReal h

theorem frame_algebra (a A b B p c : ℂ) (h1 : A * a = 1) (h2 : B * b = 1)
    (h3 : c * c = p * (1 - p)) :
    ((1 - p + p * A) * B) * ((1 - p + p * a) * b) + (c * (A - 1) * B) * (c * (a - 1) * b) = 1 := by
  linear_combination ((1 - p + p * A) * (1 - p + p * a) + c * c * (A - 1) * (a - 1)) * h2 +
    (A - 1) * (a - 1) * h3 + p * h1

theorem horizontal_algebra (a A b B p c w : ℂ) (h1 : A * a = 1) (h3 : c * c = p * (1 - p)) :
    ((1 - p + p * A) * B) * (w * p * (1 - p) * (a - 1) * b) +
      (c * (A - 1) * B) * (w * c * ((1 - p) * a + p) * b) = 0 := by
  linear_combination (w * B * b * (A - 1) * ((1 - p) * a + p)) * h3 +
    (w * B * b * p * (1 - p)) * h1

theorem conj_uFn (p s : ℝ) : conj (uFn p s) =
    (1 - (p : ℂ) + p * conj (E (2 * Real.pi) s)) * conj (E (-(2 * Real.pi * p)) s) := by
  simp only [uFn, map_mul, map_add, map_sub, map_one, Complex.conj_ofReal]

theorem conj_vFn (p s : ℝ) : conj (vFn p s) =
    (Real.sqrt (p * (1 - p)) : ℂ) * (conj (E (2 * Real.pi) s) - 1) *
      conj (E (-(2 * Real.pi * p)) s) := by
  simp only [vFn, map_mul, map_sub, map_one, Complex.conj_ofReal]

/-- The moving column has unit length. -/
theorem frame_identity {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℝ) :
    conj (uFn p s) * uFn p s + conj (vFn p s) * vFn p s = 1 := by
  rw [conj_uFn, conj_vFn, uFn, vFn]
  exact frame_algebra _ _ _ _ _ _ (conj_E_mul _ s) (conj_E_mul _ s) (sqrt_mul_self_cast h0 h1)

/-- The moving column is horizontal. -/
theorem horizontal_identity {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : ℝ) :
    conj (uFn p s) * duFn p s + conj (vFn p s) * dvFn p s = 0 := by
  rw [conj_uFn, conj_vFn, duFn, dvFn]
  exact horizontal_algebra _ _ _ _ _ _ _ (conj_E_mul _ s) (sqrt_mul_self_cast h0 h1)

/-! ### The time profile of one column -/

theorem deriv_smooth_of_inactive {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx | hx
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.smoothTransition.zero_of_nonpos hx]
    exact Real.smoothTransition.nonneg y
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.smoothTransition.one_of_one_le hx]
    exact Real.smoothTransition.le_one y

theorem inactive_or {m m' : ℕ} (h : m ≠ m') (y : ℝ) :
    (y - m ≤ 0 ∨ 1 ≤ y - m) ∨ (y - m' ≤ 0 ∨ 1 ≤ y - m') := by
  rcases le_or_gt (y - m) 0 with h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases le_or_gt 1 (y - m) with h2 | h2
    · exact Or.inl (Or.inr h2)
    · rcases Nat.lt_or_gt_of_ne h with hlt | hlt
      · have hc : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
        exact Or.inr (Or.inl (by linarith))
      · have hc : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
        exact Or.inr (Or.inr (by linarith))

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The position of an index in a fixed order of the frame. -/
def pos (j : κ) : ℕ := (Fintype.equivFin κ j : ℕ)

omit [DecidableEq κ] in
theorem pos_ne {j j' : κ} (h : j ≠ j') : pos j ≠ pos j' := fun e =>
  h ((Fintype.equivFin κ).injective (Fin.ext e))

omit [DecidableEq κ] in
theorem pos_lt (j : κ) : pos j + 1 ≤ Fintype.card κ := (Fintype.equivFin κ j).2

/-- The time profile of slot `s` among `S` slots: it moves only while `S t` lies between `s`
and `s + 1`. -/
def psi (S s : ℕ) (t : ℝ) : ℝ := Real.smoothTransition (S * t - s)

/-- The derivative of the time profile. -/
def dpsi (S s : ℕ) (t : ℝ) : ℝ := deriv Real.smoothTransition (S * t - s) * S

theorem hasDerivAt_psi (S s : ℕ) (t : ℝ) : HasDerivAt (psi S s) (dpsi S s t) t := by
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (S * t - s)) (S * t - s) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  have hl : HasDerivAt (fun x : ℝ => (S : ℝ) * id x - s) S t :=
    (((hasDerivAt_id t).const_mul (S : ℝ)).sub_const (s : ℝ)).congr_deriv (mul_one _)
  exact hs.comp t hl

theorem continuous_psi (S s : ℕ) : Continuous (psi S s) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_psi S s t).continuousAt

theorem continuous_dpsi (S s : ℕ) : Continuous (dpsi S s) := by
  have h := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  exact (h.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul continuous_const

theorem psi_zero (S s : ℕ) : psi S s 0 = 0 := by
  rw [psi, mul_zero, zero_sub]
  exact Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 (Nat.cast_nonneg _))

theorem psi_one {S s : ℕ} (h : s + 1 ≤ S) : psi S s 1 = 1 := by
  have h' : (s : ℝ) + 1 ≤ S := by exact_mod_cast h
  rw [psi, mul_one]
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem vFn_psi_of_inactive (q : ℝ) {S s : ℕ} {t : ℝ}
    (hi : (S : ℝ) * t - s ≤ 0 ∨ 1 ≤ (S : ℝ) * t - s) : vFn q (psi S s t) = 0 := by
  rcases hi with hi | hi
  · rw [psi, Real.smoothTransition.zero_of_nonpos hi, vFn_zero]
  · rw [psi, Real.smoothTransition.one_of_one_le hi, vFn_one]

theorem dpsi_of_inactive {S s : ℕ} {t : ℝ}
    (hi : (S : ℝ) * t - s ≤ 0 ∨ 1 ≤ (S : ℝ) * t - s) : dpsi S s t = 0 := by
  rw [dpsi, deriv_smooth_of_inactive hi, zero_mul]

/-! ### The frame of `ℂ^(n+m)` -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A matrix with diagonal upper block `a` and one entry `b j` in row `ax j` of the lower
block of column `j`. -/
def frameOf (ax : κ → α) (a b : κ → ℂ) : Matrix (κ ⊕ α) κ ℂ :=
  Matrix.of fun r j =>
    Sum.elim (fun i => if i = j then a j else 0) (fun x => if x = ax j then b j else 0) r

theorem frameOf_conjTranspose_mul (ax : κ → α) (a b a' b' : κ → ℂ) (j j' : κ) :
    ((frameOf ax a b)ᴴ * frameOf ax a' b') j j' =
      (if j = j' then conj (a j) * a' j' else 0) +
        (if ax j = ax j' then conj (b j) * b' j' else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.sum_eq_single j]
    · by_cases h : j = j'
      · simp [frameOf, h]
      · simp [frameOf, h]
    · intro i _ hij
      simp [frameOf, hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · rw [Finset.sum_eq_single (ax j)]
    · by_cases h : ax j = ax j'
      · simp [frameOf, h]
      · simp [frameOf, h]
    · intro x _ hx
      simp [frameOf, hx]
    · intro h
      exact absurd (Finset.mem_univ (ax j)) h

omit [Fintype α] in
theorem frameOf_mul_diagonal (ax : κ → α) (d : κ → ℂ) :
    frameOf ax d (fun _ => 0) = frameOf ax (fun _ => 1) (fun _ => 0) * diagonal d := by
  ext r j
  rw [Matrix.mul_diagonal]
  rcases r with i | x
  · by_cases h : i = j
    · simp [frameOf, h]
    · simp [frameOf, h]
  · simp [frameOf]

variable (S : ℕ) (slot : κ → ℕ) (ax : κ → α) (p : κ → ℝ)

/-- The witness frame. -/
def wF (t : ℝ) : Matrix (κ ⊕ α) κ ℂ :=
  frameOf ax (fun j => uFn (p j) (psi S (slot j) t)) (fun j => vFn (p j) (psi S (slot j) t))

/-- The derivative of the witness frame. -/
def wF' (t : ℝ) : Matrix (κ ⊕ α) κ ℂ :=
  frameOf ax (fun j => dpsi S (slot j) t • duFn (p j) (psi S (slot j) t))
    (fun j => dpsi S (slot j) t • dvFn (p j) (psi S (slot j) t))

omit [Fintype κ] [Fintype α] in
theorem hasDerivAt_wF (t : ℝ) (r : κ ⊕ α) (i : κ) :
    HasDerivAt (fun u => wF S slot ax p u r i) (wF' S slot ax p t r i) t := by
  rcases r with k | x
  · by_cases hk : k = i
    · simp only [wF, wF', frameOf, Matrix.of_apply, Sum.elim_inl, hk, ↓reduceIte]
      exact (hasDerivAt_uFn (p i) (psi S (slot i) t)).scomp t (hasDerivAt_psi S (slot i) t)
    · simp only [wF, wF', frameOf, Matrix.of_apply, Sum.elim_inl, hk, ↓reduceIte]
      exact hasDerivAt_const t 0
  · by_cases hx : x = ax i
    · simp only [wF, wF', frameOf, Matrix.of_apply, Sum.elim_inr, hx, ↓reduceIte]
      exact (hasDerivAt_vFn (p i) (psi S (slot i) t)).scomp t (hasDerivAt_psi S (slot i) t)
    · simp only [wF, wF', frameOf, Matrix.of_apply, Sum.elim_inr, hx, ↓reduceIte]
      exact hasDerivAt_const t 0

omit [Fintype κ] [Fintype α] in
theorem continuous_wF' (r : κ ⊕ α) (i : κ) : Continuous fun t => wF' S slot ax p t r i := by
  rcases r with k | x
  · by_cases hk : k = i
    · simp only [wF', frameOf, Matrix.of_apply, Sum.elim_inl, hk, ↓reduceIte]
      exact (continuous_dpsi S _).smul ((continuous_duFn (p i)).comp (continuous_psi S _))
    · simp only [wF', frameOf, Matrix.of_apply, Sum.elim_inl, hk, ↓reduceIte]
      exact continuous_const
  · by_cases hx : x = ax i
    · simp only [wF', frameOf, Matrix.of_apply, Sum.elim_inr, hx, ↓reduceIte]
      exact (continuous_dpsi S _).smul ((continuous_dvFn (p i)).comp (continuous_psi S _))
    · simp only [wF', frameOf, Matrix.of_apply, Sum.elim_inr, hx, ↓reduceIte]
      exact continuous_const

variable {S slot ax p}

theorem wF_frame (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hc : ∀ j j', j ≠ j' → ax j = ax j' → slot j ≠ slot j') (t : ℝ) :
    (wF S slot ax p t)ᴴ * wF S slot ax p t = 1 := by
  ext j j'
  rw [wF, frameOf_conjTranspose_mul, Matrix.one_apply]
  by_cases h : j = j'
  · subst h
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
    exact frame_identity (hp j).1 (hp j).2 _
  · rw [if_neg h, if_neg h, zero_add]
    by_cases hax : ax j = ax j'
    · rw [if_pos hax]
      rcases inactive_or (hc j j' h hax) ((S : ℝ) * t) with hi | hi
      · rw [vFn_psi_of_inactive _ hi, map_zero, zero_mul]
      · rw [vFn_psi_of_inactive _ hi, mul_zero]
    · rw [if_neg hax]

theorem wF_horizontal (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hc : ∀ j j', j ≠ j' → ax j = ax j' → slot j ≠ slot j') (t : ℝ) :
    (wF S slot ax p t)ᴴ * wF' S slot ax p t = 0 := by
  ext j j'
  rw [wF, wF', frameOf_conjTranspose_mul, Matrix.zero_apply]
  by_cases h : j = j'
  · subst h
    rw [if_pos rfl, if_pos rfl, mul_smul_comm, mul_smul_comm, ← smul_add,
      horizontal_identity (hp j).1 (hp j).2, smul_zero]
  · rw [if_neg h, zero_add]
    by_cases hax : ax j = ax j'
    · rw [if_pos hax]
      rcases inactive_or (hc j j' h hax) ((S : ℝ) * t) with hi | hi
      · rw [vFn_psi_of_inactive _ hi, map_zero, zero_mul]
      · rw [dpsi_of_inactive hi, zero_smul, mul_zero]
    · rw [if_neg hax]

variable (S slot ax p)

omit [Fintype κ] [Fintype α] in
theorem wF_zero : wF S slot ax p 0 = frameOf ax (fun _ => 1) (fun _ => 0) := by
  have h1 : (fun j : κ => uFn (p j) (psi S (slot j) 0)) = fun _ => 1 :=
    funext fun j => by rw [psi_zero, uFn_zero]
  have h2 : (fun j : κ => vFn (p j) (psi S (slot j) 0)) = fun _ => 0 :=
    funext fun j => by rw [psi_zero, vFn_zero]
  rw [wF, h1, h2]

variable {S slot}

omit [Fintype κ] [Fintype α] in
theorem wF_one (hS : ∀ j, slot j + 1 ≤ S) :
    wF S slot ax p 1 = frameOf ax (fun j => E (-(2 * Real.pi * p j)) 1) (fun _ => 0) := by
  have h1 : (fun j : κ => uFn (p j) (psi S (slot j) 1)) = fun j => E (-(2 * Real.pi * p j)) 1 :=
    funext fun j => by rw [psi_one (hS j), uFn_one]
  have h2 : (fun j : κ => vFn (p j) (psi S (slot j) 1)) = fun _ => 0 :=
    funext fun j => by rw [psi_one (hS j), vFn_one]
  rw [wF, h1, h2]

theorem wF_holonomy (hS : ∀ j, slot j + 1 ≤ S) :
    (wF S slot ax p 0)ᴴ * wF S slot ax p 1 = diagonal fun j => E (-(2 * Real.pi * p j)) 1 := by
  ext j j'
  rw [wF_zero, wF_one ax p hS, frameOf_conjTranspose_mul, Matrix.diagonal_apply]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

omit [Fintype α] in
theorem wF_closed (hS : ∀ j, slot j + 1 ≤ S) :
    wF S slot ax p 1 * (wF S slot ax p 1)ᴴ = wF S slot ax p 0 * (wF S slot ax p 0)ᴴ := by
  have hD : diagonal (fun j => E (-(2 * Real.pi * p j)) 1) *
      (diagonal fun j => E (-(2 * Real.pi * p j)) 1)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    change E (-(2 * Real.pi * p j)) 1 * conj (E (-(2 * Real.pi * p j)) 1) = 1
    rw [mul_comm]
    exact conj_E_mul _ _
  rw [wF_one ax p hS, wF_zero, frameOf_mul_diagonal, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _), hD, Matrix.one_mul]

/-! ### From a global frame to a loop -/

section Assemble

variable {ι : Type*} [Fintype ι]

omit [DecidableEq κ] in
theorem horizontalLoop_of_frame [DecidableEq κ] (F F' : ℝ → Matrix ι κ ℂ)
    (hd : ∀ t r i, HasDerivAt (fun u => F u r i) (F' t r i) t)
    (hc : ∀ r i, Continuous fun t => F' t r i)
    (hframe : ∀ t, (F t)ᴴ * F t = 1) (hhor : ∀ t, (F t)ᴴ * F' t = 0)
    (hclosed : F 1 * (F 1)ᴴ = F 0 * (F 0)ᴴ) :
    HorizontalLoop (fun t => F t * (F t)ᴴ) (fun t => F' t * (F t)ᴴ + F t * (F' t)ᴴ) F F' := by
  have hcF : ∀ r i, Continuous fun t => F t r i := fun r i =>
    continuous_iff_continuousAt.2 fun t => (hd t r i).continuousAt
  refine ⟨?_, ?_, fun t _ r i => (hd t r i).hasDerivWithinAt, fun _ _ => rfl,
    fun t _ => hframe t, fun t _ => hhor t, hclosed⟩
  · intro t _ r s
    exact hasDerivWithinAt_mul (fun r i => (hd t r i).hasDerivWithinAt)
      (hasDerivWithinAt_conjTranspose fun r i => (hd t r i).hasDerivWithinAt) r s
  · intro r s
    refine Continuous.continuousOn ?_
    have h1 := continuous_mul_entry (A := F') (B := fun t => (F t)ᴴ) hc
      (fun i k => (hcF k i).star) r s
    have h2 := continuous_mul_entry (A := F) (B := fun t => (F' t)ᴴ) hcF
      (fun i k => (hc k i).star) r s
    exact h1.add h2

theorem sandwich {E₀ : Matrix ι (κ ⊕ α) ℂ} (hE : E₀ᴴ * E₀ = 1) (V : Matrix κ κ ℂ)
    (M M' : Matrix (κ ⊕ α) κ ℂ) :
    (E₀ * M * V)ᴴ * (E₀ * M' * V) = Vᴴ * (Mᴴ * M') * V := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc Vᴴ * (Mᴴ * E₀ᴴ) * (E₀ * M' * V) = Vᴴ * (Mᴴ * (E₀ᴴ * E₀) * M') * V := by
        simp only [Matrix.mul_assoc]
    _ = Vᴴ * (Mᴴ * M') * V := by rw [hE, Matrix.mul_one]

omit [Fintype ι] in
omit [DecidableEq α] in
theorem sandwich' (E₀ : Matrix ι (κ ⊕ α) ℂ) {V : Matrix κ κ ℂ} (hV : V * Vᴴ = 1)
    (M : Matrix (κ ⊕ α) κ ℂ) :
    (E₀ * M * V) * (E₀ * M * V)ᴴ = E₀ * (M * Mᴴ) * E₀ᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc E₀ * M * V * (Vᴴ * (Mᴴ * E₀ᴴ)) = E₀ * (M * (V * Vᴴ) * Mᴴ) * E₀ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = E₀ * (M * Mᴴ) * E₀ᴴ := by rw [hV, Matrix.mul_one]

omit [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] in
theorem exists_isometry {β : Type*} [Fintype β] [DecidableEq β]
    (h : Fintype.card β ≤ Fintype.card ι) : ∃ E₀ : Matrix ι β ℂ, E₀ᴴ * E₀ = 1 := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨Matrix.of fun r s => if r = f s then 1 else 0, ?_⟩
  ext s s'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (f s)]
  · by_cases hs : s = s'
    · simp [hs]
    · have hne : f s ≠ f s' := fun e => hs (f.injective e)
      simp [hs, hne]
  · intro r _ hr
    simp [hr]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- The loop of the witness frame, embedded isometrically and read in the frame `V`. -/
theorem loop_of_diagonal (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hc : ∀ j j', j ≠ j' → ax j = ax j' → slot j ≠ slot j') (hS : ∀ j, slot j + 1 ≤ S)
    {E₀ : Matrix ι (κ ⊕ α) ℂ} (hE : E₀ᴴ * E₀ = 1) {V : Matrix κ κ ℂ}
    (hV : V ∈ unitary (Matrix κ κ ℂ)) :
    ∃ Q Q' : ℝ → Matrix ι ι ℂ, HorizontalLoop Q Q' (fun t => E₀ * wF S slot ax p t * V)
      (fun t => E₀ * wF' S slot ax p t * V) := by
  have hVV : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  have hVV' : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  refine ⟨_, _, horizontalLoop_of_frame _ _ ?_ ?_ ?_ ?_ ?_⟩
  · intro t r i
    have h1 : ∀ r k, HasDerivAt (fun u => (E₀ * wF S slot ax p u) r k)
        ((E₀ * wF' S slot ax p t) r k) t :=
      fun r k => (hasDerivAt_mul (A := fun _ => E₀) (A' := 0) (B := wF S slot ax p)
        (B' := wF' S slot ax p t) (fun _ _ => hasDerivAt_const _ _)
        (hasDerivAt_wF S slot ax p t) r k).congr_deriv (by rw [Matrix.zero_mul, zero_add])
    exact (hasDerivAt_mul (A := fun u => E₀ * wF S slot ax p u) (A' := E₀ * wF' S slot ax p t)
      (B := fun _ => V) (B' := 0) h1 (fun _ _ => hasDerivAt_const _ _) r i).congr_deriv
        (by rw [Matrix.mul_zero, add_zero])
  · intro r i
    exact continuous_mul_entry (A := fun t => E₀ * wF' S slot ax p t) (B := fun _ => V)
      (continuous_mul_entry (A := fun _ => E₀) (B := wF' S slot ax p)
        (fun _ _ => continuous_const) (continuous_wF' S slot ax p))
      (fun _ _ => continuous_const) r i
  · intro t
    rw [sandwich hE, wF_frame hp hc, Matrix.mul_one, hVV']
  · intro t
    rw [sandwich hE, wF_horizontal hp hc, Matrix.mul_zero, Matrix.zero_mul]
  · rw [sandwich' E₀ hVV, sandwich' E₀ hVV, wF_closed ax p hS]

theorem holonomy_of_diagonal (hS : ∀ j, slot j + 1 ≤ S) {E₀ : Matrix ι (κ ⊕ α) ℂ}
    (hE : E₀ᴴ * E₀ = 1) (V : Matrix κ κ ℂ) :
    holonomy (fun t => E₀ * wF S slot ax p t * V) =
      Vᴴ * (diagonal fun j => E (-(2 * Real.pi * p j)) 1) * V := by
  change (E₀ * wF S slot ax p 0 * V)ᴴ * (E₀ * wF S slot ax p 1 * V) = _
  rw [sandwich hE, wF_holonomy ax p hS]

end Assemble

/-! ### Every gate, every `N ≥ n + 1` -/

omit [Fintype α] [DecidableEq α] in
/-- A unitary gate in the frame of its unit-interval logarithm. -/
theorem gate_eq_conj_diagonal {Γ : Matrix κ κ ℂ} (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) :
    ∃ (q : κ → ℝ) (V : Matrix κ κ ℂ), (∀ j, 0 ≤ q j ∧ q j ≤ 1) ∧
      V ∈ unitary (Matrix κ κ ℂ) ∧
      Γ = Vᴴ * (diagonal fun j => E (-(2 * Real.pi * q j)) 1) * V ∧
      Γ.charpoly.roots = Finset.univ.val.map fun j =>
        Complex.exp (-(2 * Real.pi * Complex.I) * (q j : ℂ)) := by
  obtain ⟨hP0, hP1, hexp⟩ := spectralLog_isUnitLog Γ hΓ
  have hP := hP0.isHermitian
  refine ⟨fun j => hP.eigenvalues j, star (hP.eigenvectorUnitary : Matrix κ κ ℂ),
    fun j => eigenvalues_mem_unit hP hP0 hP1 j, Unitary.star_mem hP.eigenvectorUnitary.2, ?_,
    roots_gate hP hexp⟩
  conv_lhs => rw [← hexp, exp_smul_conj_diagonal hP, eigenUnit_conj]
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  congr 3
  funext j
  exact (E_one_eq _).symm

omit [Fintype α] [DecidableEq α] in
/-- for every unitary gate `Γ` on `ℂ^n` and every `N ≥ n + 1` there is a
closed curve of rank-`n` projections of `ℂ^N` in the bridge's class with holonomy `Γ`. -/
theorem exists_loop_of_gate {ι : Type*} [Fintype ι] (Γ : Matrix κ κ ℂ)
    (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (hN : Fintype.card κ + 1 ≤ Fintype.card ι) :
    ∃ (Q Q' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ),
      HorizontalLoop Q Q' F F' ∧ holonomy F = Γ := by
  obtain ⟨q, V, hq, hV, hΓq, -⟩ := gate_eq_conj_diagonal hΓ
  obtain ⟨E₀, hE⟩ := exists_isometry (β := κ ⊕ Unit) (ι := ι)
    (by rw [Fintype.card_sum, Fintype.card_unit]; exact hN)
  obtain ⟨Q, Q', hL⟩ := loop_of_diagonal (S := Fintype.card κ) (slot := pos)
    (fun _ => ()) q hq (fun j j' h _ => pos_ne h) pos_lt hE hV
  exact ⟨Q, Q', _, _, hL, (holonomy_of_diagonal _ q pos_lt hE V).trans hΓq.symm⟩

omit [Fintype α] [DecidableEq α] in
/-- The regime of the source's question is not empty: for every unitary gate and every `N` with
`n + 1 ≤ N < 2n - k` there is a loop, and its margin is positive. -/
theorem exists_loop_in_regime {ι : Type*} [Fintype ι] (Γ : Matrix κ κ ℂ)
    (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (h1 : Fintype.card κ + 1 ≤ Fintype.card ι)
    (h2 : Fintype.card ι + unitCount Γ < 2 * Fintype.card κ) :
    ∃ (Q Q' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ), HorizontalLoop Q Q' F F' ∧
      holonomy F = Γ ∧ 0 < absArgDesc (holonomy F) (Fintype.card ι - Fintype.card κ) := by
  obtain ⟨Q, Q', F, F', hL, hhol⟩ := exists_loop_of_gate (ι := ι) Γ hΓ h1
  refine ⟨Q, Q', F, F', hL, hhol, ?_⟩
  rw [hhol, absArgDesc_pos_iff Γ hΓ]
  omega

end

end Isoholonomic.Frames.IsoholonomicWitness
