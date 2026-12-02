import ProjectedShapley.ActionNetValue
import Mathlib.Topology.MetricSpace.Cauchy

/-! # Backward induction and the log-rate limit for a compact action set -/

open Set Filter Function
open scoped Topology

namespace ProjectedShapley

variable {A B X : Type*}

def boundedPayoff (w : X → ℝ) : Prop := ∃ M : ℝ, ∀ x, |w x| ≤ M

noncomputable def setShapley (s : Set A) (t : Set B)
    (r : X → A → B → ℝ) (next : X → A → B → X) (w : X → ℝ) (x : X) : ℝ :=
  setOrderedValue s t (fun a b => r x a b + w (next x a b))

theorem boundedPayoff_shift {w : X → ℝ} (h : boundedPayoff w) (c : ℝ) :
    boundedPayoff (fun x => w x + c) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M + |c|, fun x => (abs_add_le _ _).trans (by linarith [hM x])⟩

section Iteration

variable {s : Set A} {t : Set B} (hs : s.Nonempty) (ht : t.Nonempty)
variable {r : X → A → B → ℝ} {next : X → A → B → X} {M : ℝ}
variable (hr : ∀ x a, a ∈ s → ∀ b, b ∈ t → |r x a b| ≤ M)
include hr

private theorem stageScore_bounded {w : X → ℝ} {N : ℝ} (hw : ∀ x, |w x| ≤ N) (x : X) :
    ∀ a ∈ s, ∀ b ∈ t, |r x a b + w (next x a b)| ≤ M + N := by
  intro a ha b hb
  exact (abs_add_le _ _).trans (by linarith [hr x a ha b hb, hw (next x a b)])

include hs ht

theorem setShapley_bounded {w : X → ℝ} (hw : boundedPayoff w) :
    boundedPayoff (setShapley s t r next w) := by
  obtain ⟨N, hN⟩ := hw
  exact ⟨M + N, fun x => setOrderedValue_bounded hs ht (stageScore_bounded hr hN x)⟩

theorem setShapley_mono {v w : X → ℝ} (hv : boundedPayoff v) (hw : boundedPayoff w)
    (hle : v ≤ w) : setShapley s t r next v ≤ setShapley s t r next w := by
  obtain ⟨N, hN⟩ := hv
  obtain ⟨P, hP⟩ := hw
  exact fun x => setOrderedValue_mono_of_bounded hs ht (stageScore_bounded hr hN x)
    (stageScore_bounded hr hP x) (fun a _ b _ => by linarith [hle (next x a b)])

theorem setShapley_shift {w : X → ℝ} (hw : boundedPayoff w) (c : ℝ) :
    setShapley s t r next (fun x => w x + c) =
      fun x => setShapley s t r next w x + c := by
  obtain ⟨N, hN⟩ := hw
  funext x
  simp only [setShapley, ← add_assoc, setOrderedValue_shift_of_bounded hs ht
    (stageScore_bounded hr hN x)]

variable (next)

theorem setShapley_iterate_bracket
    (v : X → ℝ) (hv : boundedPayoff v) (l u : ℝ)
    (hlo : ∀ x, v x + l ≤ setShapley s t r next v x)
    (hhi : ∀ x, setShapley s t r next v x ≤ v x + u)
    (w : X → ℝ) (hw : boundedPayoff w) (L U : ℝ)
    (hL : ∀ x, v x + L ≤ w x) (hU : ∀ x, w x ≤ v x + U)
    (n : ℕ) (x : X) :
    v x + (L + (n : ℝ) * l) ≤ ((setShapley s t r next)^[n]) w x ∧
      ((setShapley s t r next)^[n]) w x ≤ v x + (U + (n : ℝ) * u) := by
  let F := setShapley s t r next
  have hbounded (n : ℕ) : boundedPayoff ((F^[n]) w) := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact setShapley_bounded hs ht hr ih
  induction n generalizing x with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, add_zero, Function.iterate_zero_apply] using
      And.intro (hL x) (hU x)
  | succ n ih =>
    have lb := setShapley_mono hs ht (next := next) hr (boundedPayoff_shift hv (L + (n : ℝ) * l))
      (hbounded n) (fun y => (ih y).1) x
    have ub := setShapley_mono hs ht (next := next) hr (hbounded n)
      (boundedPayoff_shift hv (U + (n : ℝ) * u)) (fun y => (ih y).2) x
    rw [setShapley_shift hs ht hr hv] at lb ub
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    change v x + (L + ((n : ℝ) + 1) * l) ≤ F ((F^[n]) w) x ∧
      F ((F^[n]) w) x ≤ v x + (U + ((n : ℝ) + 1) * u)
    exact ⟨by linarith [hlo x], by linarith [hhi x]⟩

end Iteration

end ProjectedShapley
