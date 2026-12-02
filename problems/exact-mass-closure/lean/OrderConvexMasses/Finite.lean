import OrderConvexMasses.RankOne
import Mathlib.Tactic.Linarith

/-!
# Finite matricial moment data
-/

open scoped ComplexOrder MatrixOrder

namespace OrderConvexMasses

open Matrix

variable {n ι k : Type*} [Fintype n] [Fintype ι]

/-- The trace budget is written with real values, since a positive matrix has real trace. -/
def budget (A : Matrix n n ℂ) : ℝ := A.trace.re

@[simp] theorem budget_zero : budget (0 : Matrix n n ℂ) = 0 := by simp [budget]

@[simp] theorem budget_add (A B : Matrix n n ℂ) : budget (A + B) = budget A + budget B := by
  simp [budget, trace_add]

@[simp] theorem budget_smul (A : Matrix n n ℂ) (r : ℝ) : budget (r • A) = r * budget A := by
  simp [budget, trace_smul]

theorem budget_nonneg {A : Matrix n n ℂ} (hA : 0 ≤ A) : 0 ≤ budget A :=
  (RCLike.nonneg_iff.mp hA.posSemidef.trace_nonneg).1

/-- Finite atomic moment equations for a basis of tests. -/
def Represents (F : k → ι → Matrix n n ℂ) (y : k → ℝ) (A : ι → Matrix n n ℂ) : Prop :=
  (∀ i, 0 ≤ A i) ∧ ∀ j, ∑ i, pair (F j i) (A i) = y j

/-- All exact masses at one designated site. -/
def massSet (F : k → ι → Matrix n n ℂ) (y : k → ℝ) (i₀ : ι) : Set (Matrix n n ℂ) :=
  {A | ∃ U, Represents F y U ∧ U i₀ = A}

/-- Every obstruction admits a rank-one increment from a feasible lower endpoint. -/
theorem failure_iff (F : k → ι → Matrix n n ℂ) (y : k → ℝ) (i₀ : ι) :
    ¬ OrderConvex (massSet F y i₀) ↔
      ∃ (U V : ι → Matrix n n ℂ) (u : n → ℂ),
        Represents F y U ∧ Represents F y V ∧ U i₀ + outer u ≤ V i₀ ∧
        ∀ W, Represents F y W → W i₀ ≠ U i₀ + outer u := by
  classical
  rw [orderConvex_iff_rankOneClosed]
  constructor
  · intro h
    unfold RankOneClosed at h
    push Not at h
    obtain ⟨A, ⟨U, hU, rfl⟩, B, ⟨V, hV, rfl⟩, u, huv, hex⟩ := h
    exact ⟨U, V, u, hU, hV, huv, fun W hw he ↦ hex ⟨W, hw, he⟩⟩
  · rintro ⟨U, V, u, hU, hV, hle, hfail⟩ h
    obtain ⟨W, hw, he⟩ := h (U i₀) ⟨U, hU, rfl⟩ (V i₀) ⟨V, hV, rfl⟩ u hle
    exact hfail W hw he

/-- Polynomial Gram factorization of a Hermitian positive matrix. -/
theorem nonneg_iff_gram (A : Matrix n n ℂ) : 0 ≤ A ↔ ∃ B : Matrix n n ℂ, A = Bᴴ * B := by
  classical
  simpa only [star_eq_conjTranspose] using
    (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := A))

/-- Finite representation in Gram coordinates. All constraints are polynomial in real and
imaginary parts. -/
theorem represents_iff_gram (F : k → ι → Matrix n n ℂ) (y : k → ℝ) (A : ι → Matrix n n ℂ) :
    Represents F y A ↔
      ∃ G : ι → Matrix n n ℂ, (∀ i, A i = (G i)ᴴ * G i) ∧
        ∀ j, ∑ i, pair (F j i) (A i) = y j := by
  constructor
  · rintro ⟨hA, hF⟩
    choose G hG using fun i ↦ (nonneg_iff_gram (A i)).mp (hA i)
    exact ⟨G, hG, hF⟩
  · rintro ⟨G, hG, hF⟩
    exact ⟨fun i ↦ (nonneg_iff_gram (A i)).mpr ⟨G i, hG i⟩, hF⟩

/-- A purely polynomial witness for failure, using Gram factors at both endpoints
and for the upper gap. -/
theorem failure_iff_gram (F : k → ι → Matrix n n ℂ) (y : k → ℝ) (i₀ : ι) :
    ¬ OrderConvex (massSet F y i₀) ↔
      ∃ (U V : ι → Matrix n n ℂ) (u : n → ℂ) (K : Matrix n n ℂ),
        Represents F y (fun i ↦ (U i)ᴴ * U i) ∧
        Represents F y (fun i ↦ (V i)ᴴ * V i) ∧
        (V i₀)ᴴ * V i₀ - ((U i₀)ᴴ * U i₀ + outer u) = Kᴴ * K ∧
        ∀ W : ι → Matrix n n ℂ, Represents F y (fun i ↦ (W i)ᴴ * W i) →
          (W i₀)ᴴ * W i₀ ≠ (U i₀)ᴴ * U i₀ + outer u := by
  classical
  rw [failure_iff]
  constructor
  · rintro ⟨A, B, u, hA, hB, hab, hw⟩
    obtain ⟨U, hU, hUF⟩ := (represents_iff_gram F y A).mp hA
    obtain ⟨V, hV, hVF⟩ := (represents_iff_gram F y B).mp hB
    have hA' : A = fun i ↦ (U i)ᴴ * U i := funext hU
    have hB' : B = fun i ↦ (V i)ᴴ * V i := funext hV
    obtain ⟨K, hK⟩ := (nonneg_iff_gram _).mp (Matrix.le_iff.mp hab).nonneg
    exact ⟨U, V, u, K, hA' ▸ hA, hB' ▸ hB, by simpa [hU, hV] using hK,
      fun W hW ↦ by simpa [hU] using hw _ hW⟩
  · rintro ⟨U, V, u, K, hU, hV, hK, hw⟩
    have hle := (Matrix.le_iff).mpr ((nonneg_iff_gram _).mpr ⟨K, hK⟩).posSemidef
    refine ⟨_, _, u, hU, hV, hle, ?_⟩
    intro W hW h
    obtain ⟨G, hG, hGF⟩ := (represents_iff_gram F y W).mp hW
    have hW' : W = fun i ↦ (G i)ᴴ * G i := funext hG
    exact hw G (hW' ▸ hW) (by simpa [hG] using h)

end OrderConvexMasses
