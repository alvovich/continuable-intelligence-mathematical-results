import Isoholonomic.Frames.IsoholonomicSourceForm
import Isoholonomic.Frames.IsoholonomicWitnessLength

/-! # The source's bound is attained exactly from the threshold on

For a unitary gate `Γ` on `ℂ^n` with `k`
eigenvalues equal to `1`, a horizontal loop of `n`-planes in `ℂ^N` with gate `Γ` and squared
length `isoBoundSq Γ` (the source's eq. 1) exists exactly when `N ≥ 2n - k`
(`bound_attained_iff`). Below the threshold the gap of `isoholonomic_gap_arguments` is strict;
from the threshold on the loop of `exists_tight_loop` attains the bound; for `N = n` the gate
is forced to be `1` and the constant loop attains the bound `0`. -/

namespace Isoholonomic.Frames.IsoholonomicDichotomy

open Matrix Set IsoholonomicSpectrum IsoholonomicBridge IsoholonomicArguments
  IsoholonomicInvariance IsoholonomicWitness IsoholonomicWitnessLength IsoholonomicSourceForm
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem unitCount_le (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) :
    unitCount Γ ≤ Fintype.card κ := by
  have h := rank_one_sub_add_unitCount Γ hΓ
  omega

/-- A unitary gate all of whose eigenvalues are `1` is the identity. -/
theorem eq_one_of_unitCount (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ))
    (h : unitCount Γ = Fintype.card κ) : Γ = 1 := by
  obtain ⟨q, V, hq, hV, hΓq, hroots⟩ := gate_eq_conj_diagonal hΓ
  have hcard : Multiset.count 1 Γ.charpoly.roots = Multiset.card Γ.charpoly.roots := by
    change unitCount Γ = _
    rw [h, hroots, Multiset.card_map]
    exact Finset.card_univ.symm
  have hall : ∀ j, E (-(2 * Real.pi * q j)) 1 = 1 := by
    intro j
    have hx := (Multiset.count_eq_card.1 hcard)
      (Complex.exp (-(2 * Real.pi * Complex.I) * (q j : ℂ)))
      (by rw [hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))
    rw [E_one_eq]
    exact hx.symm
  have hD : (diagonal fun j => E (-(2 * Real.pi * q j)) 1) = (1 : Matrix κ κ ℂ) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext j
    exact hall j
  rw [hΓq, hD, Matrix.mul_one]
  exact Unitary.star_mul_self_of_mem hV

theorem isoBoundSq_one : isoBoundSq (1 : Matrix κ κ ℂ) = 0 := by
  rw [isoBoundSq_eq_absArgs]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ha
  have h1 : (Polynomial.X - 1 : Polynomial ℂ) = Polynomial.X - Polynomial.C 1 := by
    rw [Polynomial.C_1]
  rw [Matrix.charpoly_one, h1, Polynomial.roots_pow, Polynomial.roots_X_sub_C] at hz
  rw [Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hz), Complex.arg_one, abs_zero,
    zero_mul]

/-- The constant loop at a frame: horizontal, closed, of length `0`. -/
theorem constant_loop {E₀ : Matrix ι κ ℂ} (hE : E₀ᴴ * E₀ = 1) :
    ∃ Q Q' : ℝ → Matrix ι ι ℂ, HorizontalLoop Q Q' (fun _ => E₀) (fun _ => 0) ∧
      length Q' = 0 := by
  refine ⟨_, _, horizontalLoop_of_frame (fun _ => E₀) (fun _ => 0)
    (fun t r i => hasDerivAt_const t (E₀ r i)) (fun r i => continuous_const) (fun _ => hE)
    (fun _ => Matrix.mul_zero _) rfl, ?_⟩
  simp [length]

/-- **Attainment of the source's bound.** For a unitary gate `Γ` on `ℂ^n` with `k` eigenvalues
equal to `1`: a horizontal loop of `n`-planes in `ℂ^N` with gate `Γ` whose squared length is the
source's squared isoholonomic bound exists exactly when `2n ≤ N + k`. -/
theorem bound_attained_iff (Γ : Matrix κ κ ℂ) (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) :
    (∃ (Q Q' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ), HorizontalLoop Q Q' F F' ∧
      holonomy F = Γ ∧ length Q' ^ 2 = isoBoundSq Γ) ↔
      2 * Fintype.card κ ≤ Fintype.card ι + unitCount Γ := by
  constructor
  · rintro ⟨Q, Q', F, F', hL, rfl, hlen⟩
    by_contra hlt
    obtain ⟨_, hpos, hgap, _⟩ := isoholonomic_gap_arguments hL
    have hθ := hpos.2 (by omega)
    rw [← isoBoundSq_eq_absArgs, ← hlen] at hgap
    have h9 : 0 < absArgDesc (holonomy F) (Fintype.card ι - Fintype.card κ) ^ 2 / 9 := by
      positivity
    linarith
  · intro h
    have hk := unitCount_le Γ hΓ
    by_cases h1 : Fintype.card κ + 1 ≤ Fintype.card ι
    · exact exists_tight_loop Γ hΓ h1 h
    · have hone : Γ = 1 := eq_one_of_unitCount Γ hΓ (by omega)
      obtain ⟨E₀, hE⟩ := exists_isometry (β := κ) (ι := ι) (by omega)
      obtain ⟨Q, Q', hL, hlen⟩ := constant_loop hE
      refine ⟨Q, Q', _, _, hL, ?_, ?_⟩
      · rw [hone]
        exact hE
      · rw [hlen, hone, isoBoundSq_one]
        norm_num

end

end Isoholonomic.Frames.IsoholonomicDichotomy
