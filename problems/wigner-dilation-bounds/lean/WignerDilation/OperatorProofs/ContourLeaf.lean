import WignerDilation.OperatorProofs.WickOrbitCoefficients
import WignerDilation.OperatorProofs.ContourDelete

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

private noncomputable def twoOrbitDarts {D : Type*} (q : Perm D)
    (r : PairOrbit q × Bool) : D :=
  if r.2 then q (pairOrbitRep r.1) else pairOrbitRep r.1

private theorem twoOrbitDarts_orbit {D : Type*} (q : Perm D) (r : PairOrbit q × Bool) :
    pairOrbit q (twoOrbitDarts q r) = r.1 := by
  rcases r with ⟨x,b⟩
  cases b <;> simp [twoOrbitDarts, pairOrbit_partner, pairOrbit_pairOrbitRep]

private theorem twoOrbitDarts_injective {D : Type*} (q : Perm D) (h : ∀ x, q x ≠ x) :
    Function.Injective (twoOrbitDarts q) := by
  rintro ⟨r,b⟩ ⟨s,c⟩ he
  have hs : r = s := by simpa only [twoOrbitDarts_orbit] using congrArg (pairOrbit q) he
  subst s
  cases b <;> cases c
  · rfl
  · exact (h _ he.symm).elim
  · exact (h _ he).elim
  · rfl

/-- When all cycles contain at least two darts, there are at most half as many cycles as darts. -/
theorem card_rotation_orbits_le_half {D : Type*} [Fintype D] (q : Perm D)
    (h : ∀ x, q x ≠ x) :
    2 * Nat.card (PairOrbit q) ≤ Fintype.card D := by
  classical
  have hle := Fintype.card_le_of_injective (twoOrbitDarts q) (twoOrbitDarts_injective q h)
  rw [Fintype.card_prod, Fintype.card_bool] at hle
  simpa only [Nat.card_eq_fintype_card, Nat.mul_comm 2] using hle

/-- A one-face pairing on the zero-deficit slice has an adjacent Wick pair. -/
theorem exists_adjacent_wick_pair {D : Type*} [Fintype D] {p : ℕ} (a gamma : Perm D)
    (ha : IsWickPair a) (hc : Fintype.card D = 2 * p)
    (horbits : p < Nat.card (PairOrbit (gamma * a))) :
    ∃ x, a x = gamma x := by
  classical
  have hinv (x : D) : a (a x) = x := by
    simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
      congrArg (fun f : Perm D ↦ f x) ha.1
  by_contra hno
  have hn (x : D) : (gamma * a) x ≠ x := by
    intro hf
    have hx := hinv x
    exact hno ⟨a x, hx.trans hf.symm⟩
  have hle := card_rotation_orbits_le_half (gamma * a) hn
  omega

end WignerDilation.OperatorProofs

namespace WignerDilation.OperatorProofs

open Equiv

private theorem skipDart_of_fixed {D : Type*} [DecidableEq D] (p : Perm D) (x : D)
    (h : p x = x) : skipDart p x = p := by simp [skipDart, h, ← Perm.one_def]

/-- Removing the two consecutive darts of a leaf from the vertex rotations
gives the same face successor as removing them directly from the face. -/
theorem cut_adjacent_pair_face {D : Type*} [DecidableEq D] (a gamma : Perm D)
    (ha : IsWickPair a) (x : D) (hxy : a x = gamma x) (hn : gamma (a x) ≠ x)
    {z : D} (hzx : z ≠ x) (hzy : z ≠ a x) :
    (cutDarts (gamma * a) [x, a x] * a) z = cutDarts gamma [x, a x] z := by
  let y := a x
  let sigma := gamma * a
  have hi (w : D) : a (a w) = w := by
    simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
      congrArg (fun f : Perm D ↦ f w) ha.1
  have hxe : x ≠ y := (ha.2 x).symm
  have haX : a z ≠ x := fun he ↦ hzy (by rw [← he, hi])
  have haY : a z ≠ y := fun he ↦ hzx (a.injective he)
  have hf : sigma y = y := by
    change gamma (a (a x)) = a x
    rw [hi, hxy]
  have hf' : skipDart sigma x y = y := skipDart_preserves_fixed sigma x y hf
  have hγzY : gamma z ≠ y := fun h ↦ hzx (gamma.injective (h.trans hxy))
  by_cases hγzX : gamma z = x
  · have hγskip : skipDart gamma x y = gamma y :=
      skipDart_of_image_ne gamma x y hxe.symm hn
    have hγz : skipDart gamma x z = y := by
      rw [skipDart_predecessor gamma x z hγzX]
      exact hxy.symm
    have hσaz : sigma (a z) = x := by
      change gamma (a (a z)) = x
      rwa [hi]
    change skipDart (skipDart sigma x) y (a z) = skipDart (skipDart gamma x) y z
    rw [skipDart_of_fixed _ _ hf', skipDart_predecessor sigma x (a z) hσaz,
      skipDart_predecessor _ _ _ hγz, hγskip]
    rfl
  · have hkeepZ : z ∉ [x,y] := by simp [hzx, show z ≠ y from hzy]
    have hkeepAZ : a z ∉ [x,y] := by simp [haX,haY]
    have hkeepG : gamma z ∉ [x,y] := by simp [hγzX,hγzY]
    calc
      _ = (gamma * a * a) z := cutDarts_contour_retains_arc sigma a [x,y] hkeepAZ (by
        simpa only [sigma, Perm.mul_apply, hi] using hkeepG)
      _ = gamma z := by simp only [Perm.mul_apply, hi]
      _ = _ := (cutDarts_retains_arc gamma [x,y] hkeepZ hkeepG).symm

end WignerDilation.OperatorProofs
