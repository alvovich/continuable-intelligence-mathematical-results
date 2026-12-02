import WignerDilation.OperatorProofs.GUEGradeCount
import WignerDilation.OperatorProofs.GUESquareSumMoment
import Mathlib.Algebra.Order.Field.GeomSum

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv Matrix MeasureTheory ProbabilityTheory

variable {d p N : ℕ}

private theorem coloredGUEWick_orbits_le (hp : 0 < p) (X : ColoredGUEWick p d) :
    Nat.card (RotationVertex (coloredGUEWickRotation X)) ≤ p + 1 := by
  let T := coloredGUEWickTree hp X
  have h := (SimpleGraph.isTree_iff_connected_and_card.mp T.prop.2).2
  have hk := card_retainedRibbonDarts X.prop.1 T.val T.prop.1
  have hK := Finset.card_le_univ (retainedRibbonDarts X.prop.1 T.val T.prop.1)
  rw [hk, Fintype.card_fin] at hK
  omega

private theorem coloredGUEWickDeficit_le (hp : 0 < p) (X : ColoredGUEWick p d) :
    coloredGUEWickDeficit X ≤ p := by
  have h : Nonempty (RotationVertex (coloredGUEWickRotation X)) :=
    ⟨rotationVertex _ ⟨0, by omega⟩⟩
  have hp' : 0 < Nat.card (RotationVertex (coloredGUEWickRotation X)) := Nat.card_pos
  unfold coloredGUEWickDeficit
  omega

private theorem coloredWickWeight_eq (hp : 0 < p) (hN : 0 < N) (X : ColoredGUEWick p d) :
    (N : ℝ) ^ Nat.card (RotationVertex (coloredGUEWickRotation X)) * ((N : ℝ)⁻¹) ^ p =
      (N : ℝ) * ((N : ℝ)⁻¹) ^ coloredGUEWickDeficit X := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff
    (pow_ne_zero _ hN') (pow_ne_zero _ hN'), ← pow_add]
  have h := coloredGUEWick_orbits_le hp X
  have hv : Nat.card (RotationVertex (coloredGUEWickRotation X)) + coloredGUEWickDeficit X =
      p + 1 := by
    unfold coloredGUEWickDeficit
    omega
  rw [hv, pow_succ, mul_comm]

open Classical in
private theorem sum_coloredRealWickGroup (hp : 0 < p) :
    (∑ X : ColoredGUEWick p d, (N : ℝ) *
        ((N : ℝ)⁻¹) ^ coloredGUEWickDeficit X) =
      ∑ r : Fin (p + 1),
        (Nat.card {X : ColoredGUEWick p d // coloredGUEWickDeficit X = r.val} : ℝ) *
          ((N : ℝ) * ((N : ℝ)⁻¹) ^ r.val) := by
  classical
  let C (r : Fin (p + 1)) := {X : ColoredGUEWick p d // coloredGUEWickDeficit X = r.val}
  let e : ColoredGUEWick p d ≃ Σ r : Fin (p + 1), C r :=
    { toFun := fun x ↦ ⟨⟨coloredGUEWickDeficit x,
          Nat.lt_succ_of_le (coloredGUEWickDeficit_le hp x)⟩, ⟨x,rfl⟩⟩
      invFun := fun x ↦ x.2.val
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨r,hr⟩,⟨x,hx⟩⟩
        dsimp only at hx
        subst r
        rfl }
  calc
    _ = ∑ x : Σ r : Fin (p + 1), C r, (N : ℝ) * ((N : ℝ)⁻¹) ^ x.1.val :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card]

open Classical in
private theorem coloredRealWickMoment_le (hp : 0 < p) (hN : 0 < N) [Nonempty (Fin d)]
    (hbound : 8 * (d : ℝ) ^ 2 * (2 * (p : ℝ) + 1) ^ 10 / (N : ℝ) ≤ 1 / 2) :
    (∑ X : ColoredGUEWick p d,
        (N : ℝ) ^ Nat.card (RotationVertex (coloredGUEWickRotation X)) * ((N : ℝ)⁻¹) ^ p) ≤
      2 * (N : ℝ) * (1 + Real.sqrt d) ^ (2 * p) := by
  classical
  let L : ℝ := 1 + Real.sqrt d
  let K : ℝ := 8 * (d : ℝ) ^ 2 * (2 * (p : ℝ) + 1) ^ 10
  let x := K / (N : ℝ)
  have hx : x ≤ 1 / 2 := hbound
  have hxn : 0 ≤ x := by dsimp [x,K]; positivity
  have hgeometric : (∑ r : Fin (p + 1), x ^ r.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range]
    apply (mul_le_mul_iff_left₀ (show 0 < 1 - x by linarith)).mp
    rw [geom_sum_mul_neg]
    have hp' : 0 ≤ x ^ (p + 1) := pow_nonneg hxn _
    linarith
  simp_rw [coloredWickWeight_eq hp hN]
  rw [sum_coloredRealWickGroup hp]
  calc
    _ ≤ ∑ r : Fin (p + 1), ((N : ℝ) * L ^ (2 * p)) * x ^ r.val := by
      apply Finset.sum_le_sum
      intro r _
      have h := realCard_coloredGUEWickDeficit_le (d := d) hp r.val
      push_cast at h
      have haux := mul_le_mul_of_nonneg_right h
        (by positivity : 0 ≤ (N : ℝ) * ((N : ℝ)⁻¹) ^ r.val)
      dsimp [x, L, K]
      rw [div_eq_mul_inv, mul_pow]
      convert haux using 1
      ring
    _ = (N : ℝ) * L ^ (2 * p) * (∑ r : Fin (p + 1), x ^ r.val) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      dsimp [L]
      rw [show (2 : ℝ) * N * (1 + Real.sqrt d) ^ (2 * p) =
        N * (1 + Real.sqrt d) ^ (2 * p) * 2 by ring]
      exact mul_le_mul_of_nonneg_left hgeometric (by positivity)

open Classical in
private theorem sum_filter_gueRealWick (p d N : ℕ) :
    (∑ a : {a : Perm (Fin (2 * p)) // IsWickPair a}, ∑ c : Fin p → Fin d,
       if ∀ x, doubledColor c (a.val x) = doubledColor c x then
         (N : ℝ) ^ Nat.card (RotationVertex (finRotate (2 * p) * a.val)) * ((N : ℝ)⁻¹) ^ p
       else 0) =
      ∑ X : ColoredGUEWick p d,
        (N : ℝ) ^ Nat.card (RotationVertex (coloredGUEWickRotation X)) * ((N : ℝ)⁻¹) ^ p := by
  classical
  let P := {a : Perm (Fin (2 * p)) // IsWickPair a} × (Fin p → Fin d)
  let ok (x : P) := ∀ e, doubledColor x.2 (x.1.val e) = doubledColor x.2 e
  let w (x : P) := (N : ℝ) ^ Nat.card (RotationVertex (finRotate (2 * p) * x.1.val)) *
    ((N : ℝ)⁻¹) ^ p
  change (∑ a, ∑ c, if ok (a,c) then w (a,c) else 0) = _
  rw [← Fintype.sum_prod_type (fun z : P ↦ if ok z then w z else 0), ← Finset.sum_filter,
    ← Finset.sum_attach]
  let S := Finset.univ.filter ok
  let e : {z : P // z ∈ S} ≃ ColoredGUEWick p d :=
    { toFun := fun z ↦ ⟨(z.val.1.val,z.val.2), z.val.1.prop, (Finset.mem_filter.mp z.prop).2⟩
      invFun := fun z ↦ ⟨(⟨z.val.1,z.prop.1⟩,z.val.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.prop.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.sum_equiv e _ _ fun z ↦ rfl

/-- The sharp logarithmic-moment bound for the literal, independently generated GUE matrices. -/
theorem integral_realTrace_gueSquareSum_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hd : 0 < d) (hN : 0 < N) (hp : 0 < p)
    (g : (Fin d × (Fin N × Fin N)) → Ω → ℝ) (hI : iIndepFun g μ)
    (hg : ∀ s, HasLaw (g s) (gaussianReal 0 1) μ)
    (hbudget : 8 * (d : ℝ) ^ 2 * (2 * (p : ℝ) + 1) ^ 10 / (N : ℝ) ≤ 1 / 2) :
    (∫ ω, (Matrix.trace ((∑ i, gueMatrix (fun a ↦ g (i,a) ω) *
      gueMatrix (fun a ↦ g (i,a) ω)) ^ p)).re ∂μ) ≤
      2 * (N : ℝ) * (1 + Real.sqrt d) ^ (2 * p) := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [integral_realTrace_gueSquareSum_succ_eq_colored_pairings g hI hg k, sum_filter_gueRealWick]
  exact coloredRealWickMoment_le hp hN hbudget

end WignerDilation.OperatorProofs
