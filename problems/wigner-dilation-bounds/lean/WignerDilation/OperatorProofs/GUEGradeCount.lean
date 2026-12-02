import WignerDilation.OperatorProofs.GUEContourFiber

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

open Equiv

variable {p d : ℕ}

local notation "Dart" => Fin (2 * p)

private abbrev KeepSets (p s : ℕ) := {S : Finset (Fin (2 * p)) // Sᶜ.card = s}

private theorem card_keepSets_le (p s : ℕ) : Nat.card (KeepSets p s) ≤ (2 * p) ^ s := by
  let f (u : KeepSets p s) : {R : Finset (Fin (2 * p)) // R.card = s} := ⟨u.valᶜ, u.prop⟩
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    exact compl_injective (congrArg Subtype.val h)
  exact (Nat.card_le_card_of_injective f hf).trans
    (by simpa only [Fintype.card_fin] using card_removed_sets_le (D := Fin (2 * p)) s)

private abbrev FaceChanges (S : Finset Dart) (s : ℕ) :=
  {F : ↥S → ↥S // Fintype.card {x // F x ≠ retainedRotation (finRotate (2 * p)) S x} ≤ s}

private theorem card_faceChanges_le (S : Finset Dart) (s : ℕ) :
    Nat.card (FaceChanges S s) ≤ ((2 * p) ^ 2 + 1) ^ s := by
  have h := card_sparse_changes_le (fun x ↦ retainedRotation (finRotate (2 * p)) S x) s
  have hc := Finset.card_le_univ S
  rw [Fintype.card_fin] at hc
  simp only [Fintype.card_coe] at h
  refine h.trans (Nat.pow_le_pow_left ?_ s)
  rw [pow_two]
  exact Nat.add_le_add_right (Nat.mul_le_mul hc hc) _

open Classical in
/-- The actual positive Wick deficit slice has a polynomial-in-length encoding cost per dart. -/
theorem realCard_coloredGUEWickDeficit_le (hp : 0 < p) [Nonempty (Fin d)] (r : ℕ) :
    (Nat.card {X : ColoredGUEWick p d // coloredGUEWickDeficit X = r} : ℝ) ≤
      (1 + Real.sqrt d) ^ (2 * p) *
        (8 * (d : ℝ) ^ 2 * (((2 * p + 1 : ℕ) : ℝ) ^ 10)) ^ r := by
  classical
  let s := 2 * r
  let C := {X : ColoredGUEWick p d // coloredGUEWickDeficit X = r}
  let W : ℝ := (1 + Real.sqrt d) ^ (2 * p) * (2 : ℝ) ^ s
  let A : ℝ := ((2 * p : ℕ) : ℝ) ^ s * (d : ℝ) ^ s
  let B : ℝ := ((((2 * p) ^ 2 + 1 : ℕ) : ℝ) ^ s)
  let keep (x : C) : KeepSets p s :=
    ⟨coloredGUEWickRetained hp x.val, (card_coloredGUEWickRemoved hp x.val).trans
      (congrArg (2 * ·) x.prop)⟩
  have outer (K : KeepSets p s) :
      (Nat.card {x : C // keep x = K} : ℝ) ≤ B * (A * W) := by
    let fiber := {x : C // keep x = K}
    have hk (x : fiber) : coloredGUEWickRetained hp x.val.val = K.val :=
      congrArg Subtype.val x.prop
    let face (x : fiber) : FaceChanges K.val s :=
      ⟨keptGUEFaceOn hp x.val.val K.val (hk x),
        (keptGUEFaceOn_card_changes hp x.val.val K.val (hk x)).trans_eq K.prop⟩
    have inner (F : FaceChanges K.val s) :
        (Nat.card {x : fiber // face x = F} : ℝ) ≤ A * W := by
      let code (x : {x : fiber // face x = F}) : FixedGUEContour (d := d) hp K.val F.val :=
        ⟨x.val.val.val, ⟨hk x.val, congrArg Subtype.val x.prop⟩⟩
      have hinj : Function.Injective code := by
        intro x y he
        have hh : x.val.val.val = y.val.val.val :=
          congrArg (fun z : FixedGUEContour hp K.val F.val ↦ z.val) he
        exact Subtype.ext (Subtype.ext (Subtype.ext hh))
      have hc := Nat.card_le_card_of_injective code hinj
      have h := realCard_fixedGUEContour_le (d := d) hp K.val F.val
      rw [K.prop] at h
      have hs := Finset.card_le_univ K.val
      rw [Fintype.card_fin] at hs
      have hL : (1 : ℝ) ≤ 1 + Real.sqrt d := by linarith [Real.sqrt_nonneg (d : ℝ)]
      refine (Nat.cast_le.mpr hc).trans (h.trans ?_)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hs) (by positivity)) (by positivity)
    have h := realCard_le_of_fiber_le face (A * W) inner
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by dsimp [A, W]; positivity))
    dsimp [B]
    exact_mod_cast card_faceChanges_le K.val s
  have h := realCard_le_of_fiber_le keep (B * (A * W)) outer
  have hK : (Nat.card (KeepSets p s) : ℝ) ≤ ((2 * p : ℕ) : ℝ) ^ s := by
    exact_mod_cast card_keepSets_le p s
  refine h.trans ((mul_le_mul_of_nonneg_right hK (by dsimp [A, B, W]; positivity)).trans ?_)
  dsimp [A, B, W, s]
  push_cast
  let q := 2 * (p : ℝ) + 1
  have hq : 1 ≤ q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) p]
  have hp' : (2 * (p : ℝ)) ^ (2 * r) ≤ q ^ (2 * r) :=
    pow_le_pow_left₀ (by positivity) (by dsimp [q]; linarith) _
  have hq' : ((2 * (p : ℝ)) ^ 2 + 1) ^ (2 * r) ≤ (q ^ 2) ^ (2 * r) :=
    pow_le_pow_left₀ (by positivity) (by dsimp [q]; nlinarith) _
  have hpow : q ^ (2 * r) * (q ^ 2) ^ (2 * r) * q ^ (2 * r) = (q ^ 8) ^ r := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
    congr 1
    omega
  calc
    _ ≤ q ^ (2 * r) * ((q ^ 2) ^ (2 * r) *
        (q ^ (2 * r) * (d : ℝ) ^ (2 * r) *
          ((1 + Real.sqrt d) ^ (2 * p) * (2 : ℝ) ^ (2 * r)))) := by gcongr
    _ = (1 + Real.sqrt d) ^ (2 * p) *
      (4 * (d : ℝ) ^ 2 * q ^ 8) ^ r := by
        have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by rw [pow_mul]; norm_num
        have hd' : ((d : ℝ) ^ 2) ^ r = (d : ℝ) ^ (2 * r) := (pow_mul _ _ _).symm
        calc
          _ = (1 + Real.sqrt d) ^ (2 * p) *
              ((2 : ℝ) ^ (2 * r) * (d : ℝ) ^ (2 * r) *
                (q ^ (2 * r) * (q ^ 2) ^ (2 * r) * q ^ (2 * r))) := by ring
          _ = _ := by rw [hpow, mul_pow, mul_pow, h4, hd']
    _ ≤ _ := by
      change (1 + Real.sqrt d) ^ (2 * p) * (4 * (d : ℝ) ^ 2 * q ^ 8) ^ r ≤
        (1 + Real.sqrt d) ^ (2 * p) * (8 * (d : ℝ) ^ 2 * q ^ 10) ^ r
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul _ (pow_le_pow_right₀ hq (by decide)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end WignerDilation.OperatorProofs
