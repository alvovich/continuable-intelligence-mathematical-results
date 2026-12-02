import AdiabaticPositivity.BlockChannels
import AdiabaticPositivity.Coefficients

/-! # Literal matrix coordinates for the finite direct-sum linear maps -/

namespace AdiabaticPositivity

open Matrix

variable {I J K : Type*} {d : I → Type*} {e : J → Type*} {f : K → Type*}

abbrev BlockEntry (d : I → Type*) := Σ i, d i × d i

def blockEntries (d : I → Type*) : BlockAlg d ≃ₗ[ℂ] (BlockEntry d → ℂ) where
  toFun X a := X a.1 a.2.1 a.2.2
  invFun v i := Matrix.of fun a b => v ⟨i, a,b⟩
  left_inv X := by rfl
  right_inv v := by rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
variable [Fintype J] [DecidableEq J] [∀ j, Fintype (e j)] [∀ j, DecidableEq (e j)]

/-- Rectangular coefficient matrix, with columns indexed by the full input units. -/
noncomputable def blockCoordinates :
    (BlockAlg d →ₗ[ℂ] BlockAlg e) ≃ₗ[ℂ] Matrix (BlockEntry e) (BlockEntry d) ℂ :=
  (LinearEquiv.arrowCongr (blockEntries d) (blockEntries e)).trans LinearMap.toMatrix'

omit [Fintype I] [∀ i, Fintype (d i)] [Fintype J] [DecidableEq J] [∀ j, Fintype (e j)]
  [∀ j, DecidableEq (e j)] in
theorem blockEntries_unit (i : I) (a b : d i) :
    (blockEntries d).symm (Pi.single (⟨i, a,b⟩ : BlockEntry d) 1) =
      Pi.single i (Matrix.single a b 1) := by
  let x : BlockEntry d → ℂ := Pi.single ⟨i,a,b⟩ 1
  let Y : BlockAlg d := Pi.single i (Matrix.single a b 1)
  funext j
  ext c k
  change x ⟨j,c,k⟩ = Y j c k
  by_cases h : j = i
  · subst j
    by_cases hc : c = a <;> by_cases hk : k = b <;>
      simp [x, Y, Matrix.single_apply, Pi.single_apply, hc, hk, eq_comm]
  · have hn : (⟨j,c,k⟩ : BlockEntry d) ≠ ⟨i,a,b⟩ := fun he => h (congrArg Sigma.fst he)
    have hp : Y j = 0 := by simp [Y, Pi.single_eq_of_ne h]
    simp [x, hp, hn.symm]

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (e j)] [∀ j, DecidableEq (e j)] in
/-- The Choi entry of an actual input-output summand uses exactly one coefficient coordinate. -/
theorem choi_component_coordinate (U : BlockAlg d →ₗ[ℂ] BlockAlg e)
    (i : I) (j : J) (a c : d i) (b k : e j) :
    choi (component U i j) (a,b) (c,k) =
      blockCoordinates U (⟨j, b,k⟩ : BlockEntry e) (⟨i,a,c⟩ : BlockEntry d) := by
  rw [blockCoordinates, LinearEquiv.trans_apply, LinearMap.toMatrix'_apply,
    LinearEquiv.arrowCongr_apply, blockEntries_unit]
  rfl

theorem blockCoordinates_id :
    blockCoordinates (LinearMap.id : BlockAlg d →ₗ[ℂ] BlockAlg d) = 1 := by
  rw [blockCoordinates, LinearEquiv.trans_apply]
  have eq : LinearEquiv.arrowCongr (blockEntries d) (blockEntries d) LinearMap.id =
      LinearMap.id := by ext; simp
  rw [eq, LinearMap.toMatrix'_id]

theorem blockCoordinates_comp (U : BlockAlg e →ₗ[ℂ] BlockAlg f) (V : BlockAlg d →ₗ[ℂ] BlockAlg e) :
    blockCoordinates (U.comp V) = blockCoordinates U * blockCoordinates V := by
  simp only [blockCoordinates, LinearEquiv.trans_apply]
  rw [LinearEquiv.arrowCongr_comp _ (blockEntries e), LinearMap.toMatrix'_comp]

theorem blockCoordinates_convolution
    (U : ℕ → (BlockAlg e →ₗ[ℂ] BlockAlg f)) (V : ℕ → (BlockAlg d →ₗ[ℂ] BlockAlg e)) (k : ℕ) :
    blockCoordinates (convolution LinearMap.comp U V k) =
      convolution (· * ·) (blockCoordinates ∘ U) (blockCoordinates ∘ V) k := by
  simp only [convolution, map_sum, blockCoordinates_comp, Function.comp_apply]

/-- The unnormalized total trace on a single coordinate unit. -/
def traceCoordinate (a : BlockEntry d) : ℂ := if a.2.1 = a.2.2 then 1 else 0

theorem totalTrace_unit (i : I) (a b : d i) :
    totalTrace (Pi.single i (Matrix.single a b (1 : ℂ))) =
      traceCoordinate (⟨i,a,b⟩ : BlockEntry d) := by
  rw [totalTrace_single]
  by_cases h : a = b <;> simp [traceCoordinate, h]

omit [DecidableEq I] in
theorem totalTrace_coordinates (X : BlockAlg d) :
    totalTrace X = ∑ a : BlockEntry d, traceCoordinate a * blockEntries d X a := by
  rw [totalTrace_apply, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, X i j j) = ∑ a, ∑ b, (if a = b then 1 else 0) * X i a b
  simp

omit [DecidableEq J] in
theorem trace_map_iff_coordinates (U : BlockAlg d →ₗ[ℂ] BlockAlg e) (scale : ℂ) :
    (∀ X, totalTrace (U X) = scale * totalTrace X) ↔
      ∀ a : BlockEntry d, (∑ b : BlockEntry e, traceCoordinate b * blockCoordinates U b a) =
        scale * traceCoordinate a := by
  let T : BlockAlg d →ₗ[ℂ] ℂ := (totalTrace (d := e)).comp U
  let H : BlockAlg d →ₗ[ℂ] ℂ := scale • totalTrace (d := d)
  have hc (a : BlockEntry d) :
      blockEntries e (U ((blockEntries d).symm (Pi.single a 1))) =
        (blockCoordinates U).col a := by
    ext b
    simp [blockCoordinates, LinearEquiv.arrowCongr_apply, LinearMap.toMatrix'_apply]
  have hd (a : BlockEntry d) :
      T ((blockEntries d).symm (Pi.single a 1)) =
        ∑ b : BlockEntry e, traceCoordinate b * blockCoordinates U b a := by
    change totalTrace (U ((blockEntries d).symm (Pi.single a 1))) = _
    rw [totalTrace_coordinates]
    simp [hc]
  have hh (a : BlockEntry d) :
      H ((blockEntries d).symm (Pi.single a 1)) = scale * traceCoordinate a := by
    obtain ⟨i,u,v⟩ := a
    change scale * totalTrace ((blockEntries d).symm (Pi.single _ 1)) = _
    rw [blockEntries_unit, totalTrace_unit]
  constructor
  · intro h a
    exact (hd a).symm.trans ((h _).trans (hh a))
  · intro h X
    have he : T.comp (blockEntries d).symm.toLinearMap =
        H.comp (blockEntries d).symm.toLinearMap := by
      apply (Pi.basisFun ℂ (BlockEntry d)).ext
      intro a
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] using
        (hd a).trans ((h a).trans (hh a).symm)
    exact congrArg (fun l : (BlockEntry d → ℂ) →ₗ[ℂ] ℂ => l (blockEntries d X)) he

end AdiabaticPositivity
