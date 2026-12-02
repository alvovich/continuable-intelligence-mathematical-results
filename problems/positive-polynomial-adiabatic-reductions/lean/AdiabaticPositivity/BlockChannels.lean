import AdiabaticPositivity.ChoiCriterion

/-! # Actual channel tests on finite direct sums of matrix algebras -/

namespace AdiabaticPositivity

open Matrix
open scoped MatrixOrder ComplexOrder

/-- Finite direct sums are represented as dependent products of matrix algebras. -/
abbrev BlockAlg {I : Type*} (d : I → Type*) := (i : I) → Matrix (d i) (d i) ℂ

variable {I J : Type*} {d : I → Type*} {e : J → Type*}
variable [Fintype I] [DecidableEq I]

/-- Input summand inclusion followed by the map and output projection. -/
def component (U : BlockAlg d →ₗ[ℂ] BlockAlg e) (i : I) (j : J) :
    Matrix (d i) (d i) ℂ →ₗ[ℂ] Matrix (e j) (e j) ℂ :=
  (LinearMap.proj j).comp (U.comp (LinearMap.single ℂ _ i))

/-- Apply the actual linear map entrywise to an ancillary matrix of block algebra elements. -/
def blockAmplify {k : Type*} (U : BlockAlg d →ₗ[ℂ] BlockAlg e)
    (X : (i : I) → Matrix (k × d i) (k × d i) ℂ) (j : J) :
    Matrix (k × e j) (k × e j) ℂ :=
  Matrix.of fun a b => U (fun i => Matrix.of fun p q => X i (a.1,p) (b.1,q)) j a.2 b.2

/-- Complete positivity in concrete direct-sum coordinates, at every ancilla size. -/
def BlockCP (U : BlockAlg d →ₗ[ℂ] BlockAlg e) : Prop :=
  ∀ (s : ℕ) (X : (i : I) → Matrix (Fin s × d i) (Fin s × d i) ℂ),
    (∀ i, (X i).PosSemidef) → ∀ j, (blockAmplify U X j).PosSemidef

omit [Fintype I] in
@[simp]
theorem component_apply (U : BlockAlg d →ₗ[ℂ] BlockAlg e) (i : I) (j : J)
    (X : Matrix (d i) (d i) ℂ) : component U i j X = U (Pi.single i X) j := rfl

omit [Fintype I] in
theorem blockAmplify_single {k : Type*} (U : BlockAlg d →ₗ[ℂ] BlockAlg e) (i : I) (j : J)
    (X : Matrix (k × d i) (k × d i) ℂ) :
    blockAmplify U (Pi.single i X) j = amplify (component U i j) X := by
  ext ⟨a,r⟩ ⟨b,s⟩
  let Y : (l : I) → Matrix (k × d l) (k × d l) ℂ := Pi.single i X
  have he : (fun l : I => Matrix.of fun u v => Y l (a,u) (b,v)) =
      Pi.single i (Matrix.of fun p q => X (a,p) (b,q)) := by
    funext l
    by_cases hil : l = i
    · subst l
      simp [Y]
    · rw [show Y l = 0 by simp [Y, Pi.single_eq_of_ne hil], Pi.single_eq_of_ne hil]
      rfl
  change U (fun l => Matrix.of fun p q => Y l (a,p) (b,q)) j r s =
    U (Pi.single i (Matrix.of fun p q => X (a,p) (b,q))) j r s
  rw [he]

omit [Fintype I] in
theorem BlockCP.component {U : BlockAlg d →ₗ[ℂ] BlockAlg e} (hU : BlockCP U) (i : I) (j : J) :
    MatrixCP (AdiabaticPositivity.component U i j) := by
  intro a X hX
  let Y : (l : I) → Matrix (Fin a × d l) (Fin a × d l) ℂ := Pi.single i X
  have hsingle : ∀ l, (Y l).PosSemidef := by
    intro l
    by_cases hil : l = i
    · subst l
      simpa [Y] using hX
    · rw [show Y l = 0 by simp [Y, Pi.single_eq_of_ne hil]]
      exact Matrix.PosSemidef.zero
  rw [← blockAmplify_single]
  exact hU _ _ hsingle j

theorem blockAmplify_eq_sum {k : Type*} (U : BlockAlg d →ₗ[ℂ] BlockAlg e)
    (X : (i : I) → Matrix (k × d i) (k × d i) ℂ) (j : J) :
    blockAmplify U X j = ∑ i, amplify (component U i j) (X i) := by
  ext ⟨a,r⟩ ⟨b,s⟩
  let Y : BlockAlg d := fun i => Matrix.of fun p q => X i (a,p) (b,q)
  change U Y j r s = (∑ i, amplify (component U i j) (X i)) (a,r) (b,s)
  simp only [Matrix.sum_apply, amplify_apply, component_apply]
  conv_lhs => rw [← Finset.univ_sum_single Y]
  simp only [map_sum, Finset.sum_apply, Matrix.sum_apply, Y]

omit [Fintype I] in
theorem blockCP_iff_components [Finite I] (U : BlockAlg d →ₗ[ℂ] BlockAlg e) :
    BlockCP U ↔ ∀ i j, MatrixCP (component U i j) := by
  constructor
  · exact BlockCP.component
  · intro h a X hX j
    let := Fintype.ofFinite I
    rw [blockAmplify_eq_sum]
    exact Matrix.posSemidef_sum _ fun i _ => h i j a (X i) (hX i)

omit [Fintype I] in
theorem blockCP_iff_choi [Finite I] [∀ i, Finite (d i)] [∀ j, Finite (e j)]
    [∀ i, DecidableEq (d i)] (U : BlockAlg d →ₗ[ℂ] BlockAlg e) :
    BlockCP U ↔ ∀ i j, (choi (component U i j)).PosSemidef := by
  rw [blockCP_iff_components]
  simp only [matrixCP_iff_choi]

/-- Unnormalized sum of block traces. -/
def totalTrace [∀ i, Fintype (d i)] : BlockAlg d →ₗ[ℂ] ℂ :=
  ∑ i, (Matrix.traceLinearMap (d i) ℂ ℂ).comp (LinearMap.proj i)

/-- Reset to a block state with input weight given by the total trace. -/
def blockReset [∀ i, Fintype (d i)] (σ : BlockAlg e) : BlockAlg d →ₗ[ℂ] BlockAlg e :=
  totalTrace.smulRight σ

omit [DecidableEq I] in
@[simp]
theorem totalTrace_apply [∀ i, Fintype (d i)] (X : BlockAlg d) :
    totalTrace X = ∑ i, (X i).trace := by
  simp [totalTrace]

omit [DecidableEq I] in
@[simp]
theorem blockReset_apply [∀ i, Fintype (d i)] (σ : BlockAlg e) (X : BlockAlg d) :
    blockReset σ X = totalTrace X • σ := rfl

@[simp]
theorem totalTrace_single [∀ i, Fintype (d i)] (i : I) (X : Matrix (d i) (d i) ℂ) :
    totalTrace (Pi.single i X) = X.trace := by
  rw [totalTrace_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem reset_component [∀ i, Fintype (d i)]
    (σ : BlockAlg e) (i : I) (j : J) :
    component (blockReset (d := d) σ) i j = resetMap (σ j) := by
  ext X u v
  rw [component_apply, blockReset_apply, totalTrace_single]
  rfl

omit [DecidableEq I] in
theorem blockReset_preserves_trace [Fintype J]
    [∀ i, Fintype (d i)] [∀ j, Fintype (e j)]
    (σ : BlockAlg e) (hσ : totalTrace σ = 1) (X : BlockAlg d) :
    totalTrace (blockReset σ X) = totalTrace X := by simp [hσ]

end AdiabaticPositivity
