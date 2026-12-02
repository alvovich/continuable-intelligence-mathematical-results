import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace AdiabaticPositivity

variable {A B C D : Type*}

/-- Equality of every coefficient through the specified degree. -/
def SameJet (p : ℕ) (x y : ℕ → A) : Prop := ∀ k ≤ p, x k = y k

/-- Replace the tail by a single coefficient one degree above the prescribed jet. -/
def complete [Zero A] (p : ℕ) (c : ℕ → A) (x : A) (k : ℕ) : A :=
  if k ≤ p then c k else if k = p + 1 then x else 0

theorem complete_sameJet [Zero A] (p : ℕ) (c : ℕ → A) (x : A) :
    SameJet p (complete p c x) c := by
  intro k hk
  simp [complete, hk]

theorem complete_zero [Zero A] (p : ℕ) (c : ℕ → A) (x : A) {k : ℕ} (hk : p + 1 < k) :
    complete p c x k = 0 := by
  simp [complete, show ¬ k ≤ p by omega, show k ≠ p + 1 by omega]

/-- The Taylor coefficient of a pointwise bilinear product, such as map composition. -/
def convolution [AddCommMonoid C] (mul : A → B → C) (x : ℕ → A) (y : ℕ → B)
    (k : ℕ) : C :=
  ∑ j ∈ Finset.range (k + 1), mul (x j) (y (k - j))

theorem SameJet.convolution [AddCommMonoid C] (mul : A → B → C)
    {p : ℕ} {x x' : ℕ → A} {y y' : ℕ → B} (hx : SameJet p x x') (hy : SameJet p y y') :
    SameJet p (convolution mul x y) (convolution mul x' y') := by
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hx j (hjk.trans hk), hy (k - j) ((Nat.sub_le k j).trans hk)]

/-- The three factorization identities used for finite-order adiabatic reduction. -/
def ReducesToOrder {K : Type*} [Semiring K]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    (p : ℕ) (L : ℕ → (B →ₗ[K] B)) (J : ℕ → (A →ₗ[K] B)) (G : ℕ → (A →ₗ[K] A))
    (R : ℕ → (B →ₗ[K] A)) (P : ℕ → (B →ₗ[K] B)) : Prop :=
  SameJet p (convolution LinearMap.comp L J) (convolution LinearMap.comp J G) ∧
    SameJet p (convolution LinearMap.comp R J) (fun k => if k = 0 then LinearMap.id else 0) ∧
    SameJet p (convolution LinearMap.comp J R) P

/-- Positive completions preserve all three reduction equations to the specified order. -/
theorem ReducesToOrder.congr {K : Type*} [Semiring K]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    {p : ℕ} {L : ℕ → (B →ₗ[K] B)} {J J' : ℕ → (A →ₗ[K] B)}
    {G G' : ℕ → (A →ₗ[K] A)} {R R' : ℕ → (B →ₗ[K] A)} {P : ℕ → (B →ₗ[K] B)}
    (h : ReducesToOrder p L J G R P) (hJ : SameJet p J' J) (hG : SameJet p G' G)
    (hR : SameJet p R' R) : ReducesToOrder p L J' G' R' P := by
  have hLJ := SameJet.convolution LinearMap.comp (fun _ _ => rfl : SameJet p L L) hJ
  have hJG := hJ.convolution LinearMap.comp hG
  have hRJ := hR.convolution LinearMap.comp hJ
  have hJR := hJ.convolution LinearMap.comp hR
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hLJ k hk, hJG k hk, h.1 k hk]
  · rw [hRJ k hk, h.2.1 k hk]
  · rw [hJR k hk, h.2.2 k hk]

end AdiabaticPositivity
