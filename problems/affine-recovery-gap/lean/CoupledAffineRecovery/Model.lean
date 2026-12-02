import CoupledAffineRecovery.LowerBound
import CoupledAffineRecovery.Moments
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped BigOperators

namespace CoupledAffineRecovery

abbrev Component (n : ℕ) := Bool × Fin (n + 1)
abbrev Report (n : ℕ) := Sign (n + 1) → Component n → ℝ
abbrev Paired (n : ℕ) := Component n → ℝ

def first {n : ℕ} : Component n := (false, 0)

def second {n : ℕ} : Component n := (true, 0)

theorem second_ne_first (n : ℕ) : (second : Component n) ≠ first := by
  simp [first, second]

inductive Point (n : ℕ) where
  | target
  | sample (s : Sign (n + 1))
  | marker (j : {i : Component n // i ≠ first}) (s : Sign (n + 1))
  deriving Fintype

instance (n : ℕ) : TopologicalSpace (Point n) := ⊥
instance (n : ℕ) : DiscreteTopology (Point n) := ⟨rfl⟩
instance (n : ℕ) : CompactSpace (Point n) := Finite.compactSpace

abbrev Family (n : ℕ) := Component n → Point n → ℝ

noncomputable def pair (n : ℕ) : Target (n + 1) →ₗ[ℝ] Paired n :=
  LinearMap.pi fun c ↦ ((sign c.1 / 2) : ℝ) • LinearMap.proj c.2

noncomputable def diff (n : ℕ) : Paired n →ₗ[ℝ] Target (n + 1) :=
  LinearMap.pi fun i ↦
    (LinearMap.proj (false, i) : Paired n →ₗ[ℝ] ℝ) - LinearMap.proj (true, i)

theorem pair_apply {n : ℕ} (x : Target (n + 1)) (c : Component n) :
    pair n x c = (sign c.1 / 2) * x c.2 := rfl

theorem diff_apply {n : ℕ} (x : Paired n) (i : Fin (n + 1)) :
    diff n x i = x (false, i) - x (true, i) := rfl

theorem pair_l1 {n : ℕ} (x : Target (n + 1)) : l1 (pair n x) = l1 x := by
  unfold l1
  rw [Fintype.sum_prod_type]
  simp only [pair_apply, abs_mul, abs_div, abs_sign, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diff_l1 {n : ℕ} (x : Paired n) : l1 (diff n x) ≤ l1 x := by
  unfold l1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, diff_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sub_zero, zero_sub, abs_neg, add_comm] using
    abs_sub_le (x (false, i)) (0 : ℝ) (x (true, i))

@[simp] theorem diff_pair {n : ℕ} (x : Target (n + 1)) : diff n (pair n x) = x := by
  funext i
  rw [diff_apply, pair_apply, pair_apply]
  norm_num [sign]
  ring

theorem pair_sum {n : ℕ} (x : Target (n + 1)) : ∑ i, pair n x i = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pair_apply, sign, Bool.false_eq_true, if_false, if_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  ring

noncomputable def sampleMap (n : ℕ) : Cube (n + 1) →ₗ[ℝ] Report n :=
  LinearMap.pi fun s ↦ LinearMap.pi fun i ↦
    if i = first then LinearMap.proj s
    else if i = second then -LinearMap.proj s else 0

def sampleRead (n : ℕ) : Report n →ₗ[ℝ] Cube (n + 1) :=
  LinearMap.pi fun s ↦
    (LinearMap.proj (first : Component n) : Paired n →ₗ[ℝ] ℝ).comp (LinearMap.proj s)

theorem sampleMap_apply {n : ℕ} (z : Cube (n + 1)) (s : Sign (n + 1)) (i : Component n) :
    sampleMap n z s i = (if i = first then z s else if i = second then -z s else 0) := by
  classical
  simp only [sampleMap, LinearMap.pi_apply]
  split_ifs <;> rfl

@[simp] theorem sampleRead_sampleMap {n : ℕ} (z : Cube (n + 1)) :
    sampleRead n (sampleMap n z) = z := by
  funext s
  change sampleMap n z s first = z s
  simp [sampleMap_apply]

theorem sum_two {n : ℕ} {a b : Component n} (h : a ≠ b) (x : Component n → ℝ) :
    (∑ i, if i = a then x a else if i = b then -x b else 0) = x a - x b := by
  classical
  have he (i : Component n) :
      (if i = a then x a else if i = b then -x b else 0) =
        (if i = a then x a else 0) + (if i = b then -x b else 0) := by
    by_cases hia : i = a
    · subst i
      simp [h]
    · simp [hia]
  simp [he, Finset.sum_add_distrib, sub_eq_add_neg]

theorem sampleMap_sum {n : ℕ} (z : Cube (n + 1)) (s : Sign (n + 1)) :
    ∑ i, sampleMap n z s i = 0 := by
  simp only [sampleMap_apply]
  rw [sum_two (Ne.symm (second_ne_first n)) (fun _ ↦ z s), sub_self]

noncomputable def componentMap (n : ℕ) (i : Component n) : Cube (n + 1) →ₗ[ℝ] (Point n → ℝ) :=
  LinearMap.pi fun p ↦
    match p with
    | .target => (LinearMap.proj i).comp ((pair n).comp (walsh (n + 1)))
    | .sample s => (LinearMap.proj i).comp ((LinearMap.proj s).comp
        ((sampleMap n).comp (quotient (n + 1))))
    | .marker j s =>
      if i = j.val then LinearMap.proj s else if i = first then -LinearMap.proj s else 0

theorem componentMap_target {n : ℕ} (i : Component n) (z : Cube (n + 1)) :
    componentMap n i z .target = pair n (walsh (n + 1) z) i := rfl

theorem componentMap_sample {n : ℕ} (i : Component n) (z : Cube (n + 1)) (s : Sign (n + 1)) :
    componentMap n i z (.sample s) = sampleMap n (quotient (n + 1) z) s i := rfl

theorem componentMap_marker {n : ℕ} (i : Component n) (z : Cube (n + 1))
    (j : {i : Component n // i ≠ first}) (s : Sign (n + 1)) :
    componentMap n i z (.marker j s) =
      (if i = j.val then z s else if i = first then -z s else 0) := by
  classical
  simp only [componentMap, LinearMap.pi_apply]
  split_ifs <;> rfl

def Coupled {n : ℕ} (f : Family n) : Prop := ∀ p, ∑ i, f i p = 0

noncomputable def componentModel (n : ℕ) (i : Component n) : Set (Point n → ℝ) :=
  componentMap n i '' {z | B z}

def Model {n : ℕ} (f : Family n) : Prop :=
  (∀ i, f i ∈ componentModel n i) ∧ Coupled f

theorem convex_cube {ι : Type*} : Convex ℝ {z : ι → ℝ | B z} := by
  intro x hx y hy a b ha hb hab i
  change |a * x i + b * y i| ≤ 1
  calc
    _ ≤ |a * x i| + |b * y i| := abs_add_le ..
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add
      (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = 1 := by simpa only [mul_one] using hab

theorem convex_componentModel {n : ℕ} (i : Component n) : Convex ℝ (componentModel n i) :=
  convex_cube.linear_image (componentMap n i)

theorem compact_cube {ι : Type*} : IsCompact {z : ι → ℝ | B z} := by
  have he : {z : ι → ℝ | B z} = Set.univ.pi (fun _ ↦ Set.Icc (-1 : ℝ) 1) := by
    ext z
    simp [B, abs_le, Pi.le_def, forall_and]
  rw [he]
  exact isCompact_univ_pi (fun _ ↦ isCompact_Icc)

theorem compact_componentModel {n : ℕ} (i : Component n) : IsCompact (componentModel n i) :=
  compact_cube.image (componentMap n i).continuous_of_finiteDimensional

theorem continuous_components {n : ℕ} (f : Family n) (i : Component n) :
    Continuous (f i) := continuous_of_discreteTopology

theorem sample_card (n : ℕ) : Fintype.card (Sign (n + 1)) = 2 ^ (n + 1) := by
  classical
  rw [Fintype.card_fun]
  simp

noncomputable def lift {n : ℕ} (z : Cube (n + 1)) : Family n := fun i ↦ componentMap n i z

theorem lift_coupled {n : ℕ} (z : Cube (n + 1)) : Coupled (lift z) := by
  intro p
  cases p with
  | target =>
    simp only [lift, componentMap_target]
    exact pair_sum _
  | sample s =>
    simp only [lift, componentMap_sample]
    exact sampleMap_sum _ _
  | marker j s =>
    simp only [lift, componentMap_marker]
    rw [sum_two j.property (fun _ ↦ z s), sub_self]

theorem model_iff {n : ℕ} (f : Family n) :
    Model f ↔ ∃ z, B z ∧ f = lift z := by
  constructor
  · rintro ⟨hf, hc⟩
    have hh : ∀ i, ∃ z, B z ∧ componentMap n i z = f i := fun i ↦ hf i
    choose z hB hz using hh
    refine ⟨z first, hB first, ?_⟩
    funext i
    rw [← hz i]
    change componentMap n i (z i) = componentMap n i (z first)
    congr 1
    by_cases hi : i = first
    · rw [hi]
    · funext s
      have hm := hc (Point.marker ⟨i, hi⟩ s)
      simp only [← hz, componentMap_marker] at hm
      have he (c : Component n) :
          (if c = i then z c s else if c = first then -z c s else 0) =
            (if c = i then z i s else if c = first then -z first s else 0) := by
        split_ifs with h₁ h₂
        · rw [h₁]
        · rw [h₂]
        · rfl
      rw [show (∑ c, if c = i then z c s else if c = first then -z c s else 0) =
          ∑ c, if c = i then z i s else if c = first then -z first s else 0 from
            Finset.sum_congr rfl (fun c _ ↦ he c),
        sum_two hi (fun c ↦ z c s)] at hm
      exact sub_eq_zero.mp hm
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun _ ↦ ⟨z, hz, rfl⟩, lift_coupled z⟩

def observe {n : ℕ} (f : Family n) : Report n := fun s i ↦ f i (.sample s)

def predict {n : ℕ} (f : Family n) : Paired n := fun i ↦ f i .target

@[simp] theorem observe_lift {n : ℕ} (z : Cube (n + 1)) :
    observe (lift z) = sampleMap n (quotient (n + 1) z) := rfl

@[simp] theorem predict_lift {n : ℕ} (z : Cube (n + 1)) :
    predict (lift z) = pair n (walsh (n + 1) z) := rfl

end CoupledAffineRecovery
