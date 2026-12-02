import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Finite-set positivity of real chronological kernels. -/

open ContinuousLinearMap

namespace EvolutionDilation.ChronologicalKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The quadratic form `∑_{i,j ∈ S} ⟨G(i,j) u_j, v_i⟩` of a kernel on finitely many times. -/
def kernelForm (G : ℝ → ℝ → E →L[ℝ] E) (S : Finset ℝ) (u v : ℝ → E) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, inner ℝ (G i j (u j)) (v i)

omit [CompleteSpace E] in
theorem kernelForm_add_left (G : ℝ → ℝ → E →L[ℝ] E) (S : Finset ℝ) (u u' v : ℝ → E) :
    kernelForm G S (u + u') v = kernelForm G S u v + kernelForm G S u' v := by
  simp only [kernelForm, Pi.add_apply, map_add, inner_add_left, Finset.sum_add_distrib]

omit [CompleteSpace E] in
theorem kernelForm_add_right (G : ℝ → ℝ → E →L[ℝ] E) (S : Finset ℝ) (u v v' : ℝ → E) :
    kernelForm G S u (v + v') = kernelForm G S u v + kernelForm G S u v' := by
  simp only [kernelForm, Pi.add_apply, inner_add_right, Finset.sum_add_distrib]

omit [CompleteSpace E] in
theorem kernelForm_single_left (G : ℝ → ℝ → E →L[ℝ] E) {S : Finset ℝ} {m : ℝ} (hm : m ∈ S)
    (z : E) (v : ℝ → E) :
    kernelForm G S (Pi.single m z) v = ∑ i ∈ S, inner ℝ (G i m z) (v i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single m (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero,
    inner_zero_left]) (fun h => absurd hm h), Pi.single_eq_same]

omit [CompleteSpace E] in
theorem kernelForm_single_right (G : ℝ → ℝ → E →L[ℝ] E) {S : Finset ℝ} {m : ℝ} (hm : m ∈ S)
    (u : ℝ → E) (z : E) :
    kernelForm G S u (Pi.single m z) = ∑ j ∈ S, inner ℝ (G m j (u j)) z := by
  rw [kernelForm, Finset.sum_eq_single m (fun i _ hi => Finset.sum_eq_zero fun j _ => by
    rw [Pi.single_eq_of_ne hi, inner_zero_right]) (fun h => absurd hm h)]
  simp only [Pi.single_eq_same]

/-- A normalized Hermitian chronological kernel with contractive transitions has a
nonnegative quadratic form on finite sets. -/
theorem kernelForm_nonneg (G : ℝ → ℝ → E →L[ℝ] E) (I : Set ℝ) (hdiag : ∀ t ∈ I, G t t = 1)
    (hherm : ∀ t ∈ I, ∀ s ∈ I, star (G t s) = G s t)
    (hfac : ∀ r ∈ I, ∀ s ∈ I, ∀ t ∈ I, r ≤ s → s ≤ t → G t r = G t s * G s r)
    (hcontr : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∀ w, ‖star (G t s) w‖ ≤ ‖w‖)
    (S : Finset ℝ) (hS : ↑S ⊆ I) (w : ℝ → E) : 0 ≤ kernelForm G S w w := by
  induction S using Finset.induction_on_max generalizing w with
  | empty => simp [kernelForm]
  | insert a S hlt ih =>
    have haI : a ∈ I := hS (Finset.mem_insert_self a S)
    have hSI : ↑S ⊆ I := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    -- swap symmetry `⟨G(i,a) w_a, w_i⟩ = ⟨G(a,i) w_i, w_a⟩`
    have hswap : ∀ i ∈ I, ∀ j ∈ I, ∀ x y : E, inner ℝ (G i j x) y = inner ℝ (G j i y) x := by
      intro i hi j hj x y
      rw [← hherm j hj i hi, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    have hins : kernelForm G (insert a S) w w = kernelForm G S w w +
        2 * ∑ j ∈ S, inner ℝ (G a j (w j)) (w a) + ‖w a‖ ^ 2 := by
      simp only [kernelForm, Finset.sum_insert haS]
      rw [hdiag a haI, one_apply_eq_self, real_inner_self_eq_norm_sq]
      have hcross : ∑ i ∈ S, inner ℝ (G i a (w a)) (w i) =
          ∑ j ∈ S, inner ℝ (G a j (w j)) (w a) :=
        Finset.sum_congr rfl fun i hi => hswap i (hSI hi) a haI _ _
      rw [Finset.sum_add_distrib, hcross]
      ring
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [hins]
      simp only [kernelForm, Finset.sum_empty, mul_zero, add_zero, zero_add]
      positivity
    set m := S.max' hne
    have hmS : m ∈ S := S.max'_mem hne
    have hmI : m ∈ I := hSI hmS
    have hma : m ≤ a := (hlt m hmS).le
    set z := star (G a m) (w a)
    have hX : ∑ j ∈ S, inner ℝ (G a j (w j)) (w a) = ∑ j ∈ S, inner ℝ (G m j (w j)) z := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hfac j (hSI hj) m hmI a haI (S.le_max' j hj) hma]
      change inner ℝ (G a m (G m j (w j))) (w a) = inner ℝ (G m j (w j)) (star (G a m) (w a))
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hIH := ih hSI (w + Pi.single m z)
    rw [kernelForm_add_left, kernelForm_add_right, kernelForm_add_right,
      kernelForm_single_left G hmS, kernelForm_single_left G hmS,
      kernelForm_single_right G hmS] at hIH
    have hse : ∑ i ∈ S, inner ℝ (G i m z) (w i) = ∑ j ∈ S, inner ℝ (G m j (w j)) z :=
      Finset.sum_congr rfl fun i hi => hswap i (hSI hi) m hmI _ _
    have hzz : ∑ i ∈ S, inner ℝ (G i m z) ((Pi.single m z : ℝ → E) i) = ‖z‖ ^ 2 := by
      rw [Finset.sum_eq_single m (fun i _ hi => by rw [Pi.single_eq_of_ne hi, inner_zero_right])
        (fun h => absurd hmS h), Pi.single_eq_same, hdiag m hmI, one_apply_eq_self,
        real_inner_self_eq_norm_sq]
    rw [hse, hzz] at hIH
    have hc := hcontr m hmI a haI hma (w a)
    have hc2 : ‖z‖ ^ 2 ≤ ‖w a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    rw [hins, hX]
    linarith

end EvolutionDilation.ChronologicalKernel
