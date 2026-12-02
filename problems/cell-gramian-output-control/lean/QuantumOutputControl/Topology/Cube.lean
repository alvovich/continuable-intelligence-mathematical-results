import QuantumOutputControl.Topology.TuckerGraph
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Borsuk–Ulam theorem

Cube form: a map `g : [-1,1]^n → ℝ^n` (sup norm) continuous and odd on the boundary has a zero.
Proof from Tucker's lemma: label a grid point of mesh `1/m` by the signed coordinate of
`g` of largest modulus; a complementary edge of small mesh contradicts uniform continuity.
-/

noncomputable section
open Finset Metric

namespace QuantumOutputControl.Topology.BorsukUlam

variable {n : ℕ}

/-- A coordinate of maximal value. -/
def amax (hn : 0 < n) (a : Fin n → ℝ) : Fin n :=
  (univ.exists_max_image a ⟨⟨0, hn⟩, mem_univ _⟩).choose

theorem le_amax (hn : 0 < n) (a : Fin n → ℝ) (j : Fin n) : a j ≤ a (amax hn a) :=
  (univ.exists_max_image a ⟨⟨0, hn⟩, mem_univ _⟩).choose_spec.2 j (mem_univ j)

theorem norm_le_abs_amax (hn : 0 < n) (a : Fin n → ℝ) :
    ‖a‖ ≤ |a (amax hn fun i => |a i|)| :=
  (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]; exact le_amax hn (fun i => |a i|) j

/-- **Borsuk–Ulam, cube form.** -/
theorem cube_borsuk_ulam (g : (Fin n → ℝ) → (Fin n → ℝ)) (hg : ContinuousOn g (closedBall 0 1))
    (hodd : ∀ x ∈ sphere (0 : Fin n → ℝ) 1, g (-x) = -g x) : ∃ x ∈ closedBall 0 1, g x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, mem_closedBall_self zero_le_one, Subsingleton.elim _ _⟩
  by_contra hcon
  push Not at hcon
  set K := closedBall (0 : Fin n → ℝ) 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  have hKne : K.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hg)
  set ε := ‖g x0‖
  have hε : 0 < ε := norm_pos_iff.2 (hcon x0 hx0)
  have hεle : ∀ x ∈ K, ε ≤ ‖g x‖ := fun x hx => hmin hx
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg) ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  set M : ℤ := m + 1
  have hM : (0 : ℝ) < M := by simp only [M]; positivity
  set emb : Pt n → (Fin n → ℝ) := fun z i => (z i : ℝ) / M
  have hembK : ∀ z ∈ grid n M, emb z ∈ K := fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have := (mem_grid.1 hz) i
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hM, div_le_one hM]
    exact abs_le.2 ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hembS : ∀ z ∈ grid n M, OnB M z → emb z ∈ sphere 0 1 := fun z hz hb => by
    rw [mem_sphere, dist_zero_right]
    refine le_antisymm (by have := hembK z hz; rwa [mem_closedBall, dist_zero_right] at this) ?_
    obtain ⟨i, hi⟩ := hb
    refine le_trans ?_ (norm_le_pi_norm (emb z) i)
    rw [Real.norm_eq_abs]
    simp only [emb, abs_div, abs_of_pos hM]
    rcases hi with hi | hi <;> rw [hi]
    · rw [abs_of_pos hM, div_self hM.ne']
    · rw [Int.cast_neg, abs_neg, abs_of_pos hM, div_self hM.ne']
  have hembneg : ∀ z, emb (-z) = -emb z := fun z => by
    funext i; simp [emb, neg_div]
  set lab : Pt n → Lab n := fun z =>
    (amax hn fun i => |g (emb z) i|, decide (0 < g (emb z) (amax hn fun i => |g (emb z) i|)))
  -- the largest coordinate carries the norm
  have hbig : ∀ z ∈ grid n M, ε ≤ |g (emb z) (amax hn fun i => |g (emb z) i|)| := fun z hz =>
    (hεle _ (hembK z hz)).trans (norm_le_abs_amax hn _)
  have hanti : ∀ x ∈ grid n M, OnB M x → lab (-x) = compl (lab x) := fun z hz hb => by
    have hodd' := hodd _ (hembS z hz hb)
    have habs : (fun i => |g (emb (-z)) i|) = fun i => |g (emb z) i| := by
      funext i; rw [hembneg, hodd']; simp
    have hpos := hbig z hz
    simp only [lab, compl, habs, Prod.mk.injEq, true_and]
    rw [hembneg, hodd', Pi.neg_apply]
    set a := g (emb z) (amax hn fun i => |g (emb z) i|)
    have ha : a ≠ 0 := fun h => by rw [h, abs_zero] at hpos; linarith
    by_cases h : 0 < a
    · simp [h, le_of_lt h]
    · have : a < 0 := lt_of_le_of_ne (not_lt.1 h) ha
      simp [h, this]
  obtain ⟨z, hz, z', hz', hzz', hlab⟩ := tucker (by omega) hanti
  -- the two labels name the same coordinate with opposite signs
  simp only [lab, compl, Prod.mk.injEq] at hlab
  obtain ⟨hi, hs⟩ := hlab
  set i := amax hn fun i => |g (emb z) i|
  rw [hi] at hs
  have h1 := hbig z hz
  have h2 := hbig z' hz'
  rw [hi] at h2
  have hdiff : 2 * ε ≤ |g (emb z) i - g (emb z') i| := by
    by_cases hp : 0 < g (emb z) i
    · simp only [hp, decide_true, Bool.not_true, decide_eq_false_iff_not, not_lt] at hs
      rw [abs_of_pos hp] at h1
      rw [abs_of_nonpos hs] at h2
      rw [abs_of_pos (by linarith)]; linarith
    · simp only [hp, decide_false, Bool.not_false, decide_eq_true_eq] at hs
      rw [abs_of_nonpos (not_lt.1 hp)] at h1
      rw [abs_of_pos hs] at h2
      rw [abs_of_neg (by linarith)]; linarith
  have hclose : dist (emb z) (emb z') < δ := by
    refine lt_of_le_of_lt ?_ hm
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have hzj : |((z j : ℝ) - z' j)| ≤ 1 := by
      have := hzz' j
      rw [abs_le]
      rcases this with h | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> push_cast <;> constructor <;> linarith
    calc ‖(emb z - emb z') j‖ = |(z j : ℝ) - z' j| / M := by
          simp only [emb, Pi.sub_apply, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hM]
      _ ≤ 1 / M := div_le_div_of_nonneg_right hzj hM.le
      _ = 1 / ((m : ℝ) + 1) := by simp [M]
  have hfar := hunif _ (hembK z hz) _ (hembK z' hz') hclose
  rw [dist_eq_norm] at hfar
  have := norm_le_pi_norm (g (emb z) - g (emb z')) i
  rw [Pi.sub_apply, Real.norm_eq_abs] at this
  linarith

end QuantumOutputControl.Topology.BorsukUlam
