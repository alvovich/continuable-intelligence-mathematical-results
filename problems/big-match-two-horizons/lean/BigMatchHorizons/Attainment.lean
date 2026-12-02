import BigMatchHorizons.TwoHorizons
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Compact attainment of the two-horizon optimum and of the prefix limit

Section 3, first paragraph: the infimum `V_{n,m}` of `max {L_n(p), L_m(p)}` over one clock-only
policy feasible at `m` is attained, since the objective is continuous on the compact finite
simplex of stopping masses.

Proof of Theorem 2, first paragraph: the infimum over feasible prefixes of
`max {L_n(p), q}` equals `B_n = min_{0 ≤ q ≤ 1} max {F_n(q), q}`, where `F_n(q)` is the minimum of
`L_n` at stopping mass `q` (Theorem 1), and the minimum over `q` is attained.
-/

open scoped BigOperators
open Finset

namespace BigMatchHorizons

/-- Extension by zero of a finite vector of stopping masses. -/
def extendVec {N : ℕ} (v : Fin N → ℝ) (i : ℕ) : ℝ := if h : i < N then v ⟨i, h⟩ else 0

theorem continuous_extendVec_apply (N i : ℕ) :
    Continuous fun v : Fin N → ℝ => extendVec v i := by
  unfold extendVec
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem mass_congr {p p' : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, p i = p' i) :
    mass p n = mass p' n :=
  sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem loss_congr {p p' : ℕ → ℝ} {n N : ℕ} (hn : n ≤ N) (h : ∀ i < N, p i = p' i) :
    loss p n = loss p' n := by
  unfold loss coefficient survival
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [mass_congr fun j hj => h j (by omega), h i (by omega)]

theorem continuous_loss_extendVec (N n : ℕ) :
    Continuous fun v : Fin N → ℝ => loss (extendVec v) n := by
  unfold loss coefficient survival mass
  refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
  refine Continuous.abs (Continuous.sub ?_ ?_)
  · exact continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_extendVec_apply N j)
  · exact continuous_const.mul (continuous_extendVec_apply N i)

theorem continuous_mass_extendVec (N n : ℕ) :
    Continuous fun v : Fin N → ℝ => mass (extendVec v) n := by
  unfold mass
  exact continuous_finsetSum _ fun j _ => continuous_extendVec_apply N j

/-- The finite simplex of stopping masses through horizon `N`. -/
def massSimplex (N : ℕ) : Set (Fin N → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1}

theorem isCompact_massSimplex (N : ℕ) : IsCompact (massSimplex N) := by
  have hsub : massSimplex N ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
    intro v hv i _
    exact ⟨hv.1 i, (single_le_sum (fun j _ => hv.1 j) (mem_univ i)).trans hv.2⟩
  have hclosed : IsClosed (massSimplex N) := by
    change IsClosed ({v : Fin N → ℝ | ∀ i, 0 ≤ v i} ∩ {v | ∑ i, v i ≤ 1})
    refine IsClosed.inter ?_ ?_
    · have hset : {v : Fin N → ℝ | ∀ i, 0 ≤ v i} = ⋂ i, {v | 0 ≤ v i} := by
        ext v
        simp
      rw [hset]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

theorem mass_extendVec {N : ℕ} (v : Fin N → ℝ) : mass (extendVec v) N = ∑ i, v i := by
  unfold mass extendVec
  rw [← Fin.sum_univ_eq_sum_range]
  simp

theorem feasible_extendVec {N : ℕ} {v : Fin N → ℝ} (hv : v ∈ massSimplex N) :
    feasible (extendVec v) N := by
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [extendVec, dif_pos hi]
    exact hv.1 _
  · rw [mass_extendVec]
    exact hv.2

theorem restrict_mem_massSimplex {N : ℕ} {p : ℕ → ℝ} (hp : feasible p N) :
    (fun i : Fin N => p i) ∈ massSimplex N := by
  refine ⟨fun i => hp.1 i i.2, ?_⟩
  have h := hp.2
  unfold mass at h
  rwa [← Fin.sum_univ_eq_sum_range] at h

theorem extendVec_restrict {N : ℕ} (p : ℕ → ℝ) :
    ∀ i < N, extendVec (fun j : Fin N => p j) i = p i := by
  intro i hi
  simp [extendVec, hi]

/-- An objective that depends only on the first `N` stopping masses and is continuous in them
attains its minimum over the policies feasible at `N`. -/
theorem exists_feasible_minimizer (N : ℕ) (G : (ℕ → ℝ) → ℝ)
    (hG : ∀ p p' : ℕ → ℝ, (∀ i < N, p i = p' i) → G p = G p')
    (hc : Continuous fun v : Fin N → ℝ => G (extendVec v)) :
    ∃ p, feasible p N ∧ ∀ p', feasible p' N → G p ≤ G p' := by
  have hne : (massSimplex N).Nonempty := ⟨0, fun _ => le_rfl, by simp⟩
  obtain ⟨v, hv, hmin⟩ := (isCompact_massSimplex N).exists_isMinOn hne hc.continuousOn
  refine ⟨extendVec v, feasible_extendVec hv, fun p' hp' => ?_⟩
  have h : G (extendVec v) ≤ G (extendVec fun j : Fin N => p' j) :=
    hmin (restrict_mem_massSimplex hp')
  rw [hG _ p' (extendVec_restrict p')] at h
  exact h

/-- The infimum `V_{n,m}` of `max {L_n(p), L_m(p)}` over one clock-only policy feasible at `m`
is attained. -/
theorem sharedLoss_attained {n m : ℕ} (hnm : n ≤ m) :
    ∃ p, feasible p m ∧ max (loss p n) (loss p m) = sharedLoss n m := by
  obtain ⟨p, hp, hmin⟩ := exists_feasible_minimizer m
    (fun p => max (loss p n) (loss p m))
    (fun p p' h => by rw [loss_congr hnm h, loss_congr le_rfl h])
    ((continuous_loss_extendVec m n).max (continuous_loss_extendVec m m))
  refine ⟨p, hp, ?_⟩
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨p', hp', rfl⟩
  exact hmin p' hp'

/-- The minimum `F_n(q)` of `L_n` at stopping mass `q`. -/
noncomputable def profile (n : ℕ) (q : ℝ) : ℝ :=
  sInf {v | ∃ p : ℕ → ℝ, feasible p n ∧ mass p n = q ∧ v = loss p n}

/-- For `0 ≤ q ≤ 1` the minimum `F_n(q)` is attained (Theorem 1). -/
theorem profile_isLeast {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    IsLeast {v | ∃ p : ℕ → ℝ, feasible p n ∧ mass p n = q ∧ v = loss p n} (profile n q) := by
  have h : ∃ c, IsLeast {v | ∃ p : ℕ → ℝ, feasible p n ∧ mass p n = q ∧ v = loss p n} c := by
    by_cases hlow : q ≤ n * unitMass n
    · obtain ⟨k, r, hk, hr, hr', rfl⟩ := profile_cover hn hq hlow
      exact ⟨_, exact_profile_piece hk hr hr'⟩
    · exact ⟨_, exact_profile_above hn (le_of_not_ge hlow) hq'⟩
  obtain ⟨c, hc⟩ := h
  rw [profile, hc.csInf_eq]
  exact hc

/-- The infimum over feasible prefixes of `max {L_n(p), q}` is `B_n`, the minimum over
`0 ≤ q ≤ 1` of `max {F_n(q), q}`, and that minimum is attained. -/
theorem prefixLimit_isLeast {n : ℕ} (hn : 0 < n) :
    IsLeast {v | ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ v = max (profile n q) q} (prefixLimit n) := by
  obtain ⟨p, hp, hmin⟩ := exists_feasible_minimizer n
    (fun p => max (loss p n) (mass p n))
    (fun p p' h => by rw [loss_congr le_rfl h, mass_congr h])
    ((continuous_loss_extendVec n n).max (continuous_mass_extendVec n n))
  have hval : prefixLimit n = max (loss p n) (mass p n) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨p', hp', rfl⟩
    exact hmin p' hp'
  have hle (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) : prefixLimit n ≤ max (profile n q) q := by
    obtain ⟨⟨p', hp', hmass, hloss⟩, -⟩ := profile_isLeast hn hq hq'
    calc prefixLimit n ≤ max (loss p' n) (mass p' n) := prefixLimit_le hp'
      _ = max (profile n q) q := by rw [← hloss, hmass]
  set q := mass p n
  have hq : 0 ≤ q := mass_nonneg hp
  have hq' : q ≤ 1 := hp.2
  refine ⟨⟨q, hq, hq', le_antisymm (hle q hq hq') ?_⟩, ?_⟩
  · rw [hval]
    refine max_le_max ?_ le_rfl
    exact (profile_isLeast hn hq hq').2 ⟨p, hp, rfl, rfl⟩
  · rintro _ ⟨q', hq'0, hq'1, rfl⟩
    exact hle q' hq'0 hq'1

end BigMatchHorizons
