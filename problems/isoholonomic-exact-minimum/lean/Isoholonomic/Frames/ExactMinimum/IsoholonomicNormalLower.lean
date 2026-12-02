import Isoholonomic.Frames.ExactMinimum.IsoholonomicEndpointCoordinates
import Isoholonomic.Frames.ExactMinimum.SectorLowerBound
import Isoholonomic.Frames.ExactMinimum.ColoredPhaseLower
import Isoholonomic.Frames.IsoholonomicArguments

/-! # Finite lower bound for normal isoholonomic generators -/

noncomputable section

namespace Isoholonomic.NormalLower

open Matrix NormedSpace
open Isoholonomic.EndpointCoordinates Isoholonomic.SectorBlocks Isoholonomic.SectorLowerBound
open Isoholonomic.SpectralPhaseGrouping Isoholonomic.SpectralChain Isoholonomic.ResidueChains
open Isoholonomic.BlockEnergy Isoholonomic.ColoredPhaseLower
open Isoholonomic.Frames.IsoholonomicArguments
open scoped BigOperators Matrix Matrix.Norms.L2Operator

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

omit [DecidableEq n] [DecidableEq d] in
private theorem hs_submatrix_equiv {n' d' : Type*} [Fintype n'] [Fintype d']
    (B : Matrix n d ℂ) (e : n' ≃ n) (f : d' ≃ d) :
    hilbertSchmidtSq (B.submatrix e f) = hilbertSchmidtSq B := by
  unfold hilbertSchmidtSq
  apply Fintype.sum_equiv f
  intro j
  apply Fintype.sum_equiv e
  intro i
  rfl

omit [DecidableEq n] [DecidableEq d] in
private theorem hs_unitary_conjugate (B : Matrix n d ℂ) (U : Matrix n n ℂ) (V : Matrix d d ℂ)
    [DecidableEq n] [DecidableEq d]
    (hU : U ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix d d ℂ)) :
    hilbertSchmidtSq (Uᴴ * B * V) = hilbertSchmidtSq B := by
  have hU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hV' : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  rw [← trace_gram_re, ← trace_gram_re]
  congr 1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc Vᴴ,
    Matrix.trace_mul_comm Vᴴ]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul, hV', Matrix.mul_one]

private def activeSingleton (x : ℝ) : Multiset ℝ :=
  if x = 0 then 0 else {x}

private theorem sum_active_multiset (s : Multiset ℝ) :
    (s.map activeSingleton).sum = s.filter (· ≠ 0) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons x s ih =>
    by_cases hx : x = 0 <;> simp [activeSingleton, hx, ih]

private theorem sum_active {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    (∑ i, activeSingleton (q i)) = (Finset.univ.val.map q).filter (· ≠ 0) := by
  rw [Finset.sum_eq_multiset_sum]
  change (Finset.univ.val.map (activeSingleton ∘ q)).sum = _
  rw [← Multiset.map_map]
  exact sum_active_multiset _

private theorem active_multiset_chain {m s : ℕ} (hs : 0 < s) (p : Fin m → ℝ) :
    (∑ r : Fin s, ((chainPhases p r).filter fun x => x ≠ 0 : Multiset ℝ)) =
      (Finset.univ.val.map p).filter (· ≠ 0) := by
  classical
  have hf (l : List ℝ) : (l.map activeSingleton).sum = (l.filter fun x => x ≠ 0 : Multiset ℝ) :=
    sum_active_multiset (l : Multiset ℝ)
  have hsum := sum_chainPhases hs p activeSingleton
  simp_rw [hf] at hsum
  exact hsum.trans (sum_active p)

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private def fiberFinEquiv {ι : Type*} [Fintype ι] (f : ι → σ) (c : σ) :
    Fin (Fintype.card {i // f i = c}) ≃ {i // f i = c} :=
  (Fintype.equivFin _).symm

omit [Fintype n] [Fintype d] [DecidableEq d] [Fintype σ] [DecidableEq σ] in
private theorem normalSector_reindex (a : n → σ) (b : d → σ) (x : n → ℝ)
    (B : Matrix n d ℂ) (c : σ) {k l : ℕ}
    (e : Fin k ≃ {i // a i = c}) (f : Fin l ≃ {j // b j = c}) :
    let E := e.sumCongr f
    (normalSector a b x B c).submatrix E E =
      normalMatrix (fun i => x (e i).val) (B.submatrix (Subtype.val ∘ e) (Subtype.val ∘ f)) := by
  intro E
  ext (i | i) (j | j) <;>
    simp [E, normalSector, normalMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply]

omit [DecidableEq n] [DecidableEq d] in
private theorem hs_sum_fibers (a : n → σ) (b : d → σ) (B : Matrix n d ℂ)
    (hB : ∀ i j, a i ≠ b j → B i j = 0) :
    hilbertSchmidtSq B =
      ∑ c, hilbertSchmidtSq (B.submatrix
        (Subtype.val : {i // a i = c} → n) (Subtype.val : {j // b j = c} → d)) := by
  classical
  unfold hilbertSchmidtSq
  rw [← (Equiv.sigmaFiberEquiv b).sum_comp (fun j => ∑ i, ‖B i j‖ ^ 2)]
  change (∑ p : Σ c, {j // b j = c}, ∑ i, ‖B i p.2.val‖ ^ 2) = _
  rw [Fintype.sum_sigma' (fun c (j : {j // b j = c}) => ∑ i, ‖B i j.val‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro j _
  rw [← (Equiv.sigmaFiberEquiv a).sum_comp (fun i => ‖B i j.val‖ ^ 2)]
  change (∑ p : Σ c, {i // a i = c}, ‖B p.2.val j.val‖ ^ 2) = _
  rw [Fintype.sum_sigma' (fun c (i : {i // a i = c}) => ‖B i.val j.val‖ ^ 2)]
  rw [Finset.sum_eq_single c]
  · rfl
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro i _
    have hz := hB i.val j.val (by simpa only [i.property, j.property] using hl)
    simp [hz]
  · simp

omit [DecidableEq n] [DecidableEq d] in
private theorem active_multiset_sum_fibers (a : n → σ) (q : n → ℝ) :
    (∑ c, ((Finset.univ : Finset {i // a i = c}).val.map (q ∘ Subtype.val)).filter (· ≠ 0)) =
      (Finset.univ.val.map q).filter (· ≠ 0) := by
  classical
  simp_rw [← sum_active]
  rw [← (Equiv.sigmaFiberEquiv a).sum_comp (fun i => activeSingleton (q i))]
  exact (Fintype.sum_sigma' (fun c (i : {i // a i = c}) => activeSingleton (q i.val))).symm


omit [Fintype σ] in
private theorem sector_chain_data [Finite σ] (a : n → σ) (b : d → σ) (x q : n → ℝ)
    (B : Matrix n d ℂ) (g : σ → ℂ)
    (hq : ∀ i, 0 ≤ q i ∧ q i < 1)
    (hphase : ∀ i, phase (-q i) * phase (x i) = g (a i))
    (hB : ∀ i j, a i ≠ b j → B i j = 0)
    (he : exp ((2 * Real.pi * Complex.I : ℂ) •
      fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0) = diagonal (g ∘ Sum.elim a b))
    (c : σ) (β : ℝ) (hβ : g c = phase β) :
    let m := Fintype.card {i // a i = c}
    let s := Fintype.card {j // b j = c}
    ∃ p : Fin m → ℝ,
      (∑ r : Fin s, ((chainPhases p r).filter fun v => v ≠ 0 : Multiset ℝ)) =
        ((Finset.univ : Finset {i // a i = c}).val.map (q ∘ Subtype.val)).filter (· ≠ 0) ∧
      (∑ r : Fin s, symmetricPhaseCost (chainPhases p r)) ≤
        hilbertSchmidtSq (B.submatrix
          (Subtype.val : {i // a i = c} → n) (Subtype.val : {j // b j = c} → d)) := by
  classical
  let := Fintype.ofFinite σ
  intro m s
  let e := fiberFinEquiv a c
  let f := fiberFinEquiv b c
  let x' : Fin m → ℝ := fun i => x (e i).val
  let q' : Fin m → ℝ := fun i => q (e i).val
  let Bc := B.submatrix (Subtype.val : {i // a i = c} → n) (Subtype.val : {j // b j = c} → d)
  have hq' (i : Fin m) : 0 ≤ q' i ∧ q' i < 1 := hq (e i).val
  have hp' (i : Fin m) : phase (-q' i) * phase (x' i) = phase β := by
    change phase (-q (e i).val) * phase (x (e i).val) = _
    rw [hphase, (e i).property, hβ]
  have hExp := normalSector_exp_eq_scalar a b x B hB _ g he c
  rw [hβ] at hExp
  have hFinExp {l : ℕ} (f' : Fin l ≃ {j // b j = c}) :
      exp ((2 * Real.pi * Complex.I : ℂ) • normalMatrix x' (Bc.submatrix e f')) =
        phase β • 1 := by
    let E := e.sumCongr f'
    have hExp' := congrArg (fun M => M.submatrix E E) hExp
    rw [exp_submatrix_equiv] at hExp'
    change exp ((2 * Real.pi * Complex.I : ℂ) •
      (normalSector a b x B c).submatrix E E) =
      phase β • ((1 : Matrix _ _ ℂ).submatrix E E) at hExp'
    rw [Matrix.submatrix_one_equiv, normalSector_reindex a b x B c e f'] at hExp'
    exact hExp'
  have hq_reindex :
      (Finset.univ.val.map q').filter (· ≠ 0) =
        ((Finset.univ : Finset {i // a i = c}).val.map (q ∘ Subtype.val)).filter (· ≠ 0) := by
    rw [← sum_active, ← sum_active]
    exact e.sum_comp (fun i => activeSingleton (q i.val))
  by_cases hs : 0 < s
  · obtain ⟨p, hperm, _, hcost⟩ :=
      scalar_sector_lower_bound hs x' q' (Bc.submatrix e f) β hq' hp' (hFinExp f)
    rw [hs_submatrix_equiv] at hcost
    refine ⟨p, ?_, hcost⟩
    rw [active_multiset_chain hs p, hperm]
    exact hq_reindex
  · have hz : s = 0 := Nat.eq_zero_of_not_pos hs
    let f₀ := (finCongr hz.symm).trans f
    have hzero (i : Fin m) : q' i = 0 :=
      scalar_sector_zero_complement x' q' (Bc.submatrix e f₀) β hq' hp' (hFinExp f₀) i
    let : IsEmpty (Fin s) := ⟨fun r => by have hr := r.isLt; omega⟩
    refine ⟨q', ?_, ?_⟩
    · rw [← hq_reindex, ← sum_active]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, hzero, activeSingleton, if_pos,
        Finset.sum_const_zero]
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      unfold hilbertSchmidtSq
      positivity


omit [Fintype σ] [DecidableEq σ] in
/-- The normalized cyclic cost bounds the Hilbert–Schmidt energy of any normal generator
whose diagonal endpoint is split into scalar phase sectors. -/
theorem sector_hilbertSchmidt_lower_bound [Finite σ] (a : n → σ) (b : d → σ) (x q : n → ℝ)
    (B : Matrix n d ℂ) (g : σ → ℂ)
    (hd : 0 < Fintype.card d)
    (hq : ∀ i, 0 ≤ q i ∧ q i < 1)
    (hphase : ∀ i, phase (-q i) * phase (x i) = g (a i))
    (hB : ∀ i j, a i ≠ b j → B i j = 0)
    (he : exp ((2 * Real.pi * Complex.I : ℂ) •
      fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0) = diagonal (g ∘ Sum.elim a b))
    (hsector : ∀ c, ∃ β, g c = phase β)
    {m : ℕ} (Q : Fin m → ℝ) (hQ : Monotone Q) (hQmem : ∀ i, 0 ≤ Q i ∧ Q i ≤ 1)
    (hQactive : (List.ofFn Q : Multiset ℝ) = (Finset.univ.val.map q).filter (· ≠ 0)) :
    (∑ r : Fin (Fintype.card d), symmetricPhaseCost (chainPhases Q r)) ≤ hilbertSchmidtSq B := by
  classical
  let := Fintype.ofFinite σ
  choose β hβ using hsector
  choose p hp hcost using fun c => sector_chain_data a b x q B g hq hphase hB he c (β c) (hβ c)
  let G := Σ c : σ, Fin (Fintype.card {j // b j = c})
  let group (j : G) := chainPhases (p j.1) j.2
  have hcard : Fintype.card G = Fintype.card d := by
    dsimp only [G]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv b)
  have hgroup : (List.ofFn Q : Multiset ℝ) =
      ∑ j : G, ((group j).filter fun v => v ≠ 0 : Multiset ℝ) := by
    rw [Fintype.sum_sigma' (fun c r => ((chainPhases (p c) r).filter fun v => v ≠ 0 : Multiset ℝ))]
    simp_rw [hp]
    rw [active_multiset_sum_fibers a q, hQactive]
  refine (residue_cost_le_sum_group_cost_of_card hcard hd Q hQ hQmem group hgroup).trans ?_
  rw [Fintype.sum_sigma' (fun c r => symmetricPhaseCost (chainPhases (p c) r)),
    hs_sum_fibers a b B hB]
  exact Finset.sum_le_sum (fun c _ => hcost c)

/-- The finite-sector lower bound in the normal endpoint's joint diagonal coordinates. -/
theorem diagonal_endpoint_hilbertSchmidt_lower_bound (x q : n → ℝ) (r : d → ℝ)
    (B : Matrix n d ℂ) (hd : 0 < Fintype.card d) (hq : ∀ i, 0 ≤ q i ∧ q i < 1)
    (he : exp ((2 * Real.pi * Complex.I : ℂ) •
        fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0) =
      diagonal (Sum.elim (fun i => phase (x i - q i)) (fun j => phase (-r j))))
    (hB : ∀ i j, phase (x i - q i) ≠ phase (-r j) → B i j = 0)
    {m : ℕ} (Q : Fin m → ℝ) (hQ : Monotone Q) (hQmem : ∀ i, 0 ≤ Q i ∧ Q i ≤ 1)
    (hQactive : (List.ofFn Q : Multiset ℝ) = (Finset.univ.val.map q).filter (· ≠ 0)) :
    (∑ r : Fin (Fintype.card d), symmetricPhaseCost (chainPhases Q r)) ≤ hilbertSchmidtSq B := by
  classical
  let a := computationalPhase x q r
  let b := normalPhase x q r
  let g : PhaseIndex x q r → ℂ := Subtype.val
  have hphase (i : n) : phase (-q i) * phase (x i) = g (a i) := by
    rw [← phase_add]
    change phase (-q i + x i) = phase (x i - q i)
    congr 1
    ring
  have hB' (i : n) (j : d) (hne : a i ≠ b j) : B i j = 0 :=
    hB i j (fun hij => hne (Subtype.ext hij))
  have hsector (c : PhaseIndex x q r) : ∃ β, g c = phase β := by
    obtain ⟨i | j, hij⟩ := c.property
    · exact ⟨x i - q i, hij.symm⟩
    · exact ⟨-r j, hij.symm⟩
  have he' : exp ((2 * Real.pi * Complex.I : ℂ) •
      fromBlocks (diagonal fun i => (x i : ℂ)) B Bᴴ 0) = diagonal (g ∘ Sum.elim a b) := by
    convert he using 2
    funext i
    cases i <;> rfl
  exact sector_hilbertSchmidt_lower_bound a b x q B g hd hq hphase hB' he' hsector Q hQ hQmem
    hQactive


private theorem unit_phase_injective :
    Function.Injective (fun x : Set.Ico (0 : ℝ) 1 => phase (-x.val)) := by
  intro x y h
  obtain ⟨k, hk⟩ := (phase_eq_iff_exists_int _ _).mp h
  have hk' : x.val = ((-k : ℤ) : ℝ) + y.val := by
    push_cast
    linarith
  have hf := congrArg Int.fract hk'
  rw [Int.fract_intCast_add, Int.fract_eq_self.mpr x.property,
    Int.fract_eq_self.mpr y.property] at hf
  exact Subtype.ext hf

private theorem phase_neg_eq_exp (x : ℝ) :
    phase (-x) = Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ)) := by
  unfold phase
  congr 1
  push_cast
  ring

omit [Fintype d] [DecidableEq d] in
private theorem active_phases_of_roots (Γ : Matrix n n ℂ) (q : n → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i < 1)
    (hroots : Γ.charpoly.roots = Finset.univ.val.map (fun i => phase (-q i)))
    {m : ℕ} (Q : Fin m → ℝ) (hQmem : ∀ i, 0 < Q i ∧ Q i < 1)
    (hQroots : Γ.charpoly.roots = Multiset.replicate (Fintype.card n - m) (1 : ℂ) +
      Finset.univ.val.map (fun i => Complex.exp (-(2 * Real.pi * Complex.I) * (Q i : ℂ)))) :
    (List.ofFn Q : Multiset ℝ) = (Finset.univ.val.map q).filter (· ≠ 0) := by
  classical
  let : Nonempty (Set.Ico (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_lt_one⟩⟩
  let arg (z : ℂ) : ℝ := (Function.invFun (fun x : Set.Ico (0 : ℝ) 1 => phase (-x.val)) z).val
  have harg {x : ℝ} (hx : 0 ≤ x ∧ x < 1) : arg (phase (-x)) = x :=
    congrArg Subtype.val (Function.leftInverse_invFun unit_phase_injective ⟨x, hx⟩)
  have harg1 : arg 1 = 0 := by
    rw [← show phase (-(0 : ℝ)) = 1 from by simp [phase]]
    exact harg ⟨le_rfl, zero_lt_one⟩
  have hfull : Finset.univ.val.map q = Multiset.replicate (Fintype.card n - m) 0 +
      Finset.univ.val.map Q := by
    have h := congrArg (Multiset.map arg) (hroots.symm.trans hQroots)
    rw [Multiset.map_add, Multiset.map_replicate, harg1, Multiset.map_map, Multiset.map_map] at h
    have hleft : (Finset.univ : Finset n).val.map (arg ∘ fun i => phase (-q i)) =
        Finset.univ.val.map q :=
      Multiset.map_congr rfl (fun i _ => harg (hq i))
    have hright : (Finset.univ : Finset (Fin m)).val.map
        (arg ∘ fun i => Complex.exp (-(2 * Real.pi * Complex.I) * (Q i : ℂ))) =
        Finset.univ.val.map Q := by
      apply Multiset.map_congr rfl
      intro i _
      rw [Function.comp_apply, ← phase_neg_eq_exp]
      exact harg ⟨(hQmem i).1.le, (hQmem i).2⟩
    rw [hleft, hright] at h
    exact h
  rw [hfull, Multiset.filter_add]
  have hzero : (Multiset.replicate (Fintype.card n - m) (0 : ℝ)).filter (· ≠ 0) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    exact (Multiset.of_mem_filter ha) (Multiset.eq_of_mem_replicate (Multiset.mem_of_mem_filter ha))
  rw [hzero, zero_add, Multiset.filter_eq_self.mpr, Fin.univ_val_map]
  intro a ha
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
  exact (hQmem i).1.ne'

/-- The global lower bound for a finite normal generator, with its gate phases specified by
characteristic roots with multiplicity. Both sides have the physical factor `(2π)²`. -/
theorem normal_generator_lower_bound (A Γ : Matrix n n ℂ) (B : Matrix n d ℂ)
    (D : Matrix d d ℂ) (hA : A.IsHermitian) (hΓ : Γ ∈ unitary (Matrix n n ℂ))
    (hD : D ∈ unitary (Matrix d d ℂ)) (hd : 0 < Fintype.card d)
    (he : exp ((2 * Real.pi * Complex.I : ℂ) • fromBlocks A B Bᴴ 0) =
      fromBlocks (Γ * exp ((2 * Real.pi * Complex.I : ℂ) • A)) 0 0 D)
    {m : ℕ} (Q : Fin m → ℝ) (hQ : Monotone Q) (hQmem : ∀ i, 0 < Q i ∧ Q i < 1)
    (hQroots : Γ.charpoly.roots = Multiset.replicate (Fintype.card n - m) (1 : ℂ) +
      Finset.univ.val.map (fun i => Complex.exp (-(2 * Real.pi * Complex.I) * (Q i : ℂ)))) :
    (∑ r : Fin (Fintype.card d), (2 * Real.pi) ^ 2 * symmetricPhaseCost (chainPhases Q r)) ≤
      (2 * Real.pi) ^ 2 * hilbertSchmidtSq B := by
  obtain ⟨U, V, x, q, r, hU, hV, hq, _, _, hΓU, _, hExp, hB⟩ :=
    normal_endpoint_diagonal A Γ B D hA hΓ hD he
  let W : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, Unitary.mul_star_self_of_mem hU,
    Unitary.star_mul_self_of_mem hU⟩
  have hroots : Γ.charpoly.roots = Finset.univ.val.map (fun i => phase (-q i)) := by
    rw [hΓU]
    exact roots_conj_diagonal W _
  have hQactive := active_phases_of_roots Γ q hq hroots Q hQmem hQroots
  have hnorm := diagonal_endpoint_hilbertSchmidt_lower_bound x q r (Uᴴ * B * V) hd hq hExp hB Q hQ
    (fun i => ⟨(hQmem i).1.le, (hQmem i).2.le⟩) hQactive
  rw [hs_unitary_conjugate B U V hU hV] at hnorm
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)

#print axioms normal_generator_lower_bound
#print axioms sector_hilbertSchmidt_lower_bound
#print axioms diagonal_endpoint_hilbertSchmidt_lower_bound

end Isoholonomic.NormalLower
