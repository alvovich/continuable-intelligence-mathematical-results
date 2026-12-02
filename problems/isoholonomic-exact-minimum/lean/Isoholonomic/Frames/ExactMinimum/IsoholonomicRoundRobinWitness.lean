import Isoholonomic.Frames.ExactMinimum.IsoholonomicBlockWitness
import Isoholonomic.Frames.ExactMinimum.IsoholonomicCoordinateTransport
import Isoholonomic.Frames.ExactMinimum.ResidueChains
import Mathlib.Data.Fin.Tuple.Sort

/-! # Upper isoholonomic witnesses in the prescribed ambient dimension -/

namespace Isoholonomic.Frames.IsoholonomicHomogeneous

open Matrix Set IsoholonomicBridge IsoholonomicWitness IsoholonomicInvariance
  Isoholonomic.SpectralChain Isoholonomic.ResidueChains
open scoped BigOperators Matrix

noncomputable section

variable {m d : ℕ}

/-- The exact cost realized by the one-normal blocks assigned by the residue of each phase index. -/
def residuePhaseCost (q : Fin m → ℝ) (d : ℕ) : ℝ :=
  ∑ r : Fin d, (2 * Real.pi) ^ 2 * symmetricPhaseCost (chainPhases q r)

/-- The residue allocation realizes its exact cost in (m+d) ambient dimensions. -/
theorem exists_residue_phase_loop (q : Fin m → ℝ) (hd : 0 < d)
    (hq : ∀ j, 0 < q j ∧ q j < 1) (horder : Monotone q) :
    ∃ (P P' : ℝ → Matrix (Fin (m + d)) (Fin (m + d)) ℂ)
      (F F' : ℝ → Matrix (Fin (m + d)) (Fin m) ℂ),
      HorizontalLoop P P' F F' ∧
      holonomy F = diagonal (fun j => E (-(2 * Real.pi * q j)) 1) ∧
      length P' ^ 2 = residuePhaseCost q d := by
  let n := chainLength m (s := d)
  let phaseBlocks (r : Fin d) (j : Fin (n r)) := q (compressionIndex r j)
  obtain ⟨P, P', F, F', hL, hΓ, hlen⟩ := exists_phase_blocks_loop n phaseBlocks
    (fun r j => hq (compressionIndex r j))
    (fun r => horder.comp (compressionIndex_strictMono r).monotone)
  let e : (Σ r : Fin d, Fin (n r + 1)) ≃ Fin (m + d) :=
    (Equiv.sigmaCongrRight fun r => finCongr (chainLength_add_stride m r).symm).trans
      (compressionEquiv (m + d) d hd)
  let f := compressionEquiv m d hd
  refine ⟨_, _, _, _, horizontalLoop_reindex hL e.symm f.symm, ?_, ?_⟩
  · rw [holonomy_reindex, hΓ, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext j
    change E (-(2 * Real.pi * q (f (f.symm j)))) 1 = _
    rw [f.apply_symm_apply]
  · rw [length_reindex, hlen]
    rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Construct the exact residue-cost witness for an arbitrary unitary gate, using a sorted list of
its strictly positive unit-interval phases and keeping its identity eigenspace stationary. -/
theorem exists_residue_phase_loop_of_gate (Γ : Matrix κ κ ℂ)
    (hΓ : Γ ∈ unitary (Matrix κ κ ℂ)) (hN : Fintype.card κ < Fintype.card ι) :
    ∃ (m : ℕ) (q : Fin m → ℝ), Monotone q ∧ (∀ j, 0 < q j ∧ q j < 1) ∧
      Γ.charpoly.roots = Multiset.replicate (Fintype.card κ - m) (1 : ℂ) +
        Finset.univ.val.map (fun j : Fin m => E (-(2 * Real.pi * q j)) 1) ∧
      ∃ (P P' : ℝ → Matrix ι ι ℂ) (F F' : ℝ → Matrix ι κ ℂ),
        HorizontalLoop P P' F F' ∧ holonomy F = Γ ∧
        length P' ^ 2 = residuePhaseCost q (Fintype.card ι - Fintype.card κ) := by
  classical
  obtain ⟨p, V, hp, hV, hgate, hroots⟩ := gate_eq_conj_diagonal hΓ
  let a (j : κ) := if p j = 1 then 0 else p j
  have ha (j : κ) : 0 ≤ a j ∧ a j < 1 := by
    unfold a
    split_ifs with hj
    · norm_num
    · exact ⟨(hp j).1, lt_of_le_of_ne (hp j).2 hj⟩
  have hphase (j : κ) : E (-(2 * Real.pi * a j)) 1 = E (-(2 * Real.pi * p j)) 1 := by
    unfold a
    split_ifs with hj
    · rw [hj, mul_zero, neg_zero, mul_one, E_zero_left, E_neg_two_pi_one]
    · rfl
  let α := {j : κ // a j = 0}
  let β := {j : κ // ¬ a j = 0}
  let m := Fintype.card β
  let f₀ := (Fintype.equivFin β).symm
  let q₀ (j : Fin m) := a (f₀ j).val
  let f := (Tuple.sort q₀).trans f₀
  let q := q₀ ∘ Tuple.sort q₀
  have horder : Monotone q := Tuple.monotone_sort q₀
  have hq (j : Fin m) : 0 < q j ∧ q j < 1 := by
    change 0 < a (f j).val ∧ a (f j).val < 1
    exact ⟨lt_of_le_of_ne (ha (f j).val).1 (Ne.symm (f j).property), (ha (f j).val).2⟩
  let d := Fintype.card ι - Fintype.card κ
  have hd : 0 < d := Nat.sub_pos_of_lt hN
  obtain ⟨P, P', F, F', hL, hG, hlen⟩ := exists_residue_phase_loop q hd hq horder
  let eCol : α ⊕ Fin m ≃ κ :=
    (Equiv.sumCongr (Equiv.refl α) f).trans (Equiv.sumCompl fun j => a j = 0)
  have hdim : Fintype.card α + m = Fintype.card κ := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr eCol
  let eRow : ι ≃ α ⊕ Fin (m + d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin]
    dsimp [d]
    omega)
  let P₁ (t : ℝ) := (withStationary (α := α) (P t)).submatrix eRow eRow
  let P₁' (t : ℝ) := (withStationaryDeriv (α := α) (P' t)).submatrix eRow eRow
  let F₁ (t : ℝ) := (withStationary (α := α) (F t)).submatrix eRow eCol.symm
  let F₁' (t : ℝ) := (withStationaryDeriv (α := α) (F' t)).submatrix eRow eCol.symm
  have hL₁ : HorizontalLoop P₁ P₁' F₁ F₁' :=
    horizontalLoop_reindex (horizontalLoop_withStationary (α := α) hL) eRow eCol.symm
  have hG₁ : holonomy F₁ = diagonal (fun j => E (-(2 * Real.pi * a j)) 1) := by
    dsimp only [F₁]
    rw [holonomy_reindex, holonomy_withStationary, hG, withStationary,
      ← Matrix.diagonal_one, Matrix.fromBlocks_diagonal, Matrix.submatrix_diagonal_equiv]
    congr 1
    funext j
    have he := eCol.apply_symm_apply j
    generalize he' : eCol.symm j = z at he ⊢
    rcases z with z | z
    · change z.val = j at he
      subst j
      rw [Function.comp_apply, he']
      change 1 = E (-(2 * Real.pi * a z.val)) 1
      rw [z.property, mul_zero, neg_zero, E_zero_left]
    · change (f z).val = j at he
      subst j
      rw [Function.comp_apply, he']
      rfl
  have hspec : Γ.charpoly.roots = Multiset.replicate (Fintype.card κ - m) (1 : ℂ) +
      Finset.univ.val.map (fun j : Fin m => E (-(2 * Real.pi * q j)) 1) := by
    let ev (j : κ) := E (-(2 * Real.pi * a j)) 1
    have hroot : Γ.charpoly.roots = Finset.univ.val.map ev := by
      rw [hroots]
      congr 1
      funext j
      change _ = E (-(2 * Real.pi * a j)) 1
      rw [hphase, E_one_eq]
    have hi : (fun j : α => ev (eCol (Sum.inl j))) = fun _ => (1 : ℂ) := by
      funext j
      change E (-(2 * Real.pi * a j.val)) 1 = 1
      rw [j.property, mul_zero, neg_zero, E_zero_left]
    have hm : Fintype.card α = Fintype.card κ - m := by omega
    calc
      Γ.charpoly.roots = Finset.univ.val.map ev := hroot
      _ = ((Finset.univ : Finset (α ⊕ Fin m)).val.map (ev ∘ eCol)) := by
        rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
      _ = _ := by
        rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
        change (Finset.univ : Finset α).val.map (fun j => ev (eCol (Sum.inl j))) +
          (Finset.univ : Finset (Fin m)).val.map (fun j => E (-(2 * Real.pi * q j)) 1) = _
        rw [hi, Multiset.map_const', show (Finset.univ : Finset α).val.card = Fintype.card α by
          simp,
          hm]
  refine ⟨m, q, horder, hq, hspec, P₁, P₁', (fun t => F₁ t * V), (fun t => F₁' t * V),
    horizontalLoop_frame_change hL₁ hV, ?_, ?_⟩
  · rw [holonomy_frame_change, hG₁, show (fun j => E (-(2 * Real.pi * a j)) 1) =
      (fun j => E (-(2 * Real.pi * p j)) 1) from funext hphase]
    exact hgate.symm
  · dsimp only [P₁']
    rw [length_reindex, length_withStationary, hlen]

#print axioms exists_residue_phase_loop
#print axioms exists_residue_phase_loop_of_gate

end

end Isoholonomic.Frames.IsoholonomicHomogeneous
