import EquiangularSeventh.Bridge
import EquiangularSeventh.ExplicitCode

/-!
# Satisfiability of the hypotheses of `Statement`

For every `n ≥ 1129` the explicit code `Unconnected.wv n` (all inner products `+1/7`, all signs
`+1`) satisfies the hypotheses of `Statement`: it is a code, the switching is Perron, and the
graph of negative pairs is empty, hence triangle-free.
-/

namespace EquiangularSeventh

open scoped InnerProductSpace

/-- The hypotheses of `Statement` hold for the explicit code `Unconnected.wv n`, `n ≥ 1129`. -/
theorem statement_hyps (n : ℕ) (hn : 1129 ≤ n) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin (n + 1)), IsCode v ∧
      ∃ σ : Fin n → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ PerronCode (fun i => σ i • v i) ∧
        (negGraph (fun i => σ i • v i)).CliqueFree 3 := by
  obtain ⟨v, hv, σ, hs, hP, ht⟩ := Unconnected.rung_statement_hyps n hn
  exact ⟨v, (isCode_iff v).2 hv, σ, hs, (perronCode_iff _).2 hP,
    (triFree_iff_cliqueFree _).1 ht⟩

/-- The hypotheses of `Statement` hold for `1129` vectors in `ℝ^1130`. -/
theorem main_witness : ∃ (n d : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) (_ : IsCode v)
    (_ : ∃ σ : Fin n → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ PerronCode (fun i => σ i • v i) ∧
      (negGraph (fun i => σ i • v i)).CliqueFree 3), True := by
  obtain ⟨v, hv, h⟩ := statement_hyps 1129 le_rfl
  exact ⟨1129, 1130, v, hv, h, trivial⟩

/-- The constants of the case `k = 3` of the conjecture: `binom(4k² + 4k, 2) = 1128`, and for
`d ≥ 1` the floor `⌊(k + 1)(d - 1)/k⌋` equals the natural-number expression `4 * (d - 1) / 3` of
`Statement`. -/
theorem rung_constants (d : ℕ) (hd : 1 ≤ d) :
    (4 * 3 ^ 2 + 4 * 3).choose 2 = 1128 ∧
      ⌊((3 + 1 : ℝ) * ((d : ℝ) - 1)) / 3⌋₊ = 4 * (d - 1) / 3 := by
  refine ⟨by norm_num [Nat.choose_two_right], ?_⟩
  have h : (3 + 1 : ℝ) * ((d : ℝ) - 1) = ((4 * (d - 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hd]
    ring
  rw [h]
  exact_mod_cast Nat.floor_div_eq_div (K := ℝ) (4 * (d - 1)) 3

end EquiangularSeventh
