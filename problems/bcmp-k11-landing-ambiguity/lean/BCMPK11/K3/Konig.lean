import BCMPK11.K3.Basic

/-!
# Kőnig's lemma over σ-histories (Lemma 16 of the note)

Here "the note" is the accompanying note on Theorem R (same authors).

`konig_play`: let `x : ℕ → D` be a sequence of directions and `ψ : ℕ → Fin 3 → Prop` a constraint
on the label of each step. If for every length `L` there is a σ-history of length `L` whose
edge `i` has direction `x i` and a label satisfying `ψ i`, then there is a play consistent with
`σ` whose edge `n` has direction `x n` and a label satisfying `ψ n`, for every `n`.

The proof is `exists_seq_forall_proj_of_forall_finite` (Mathlib, `Mathlib/Order/KonigLemma.lean`)
for the inverse system of such σ-histories of length `L`, with `take` as projection; each level is
finite by `histories_finite`.
-/

set_option autoImplicit false

namespace BCMPK3

open BCMP

section Konig

variable {D Q : Type} {A : Arena D Q (Fin 3)} (σ : Strategy A .eve)

/-- A σ-history of length `L` whose edge `i` has direction `x i` and a label satisfying `ψ i`. -/
def KGood (x : ℕ → D) (ψ : ℕ → Fin 3 → Prop) (L : ℕ) (h : List A.Edge) : Prop :=
  IsSigmaHistory A σ h ∧ h.length = L ∧
    ∀ (i : ℕ) (hi : i < h.length), (h[i]'hi).dir = x i ∧ ψ i (h[i]'hi).label

/-- σ-histories are closed under prefixes. -/
theorem isSigmaHistory_take {h : List A.Edge} (hh : IsSigmaHistory A σ h) (L : ℕ) :
    IsSigmaHistory A σ (h.take L) := by
  obtain ⟨hh1, hh2⟩ := hh
  refine ⟨fun i hi => ?_, fun i hi ho => ?_⟩
  · have hi' : i < h.length := by simp at hi; omega
    have hiL : i < L := by simp at hi; omega
    rw [List.getElem_take, hh1 i hi', List.take_take, Nat.min_eq_left hiL.le]
  · have hi' : i < h.length := by simp at hi; omega
    have hiL : i < L := by simp at hi; omega
    have e : (h.take L).take i = h.take i := by rw [List.take_take, Nat.min_eq_left hiL.le]
    rw [List.getElem_take, hh2 i hi' (by rw [← e]; exact ho)]
    exact move_congr σ _ _ e.symm _ _

theorem kgood_take {x : ℕ → D} {ψ : ℕ → Fin 3 → Prop} {L L' : ℕ} {h : List A.Edge}
    (hh : KGood σ x ψ L' h) (hLL : L ≤ L') : KGood σ x ψ L (h.take L) := by
  obtain ⟨hs, hl, hd⟩ := hh
  refine ⟨isSigmaHistory_take σ hs L, by rw [List.length_take, hl, Nat.min_eq_left hLL],
    fun i hi => ?_⟩
  have hi' : i < h.length := by simp at hi; omega
  rw [List.getElem_take]
  exact hd i hi'

variable [Finite D] [Finite Q]

/-- **Kőnig's lemma over σ-histories.** If for every `L` there is a σ-history of length `L`
following `x` with labels constrained by `ψ`, then there is a play consistent with `σ` following
`x` with labels constrained by `ψ`. -/
theorem konig_play (x : ℕ → D) (ψ : ℕ → Fin 3 → Prop) (hex : ∀ L, ∃ h, KGood σ x ψ L h) :
    ∃ ρ : ℕ → A.Edge, A.IsPlay ρ ∧ σ.Consistent ρ ∧
      ∀ n, (ρ n).dir = x n ∧ ψ n (ρ n).label := by
  let α : ℕ → Type := fun L => {h : List A.Edge // KGood σ x ψ L h}
  have hfinL : ∀ L, Finite (α L) := fun L =>
    ((histories_finite A L).subset fun h hh => ⟨hh.1.1, hh.2.1⟩).to_subtype
  have hne : ∀ L, Nonempty (α L) := fun L =>
    let ⟨h, hh⟩ := hex L
    ⟨⟨h, hh⟩⟩
  let proj : {i j : ℕ} → i ≤ j → α j → α i := fun {i _} hij b =>
    ⟨b.1.take i, kgood_take σ b.2 hij⟩
  have := hfinL 0
  have := hne
  obtain ⟨F, hF⟩ := exists_seq_forall_proj_of_forall_finite (α := α) proj
    (fun i a => Subtype.ext (List.take_of_length_le (le_of_eq a.2.2.1)))
    (fun i j k hij hjk a => Subtype.ext (by
      change (a.1.take j).take i = a.1.take i
      rw [List.take_take, Nat.min_eq_left hij]))
    (fun i a => by have := hfinL (i + 1); exact Set.toFinite _)
  have hlen : ∀ n, (F n).1.length = n := fun n => (F n).2.2.1
  have htake : ∀ i j, i ≤ j → (F j).1.take i = (F i).1 :=
    fun i j hij => congrArg Subtype.val (hF hij)
  let ρ : ℕ → A.Edge := fun n => (F (n + 1)).1[n]'(by rw [hlen]; omega)
  have hget : ∀ n i (hi : i < n), (F n).1[i]'(by rw [hlen]; exact hi) = ρ i := by
    intro n i hi
    have e := htake (i + 1) n hi
    calc (F n).1[i]'(by rw [hlen]; exact hi)
        = ((F n).1.take (i + 1))[i]'(by simp [hlen]; omega) := by rw [List.getElem_take]
      _ = (F (i + 1)).1[i]'(by rw [hlen]; omega) := List.getElem_of_eq e _
  have hhist : ∀ n, A.hist ρ n = (F n).1 := by
    intro n
    apply List.ext_getElem
    · simp [Arena.hist, hlen]
    · intro i h1 h2
      simp only [Arena.hist, List.getElem_map, List.getElem_range]
      exact (hget n i (by rw [hlen] at h2; exact h2)).symm
  have hsrc : ∀ n, (ρ n).src = A.endPos (A.hist ρ n) := by
    intro n
    have := (F (n + 1)).2.1.1 n (by rw [hlen]; omega)
    rw [htake n (n + 1) (Nat.le_succ n)] at this
    rw [hhist]
    exact this
  refine ⟨ρ, ⟨?_, fun n => ?_⟩, fun n ho => ?_, fun n => ?_⟩
  · rw [hsrc 0]
    simp [Arena.hist, Arena.endPos]
  · rw [hsrc (n + 1), endPos_hist_succ A ρ n]
  · have ho' : A.owner (A.endPos ((F (n + 1)).1.take n)) = .eve := by
      rw [htake n (n + 1) (Nat.le_succ n), ← hhist]
      exact ho
    have := (F (n + 1)).2.1.2 n (by rw [hlen]; omega) ho'
    exact this.trans (move_congr σ _ _ (by rw [htake n (n + 1) (Nat.le_succ n), hhist]) _ _)
  · exact (F (n + 1)).2.2.2 n (by rw [hlen]; omega)

end Konig

end BCMPK3
