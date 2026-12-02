import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max

namespace PowerDominationRigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

open scoped Classical in
/-- The vertices initially observed from the seed. -/
noncomputable def closed (S : Finset V) : Finset V :=
  univ.filter (fun v => v ∈ S ∨ ∃ u ∈ S, G.Adj u v)

@[simp] theorem mem_closed {S : Finset V} {v : V} :
    v ∈ closed G S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
  simp [closed]

theorem subset_closed (S : Finset V) : S ⊆ closed G S :=
  fun _ h => (mem_closed G).2 (Or.inl h)

theorem closed_mono {S T : Finset V} (h : S ⊆ T) : closed G S ⊆ closed G T := by
  intro v hv
  rcases (mem_closed G).1 hv with hv | ⟨u, hu, huv⟩
  · exact (mem_closed G).2 (Or.inl (h hv))
  · exact (mem_closed G).2 (Or.inr ⟨u, h hu, huv⟩)

theorem disjoint_closed_comm {S F : Finset V} :
    Disjoint F (closed G S) ↔ Disjoint S (closed G F) := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor <;> intro h u hu hu'
  · rcases (mem_closed G).1 hu' with hu' | ⟨v, hv, hvu⟩
    · exact h hu' (subset_closed G S hu)
    · exact h hv ((mem_closed G).2 (Or.inr ⟨u, hu, hvu.symm⟩))
  · rcases (mem_closed G).1 hu' with hu' | ⟨v, hv, hvu⟩
    · exact h hu' (subset_closed G F hu)
    · exact h hv ((mem_closed G).2 (Or.inr ⟨u, hu, hvu.symm⟩))

/-- A blue vertex has exactly one white neighbor. -/
structure CanForce (S : Finset V) (u w : V) : Prop where
  blue : u ∈ S
  white : w ∉ S
  adj : G.Adj u w
  unique : ∀ {z : V}, z ∉ S → G.Adj u z → z = w

/-- A finite, chronological sequence of ordinary zero forcing steps. -/
inductive Reach : Finset V → Finset V → Prop where
  | refl (S : Finset V) : Reach S S
  | step {S T : Finset V} {u w : V} :
      Reach S T → CanForce G T u w → Reach S (insert w T)

omit [Fintype V] in
theorem Reach.subset {G : SimpleGraph V} {S T : Finset V} (h : Reach G S T) : S ⊆ T := by
  induction h with
  | refl => exact Subset.rfl
  | step _ _ ih => exact ih.trans (subset_insert _ _)

omit [Fintype V] in
theorem Reach.trans {G : SimpleGraph V} {S T U : Finset V} (hST : Reach G S T) (hTU : Reach G T U) :
    Reach G S U := by
  induction hTU with
  | refl => exact hST
  | step _ hf ih => exact .step ih hf

/-- An initial closed neighborhood can color the whole graph. -/
def PowerDominating (S : Finset V) : Prop :=
  Reach G (closed G S) univ

/-- A fort is a nonempty set that no outside vertex can force into first. -/
structure Fort (F : Finset V) : Prop where
  nonempty : F.Nonempty
  other : ∀ ⦃u w⦄, u ∉ F → w ∈ F → G.Adj u w →
    ∃ z ∈ F, z ≠ w ∧ G.Adj u z

omit [Fintype V] in
theorem Fort.reach_disjoint {G : SimpleGraph V} {F S T : Finset V} (hF : Fort G F)
    (hS : Disjoint F S) (h : Reach G S T) : Disjoint F T := by
  induction h with
  | refl => exact hS
  | @step T u w _ hf ih =>
    apply Finset.disjoint_left.2
    intro x hx hx'
    rcases mem_insert.1 hx' with rfl | hx'
    · have hu := fun huF => Finset.disjoint_left.1 ih huF hf.blue
      obtain ⟨z, hz, hzw, huz⟩ := hF.other hu hx hf.adj
      exact hzw (hf.unique (Finset.disjoint_left.1 ih hz) huz)
    · exact Finset.disjoint_left.1 ih hx hx'

omit [Fintype V] in
/-- Forcing increases cardinality until a terminal set is reached. -/
theorem exists_terminal [Finite V] (S : Finset V) :
    ∃ T, Reach G S T ∧ ∀ u w, ¬CanForce G T u w := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have advance (n : ℕ) (U : Finset V) (hU : Fintype.card V - U.card = n) :
      ∃ T, Reach G U T ∧ ∀ u w, ¬CanForce G T u w := by
    induction n using Nat.strong_induction_on generalizing U with
    | h n ih =>
      by_cases hs : ∀ u w, ¬CanForce G U u w
      · exact ⟨U, .refl _, hs⟩
      · push Not at hs
        obtain ⟨u, w, hf⟩ := hs
        have hcard := card_insert_of_notMem hf.white
        have hbound := card_le_univ (s := insert w U)
        have hlt : Fintype.card V - (insert w U).card < n := by omega
        obtain ⟨T, hreach, hstop⟩ := ih _ hlt (insert w U) rfl
        exact ⟨T, (.step (.refl U) hf : Reach G U (insert w U)).trans hreach, hstop⟩
  exact advance _ S rfl

theorem fort_of_terminal {T : Finset V} (hT : T ≠ univ)
    (hstop : ∀ u w, ¬CanForce G T u w) : Fort G (univ \ T) := by
  refine ⟨?_, ?_⟩
  · apply nonempty_of_ne_empty
    intro h
    exact hT (univ_subset_iff.1 (sdiff_eq_empty_iff_subset.1 h))
  · intro u w hu hw huw
    have huT : u ∈ T := by simpa using hu
    have hwT : w ∉ T := (mem_sdiff.1 hw).2
    by_contra! hn
    apply hstop u w
    refine ⟨huT, hwT, huw, ?_⟩
    intro z hz huz
    by_contra hzw
    exact hn z (by simp [hz]) hzw huz

theorem failed_iff_fort {S : Finset V} :
    ¬PowerDominating G S ↔ ∃ F, Fort G F ∧ Disjoint S (closed G F) := by
  constructor
  · intro h
    obtain ⟨T, hST, ht⟩ := exists_terminal G (closed G S)
    have hT : T ≠ univ := fun he => h (show Reach G (closed G S) univ by rwa [← he])
    refine ⟨univ \ T, fort_of_terminal G hT ht, (disjoint_closed_comm G).1 ?_⟩
    exact Finset.disjoint_left.2 (fun x hx hx' => (mem_sdiff.1 hx).2 (hST.subset hx'))
  · rintro ⟨F, hF, hSF⟩ hPD
    obtain ⟨x, hx⟩ := hF.nonempty
    exact Finset.disjoint_left.1 (hF.reach_disjoint ((disjoint_closed_comm G).2 hSF) hPD)
      hx (mem_univ x)

theorem maximal_failure_closed_fort {S F : Finset V} (hF : Fort G F)
    (hS : Disjoint S (closed G F))
    (hmax : ∀ x ∉ S, PowerDominating G (insert x S)) :
    closed G F = univ \ S := by
  ext x
  simp only [mem_sdiff, mem_univ, true_and]
  constructor
  · intro hx hx'
    exact Finset.disjoint_left.1 hS hx' hx
  · intro hx
    by_contra hxc
    apply (failed_iff_fort G).2 ⟨F, hF, ?_⟩ (hmax x hx)
    exact Finset.disjoint_left.2 (fun z hz hzf => (mem_insert.1 hz).elim
      (fun he => hxc (he ▸ hzf)) (fun hz' => Finset.disjoint_left.1 hS hz' hzf))

end PowerDominationRigidity
