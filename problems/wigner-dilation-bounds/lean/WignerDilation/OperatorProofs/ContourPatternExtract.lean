import WignerDilation.OperatorProofs.ContourBlockPattern

open WignerDilation.OperatorProofs.Support
open WignerDilation.Support

namespace WignerDilation.OperatorProofs

variable {D : Type*} [DecidableEq D]

/-- In a linearly cut contour each intact original color pair occupies consecutive positions. -/
def MateAdjacency (eta : D → D) (l : List D) : Prop :=
  ∀ x ∈ l, eta x ∈ l → [x, eta x] <:+: l ∨ [eta x, x] <:+: l

omit [DecidableEq D] in
private theorem pair_infix_tail {u v x : D} {l : List D}
    (hu : u ≠ x) (h : [u, v] <:+: x :: l) : [u, v] <:+: l := by
  rcases List.infix_cons_iff.mp h with he | ht
  · exact (hu (List.cons_prefix_cons.mp he).1).elim
  · exact ht

omit [DecidableEq D] in
private theorem MateAdjacency.tail {eta : D → D} {x : D} {l : List D}
    (h : MateAdjacency eta (x :: l)) (hn : (x :: l).Nodup) : MateAdjacency eta l := by
  intro z hz he
  have hx := (List.nodup_cons.mp hn).1
  have hnz : z ≠ x := fun hz' ↦ hx (hz' ▸ hz)
  have hne : eta z ≠ x := fun he' ↦ hx (he' ▸ he)
  rcases h z (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ he) with h' | h'
  · exact .inl (pair_infix_tail hnz h')
  · exact .inr (pair_infix_tail hne h')

omit [DecidableEq D] in
private theorem pair_prefix_of_mem_tail {eta : D → D} {x : D} {l : List D}
    (h : MateAdjacency eta (x :: l)) (hn : (x :: l).Nodup) (hmem : eta x ∈ l)
    (hne : eta x ≠ x) :
    ∃ tail, l = eta x :: tail := by
  have hn' := (List.nodup_cons.mp hn).1
  rcases h x List.mem_cons_self (List.mem_cons_of_mem _ hmem) with hh | hh
  · rcases List.infix_cons_iff.mp hh with hp | hp
    · obtain ⟨tail, htail⟩ := (List.cons_prefix_cons.mp hp).2
      exact ⟨tail, htail.symm⟩
    · exact (hn' (hp.sublist.subset List.mem_cons_self)).elim
  · have hh' := pair_infix_tail hne hh
    exact (hn' (hh'.sublist.subset (by simp))).elim

private theorem countP_unmatched_pair (eta : D → D) (hi : Function.Involutive eta)
    {x : D} {tail : List D} (hn : (x :: eta x :: tail).Nodup) :
    (x :: eta x :: tail).countP (fun z ↦ decide (eta z ∉ x :: eta x :: tail)) =
      tail.countP (fun z ↦ decide (eta z ∉ tail)) := by
  have hx := (List.nodup_cons.mp hn).1
  have hy := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  simp only [List.countP_cons, List.mem_cons, hi x, true_or, or_true,
    not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  apply List.countP_congr
  intro z hz
  have he₁ : eta z ≠ x := by
    intro h
    have : z = eta x := by rw [← h, hi]
    exact hy (this ▸ hz)
  have he₂ : eta z ≠ eta x := by
    intro h
    exact hx (List.mem_cons_of_mem _ (hi.injective h ▸ hz))
  simp [he₁, he₂]

private theorem countP_unmatched_single (eta : D → D) (hi : Function.Involutive eta)
    {x : D} {tail : List D} (hn : eta x ≠ x) (hno : eta x ∉ tail) :
    (x :: tail).countP (fun z ↦ decide (eta z ∉ x :: tail)) =
      tail.countP (fun z ↦ decide (eta z ∉ tail)) + 1 := by
  simp only [List.countP_cons, List.mem_cons, hn, hno, or_self, not_false_eq_true,
    decide_true, ↓reduceIte]
  congr 1
  apply List.countP_congr
  intro z hz
  have he : eta z ≠ x := by
    intro h
    have : z = eta x := by rw [← h, hi]
    exact hno (this ▸ hz)
  simp [he]

def FollowsMate (eta : D → D) : ContourBlock D → Prop
  | .single _ => True
  | .pair x y => eta x = y

/-- The fixed original pairing yields a contour pattern with exactly its unmatched count. -/
theorem exists_contourBlocks (eta : D → D) (hi : Function.Involutive eta)
    (hf : ∀ x, eta x ≠ x) (l : List D) (hn : l.Nodup) (ha : MateAdjacency eta l) :
    ∃ blocks : List (ContourBlock D), blocks.flatMap ContourBlock.darts = l ∧
      (blocks.map ContourBlock.isPair).count false =
        l.countP (fun z ↦ decide (eta z ∉ l)) ∧
      ∀ b ∈ blocks, FollowsMate eta b := by
  match l with
  | [] => exact ⟨[], rfl, rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | x :: tail =>
    by_cases hm : eta x ∈ tail
    · obtain ⟨tail', rfl⟩ := pair_prefix_of_mem_tail ha hn hm (hf x)
      obtain ⟨blocks, hds, hcard, hcol⟩ :=
        exists_contourBlocks eta hi hf tail' hn.of_cons.of_cons ((ha.tail hn).tail hn.of_cons)
      refine ⟨.pair x (eta x) :: blocks, ?_, ?_, ?_⟩
      · simp [ContourBlock.darts, hds]
      · rw [countP_unmatched_pair eta hi hn]
        simpa [ContourBlock.isPair] using hcard
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact hcol b hb
    · obtain ⟨blocks, hds, hcard, hcol⟩ :=
        exists_contourBlocks eta hi hf tail hn.of_cons (ha.tail hn)
      refine ⟨.single x :: blocks, ?_, ?_, ?_⟩
      · simp [ContourBlock.darts, hds]
      · rw [countP_unmatched_single eta hi (hf x) hm]
        simpa [ContourBlock.isPair] using hcard
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · trivial
        · exact hcol b hb

end WignerDilation.OperatorProofs
