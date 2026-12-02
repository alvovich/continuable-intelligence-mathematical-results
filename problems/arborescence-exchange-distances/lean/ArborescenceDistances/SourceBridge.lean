import ArborescenceDistances.FreeRootCheck
import ArborescenceDistances.LocalCuts

/-! # The source factor has exactly its original incomparable root modes -/

namespace ArborescenceDistances

open Finset Relation

namespace Digraph

variable {V A : Type*} {b : ℕ} (D : Digraph V A b)

abbrev SourceVertex := {v : V // D.block v = 0}

/-- Restrict an original vertex to the source. The default is unused on source arcs. -/
def toSourceVertex (base : D.SourceVertex) (v : V) : D.SourceVertex :=
  if h : D.block v = 0 then ⟨v, h⟩ else base

@[simp] theorem toSourceVertex_mem (base : D.SourceVertex) (v : D.SourceVertex) :
    D.toSourceVertex base v = v := by simp [toSourceVertex, v.2]

theorem sourceArc_tail_zero {a : A} (h : D.block (D.head a) = 0) :
    D.block (D.tail a) = 0 := D.zero_is_source a h

private theorem source_collapse_reaches (base : D.SourceVertex) {S : Finset A} {x y : Option V}
    (hw : D.LocalReaches S 0 x y) :
    ReflTransGen (fun p q => ∃ a ∈ S,
      D.toSourceVertex base (D.tail a) = p ∧ D.toSourceVertex base (D.head a) = q)
      (x.elim base (D.toSourceVertex base)) (y.elim base (D.toSourceVertex base)) := by
  induction hw with
  | refl => exact .refl
  | @tail u v _ e ih =>
    obtain ⟨a, ha, hhc, ht, hh⟩ := e
    have htc := D.sourceArc_tail_zero hhc
    have heq : D.localTail 0 (D.tail a) = some (D.tail a) := by simp [localTail, htc]
    rw [← ht, heq] at ih
    rw [← hh]
    exact ih.tail ⟨a, ha, rfl, rfl⟩

private theorem source_expand_reaches (base : D.SourceVertex) {S : Finset A}
    (support : ∀ a ∈ S, D.block (D.head a) = 0) {x y : D.SourceVertex}
    (hw : ReflTransGen (fun p q => ∃ a ∈ S, D.toSourceVertex base (D.tail a) = p ∧
      D.toSourceVertex base (D.head a) = q) x y) :
    D.LocalReaches S 0 (some x.1) (some y.1) := by
  induction hw with
  | refl => exact .refl
  | @tail u v _ e ih =>
    obtain ⟨a, ha, ht, hh⟩ := e
    have hs := support a ha
    have hts := D.sourceArc_tail_zero hs
    have htail := congrArg Subtype.val ht
    have hhead := congrArg Subtype.val hh
    refine ih.tail ⟨a, ha, hs, ?_, ?_⟩
    · rw [localTail, if_pos hts]
      exact congrArg some (by simpa [toSourceVertex, hts] using htail)
    · congr 1
      simpa [toSourceVertex, hs] using hhead

variable [DecidableEq V]

private theorem source_incoming (base : D.SourceVertex) {S : Finset A}
    (support : ∀ a ∈ S, D.block (D.head a) = 0) (v : D.SourceVertex) :
    S.filter (fun a => D.toSourceVertex base (D.head a) = v) = D.Incoming S v.1 := by
  ext a
  simp only [mem_filter, mem_incoming]
  constructor <;> rintro ⟨ha, hv⟩
  · refine ⟨ha, ?_⟩
    simpa [toSourceVertex, support a ha] using congrArg Subtype.val hv
  · refine ⟨ha, Subtype.ext ?_⟩
    simpa [toSourceVertex, support a ha] using hv

theorem sourceTree_iff (base : D.SourceVertex) {S : Finset A} (r : D.SourceVertex)
    (support : ∀ a ∈ S, D.block (D.head a) = 0) :
    D.LocalTree S 0 (some r.1) ↔
      InputTree (D.toSourceVertex base ∘ D.tail) (D.toSourceVertex base ∘ D.head) S r := by
  constructor
  · intro tr
    constructor
    · intro v
      have h := tr.indegree v.1 v.2
      change (S.filter (fun a => D.toSourceVertex base (D.head a) = v)).card = _
      rw [D.source_incoming base support v]
      simpa only [Option.some.injEq, Subtype.ext_iff] using h
    · intro v
      have h := D.source_collapse_reaches base (tr.reaches v.1 v.2)
      simpa only [Function.comp_apply, Option.elim_some, D.toSourceVertex_mem] using h
  · intro tr
    refine ⟨?_, support, ?_, ?_⟩
    · exact if_pos rfl ▸ ⟨r.1, r.2, rfl⟩
    · intro v hv
      let w : D.SourceVertex := ⟨v, hv⟩
      have hh := tr.1 w
      change (S.filter (fun a => D.toSourceVertex base (D.head a) = w)).card = _ at hh
      rw [D.source_incoming base support w] at hh
      simpa only [Option.some.injEq, Subtype.ext_iff] using hh
    · intro v hv
      exact D.source_expand_reaches base support (tr.2 ⟨v, hv⟩)

/-- Exact comparison of source-factor feasibility with the native source vertices. -/
theorem sourceFeasible_iff (base : D.SourceVertex) {S : Finset A} {k : ℕ} {fixed : Option V}
    (support : ∀ a ∈ S, D.block (D.head a) = 0)
    (fixed_in : ∀ v, fixed = some v → D.block v = 0) :
    D.LocalFeasible k fixed 0 S ↔
      InputFeasible (D.toSourceVertex base ∘ D.tail) (D.toSourceVertex base ∘ D.head)
        k (fixed.map (D.toSourceVertex base)) S := by
  constructor
  · rintro ⟨pieces, part, trees⟩
    refine ⟨pieces, part, fun i => ?_⟩
    obtain ⟨r, allowed, tree⟩ := trees i
    obtain ⟨v, hr⟩ := allowed rfl
    obtain ⟨hv, hroot⟩ := hr
    have hvc : D.block v = 0 := by
      have ht := tree.root
      obtain ⟨w, hw, hs⟩ := if_pos (show (0 : Fin (b + 1)) = 0 from rfl) ▸ ht
      exact (Option.some.inj (hv.symm.trans hs)).symm ▸ hw
    subst r
    let u : D.SourceVertex := ⟨v, hvc⟩
    refine ⟨u, ?_, (D.sourceTree_iff base u (fun a ha => support a (part.subset i ha))).mp tree⟩
    intro w hw
    cases fixed with
    | none => cases hw
    | some x =>
      have hvx := hroot x rfl
      have he : D.toSourceVertex base x = w := Option.some.inj hw
      rw [← he, ← hvx]
      exact (D.toSourceVertex_mem base u).symm
  · rintro ⟨pieces, part, trees⟩
    refine ⟨pieces, part, fun i => ?_⟩
    obtain ⟨r, allowed, tree⟩ := trees i
    refine ⟨some r.1, fun _ => ⟨r.1, rfl, ?_⟩,
      (D.sourceTree_iff base r (fun a ha => support a (part.subset i ha))).mpr tree⟩
    intro v hv
    have h := allowed (D.toSourceVertex base v) (by simp [hv])
    exact (congrArg Subtype.val h).trans (by simp [toSourceVertex, fixed_in v hv])

end Digraph
end ArborescenceDistances
