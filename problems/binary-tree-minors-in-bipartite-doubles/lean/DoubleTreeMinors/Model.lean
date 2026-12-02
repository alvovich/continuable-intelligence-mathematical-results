import DoubleTreeMinors.Lift

/-! # Lifting a topological model to a bipartite topological double model -/

open SimpleGraph SimpleGraph.Walk

namespace DoubleTreeMinors

universe u v w

variable {V : Type u} {W : Type v} {E : Type w}
variable {G : SimpleGraph V} {a b : V}

/-- The parity repair for a path with distinct endpoints. The first vertex of the retained path
is either the original start or its first neighbor in the original interior. -/
structure Trimmed (p : G.Walk a b) where
  start : V
  path : G.Walk start b
  simple : path.IsPath
  odd : path.length % 2 = 1
  start_spec : start = a ∨ (G.Adj a start ∧ start ∈ interior p)
  inside : interior path ⊆ interior p

/-- Remove the first edge of an even path. Odd paths are kept. -/
def trim (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) : Trimmed p := by
  by_cases he : p.length % 2 = 1
  · exact ⟨a, p, hp, he, Or.inl rfl, fun _ h => h⟩
  · cases p with
    | nil => exact (hab rfl).elim
    | @cons a c b hac q =>
      have hn : a ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have hlen : q.length % 2 = 1 := by
        change ¬ (q.length + 1) % 2 = 1 at he
        omega
      have hcb : c ≠ b := by
        intro h
        have hnil := hp.of_cons.nil_iff_eq.mpr h
        have hz := hnil.length_eq_zero
        omega
      refine ⟨c, q, hp.of_cons, hlen, Or.inr ⟨hac, ?_⟩, ?_⟩
      · exact ⟨by simp, hac.ne.symm, hcb⟩
      · rintro x ⟨hx, _, hxb⟩
        refine ⟨by simp [hx], ?_, hxb⟩
        rintro rfl
        exact hn hx

/-- An oriented topological model. Each edge has one index and specified source and target.
For an oriented graph the indices are its edges with the chosen directions. -/
structure TopologicalModel (G : SimpleGraph V) (source target : E → W) where
  center : W → V
  center_inj : Function.Injective center
  edge_ne : ∀ e, source e ≠ target e
  path : ∀ e, G.Walk (center (source e)) (center (target e))
  simple : ∀ e, (path e).IsPath
  interior_avoids : ∀ e x, center x ∉ interior (path e)
  interior_disjoint : ∀ e f, e ≠ f → Disjoint (interior (path e)) (interior (path f))

/-- A bipartite topological double model with an allowed-length predicate for branch cycles.
The link paths are indexed by their edge and starting side. Their interiors are pairwise
disjoint and avoid all branch pieces. Each link starts on its specified side and ends on the
opposite side, so the two attachments to each branch are on different sides. -/
structure DoubleModel (G : SimpleGraph V) (source target : E → W) (allowedLength : ℕ → Prop) where
  branch : W → Set (Copy V)
  branch_shape : ∀ x, IsBranch G (branch x) allowedLength
  branch_disjoint : ∀ x y, x ≠ y → Disjoint (branch x) (branch y)
  start : E → V
  finish : E → V
  link : ∀ e s, (double G).Walk (start e, s) (finish e, !s)
  link_path : ∀ e s, (link e s).IsPath
  link_odd : ∀ e s, (link e s).length % 2 = 1
  start_mem : ∀ e s, (start e, s) ∈ branch (source e)
  finish_mem : ∀ e s, (finish e, !s) ∈ branch (target e)
  interior_avoids : ∀ x e s, Disjoint (branch x) (interior (link e s))
  interior_disjoint : ∀ (i j : E × Bool), i ≠ j →
    Disjoint (interior (link i.1 i.2)) (interior (link j.1 j.2))

namespace TopologicalModel

variable {source target : E → W} (M : TopologicalModel G source target)

/-- The repaired path of an edge. -/
def repaired (e : E) : Trimmed (M.path e) :=
  trim (M.path e) (M.simple e) (M.center_inj.ne (M.edge_ne e))

/-- The original branch vertex together with the interior vertices assigned to it. -/
def baseBranch (x : W) : Set V :=
  {v | v = M.center x ∨ ∃ e, source e = x ∧ v = (M.repaired e).start}

lemma baseBranch_disjoint {x y : W} (hxy : x ≠ y) :
    Disjoint (M.baseBranch x) (M.baseBranch y) := by
  refine Set.disjoint_left.mpr ?_
  intro v hx hy
  change v = M.center x ∨ ∃ e, source e = x ∧ v = (M.repaired e).start at hx
  change v = M.center y ∨ ∃ f, source f = y ∧ v = (M.repaired f).start at hy
  have hmain : ∀ {z : W}, v ∈ M.baseBranch z → v = M.center z ∨
      ∃ e, source e = z ∧ v ∈ interior (M.path e) := by
    intro z hz
    rcases hz with hz | ⟨e, he, hv⟩
    · exact Or.inl hz
    · rcases (M.repaired e).start_spec with hs | hs
      · exact Or.inl (hv.trans (hs.trans (congrArg M.center he)))
      · exact Or.inr ⟨e, he, hv ▸ hs.2⟩
  rcases hmain hx with hx' | ⟨e, he, hx'⟩ <;> rcases hmain hy with hy' | ⟨f, hf, hy'⟩
  · exact hxy (M.center_inj (hx'.symm.trans hy'))
  · exact M.interior_avoids f x (hx' ▸ hy')
  · exact M.interior_avoids e y (hy' ▸ hx')
  · exact Set.disjoint_left.mp (M.interior_disjoint e f (by
      rintro rfl
      exact hxy (he.symm.trans hf))) hx' hy'

lemma baseBranch_avoids {x : W} {e : E} :
    Disjoint (M.baseBranch x) (interior (M.repaired e).path) := by
  refine Set.disjoint_left.mpr ?_
  intro v hx hv
  have hi := (M.repaired e).inside hv
  rcases hx with hcenter | ⟨f, _, hstart⟩
  · exact M.interior_avoids e x (hcenter ▸ hi)
  · by_cases hef : f = e
    · subst f
      exact hv.2.1 hstart
    · rcases (M.repaired f).start_spec with hs | hs
      · exact M.interior_avoids e (source f) ((hstart.trans hs) ▸ hi)
      · exact Set.disjoint_left.mp (M.interior_disjoint f e hef) (hstart ▸ hs.2) hi

section FiniteEdges

variable [Fintype E] [DecidableEq W]

/-- The set of nontrivial stubs assigned to a branch. -/
noncomputable def stubs (x : W) : Finset V := by
  classical
  exact (((Finset.univ : Finset E).filter fun e =>
    source e = x ∧ (M.repaired e).start ≠ M.center x).image fun e => (M.repaired e).start)

lemma mem_stubs {x : W} {v : V} : v ∈ M.stubs x ↔
    ∃ e, source e = x ∧ (M.repaired e).start ≠ M.center x ∧ (M.repaired e).start = v := by
  classical
  simp only [stubs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

lemma mem_baseBranch_iff {x : W} {v : V} :
    v ∈ M.baseBranch x ↔ v = M.center x ∨ v ∈ M.stubs x := by
  classical
  change (v = M.center x ∨ ∃ e, source e = x ∧ v = (M.repaired e).start) ↔ _
  rw [M.mem_stubs]
  constructor
  · rintro (h | ⟨e, he, hv⟩)
    · exact Or.inl h
    · by_cases hc : v = M.center x
      · exact Or.inl hc
      · exact Or.inr ⟨e, he, hv.symm ▸ hc, hv.symm⟩
  · rintro (h | ⟨e, he, _, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, hv.symm⟩

lemma stub_adj {x : W} {v : V} (hv : v ∈ M.stubs x) : G.Adj (M.center x) v := by
  obtain ⟨e, he, hn, rfl⟩ := M.mem_stubs.mp hv
  rcases (M.repaired e).start_spec with hs | hs
  · exact (hn (hs.trans (congrArg M.center he))).elim
  · simpa only [he] using hs.1

lemma stubs_card (x : W)
    (hdeg : (((Finset.univ : Finset E).filter fun e => source e = x)).card ≤ 2) :
    (M.stubs x).card ≤ 2 := by
  classical
  apply Finset.card_image_le.trans
  apply Nat.le_trans (Finset.card_le_card ?_) hdeg
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2.1⟩

lemma branch_shape (x : W)
    (hdeg : (((Finset.univ : Finset E).filter fun e => source e = x)).card ≤ 2) :
    IsBranch G (Prod.fst ⁻¹' M.baseBranch x) (· ≤ 6) := by
  classical
  have hc := M.stubs_card x hdeg
  have liftBranch : ∀ {a b : V} (p : G.Walk a b), p.IsPath → p.length ≤ 2 →
      (∀ v, v ∈ M.baseBranch x ↔ v ∈ p.support) →
      IsBranch G (Prod.fst ⁻¹' M.baseBranch x) (· ≤ 6) := by
    intro a b p hp hl hv
    convert branch_of_path hp hl using 1
    ext y
    exact hv y.1
  rcases show (M.stubs x).card = 0 ∨ (M.stubs x).card = 1 ∨ (M.stubs x).card = 2 by omega with
    h | h | h
  · have he := Finset.card_eq_zero.mp h
    apply liftBranch (Walk.nil : G.Walk (M.center x) (M.center x)) IsPath.nil (by simp)
    intro v
    simp [M.mem_baseBranch_iff, he]
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
    have ha := M.stub_adj (show v ∈ M.stubs x by simp [hv])
    apply liftBranch ha.toWalk ha.isPath_toWalk (by simp)
    intro y
    simp [M.mem_baseBranch_iff, hv]
  · obtain ⟨v, w, hvw, hv⟩ := Finset.card_eq_two.mp h
    have ha := M.stub_adj (show v ∈ M.stubs x by simp [hv])
    have hb := M.stub_adj (show w ∈ M.stubs x by simp [hv])
    apply liftBranch (Walk.cons ha.symm hb.toWalk)
    · apply hb.isPath_toWalk.cons
      simp [ha.ne.symm, hvw]
    · simp [SimpleGraph.Adj.toWalk]
    · intro y
      change y ∈ M.baseBranch x ↔ y ∈ [v, M.center x, w]
      simp only [M.mem_baseBranch_iff, hv, Finset.mem_insert, Finset.mem_singleton,
        List.mem_cons, List.not_mem_nil, or_false]
      tauto

end FiniteEdges

/-- The alternating lift of the repaired path, with its odd endpoint side explicit. -/
noncomputable def link (e : E) (s : Bool) :
    (double G).Walk ((M.repaired e).start, s) (M.center (target e), !s) :=
  (lift (M.repaired e).path s).copy rfl (congrArg (M.center (target e), ·) (by
    rw [endSide_mod]
    simp [(M.repaired e).odd]))

lemma link_support (e : E) (s : Bool) :
    (M.link e s).support = (lift (M.repaired e).path s).support := support_copy ..

private lemma eq_head_of_nodup_projection {U : Type*} {a₀ : U} {xs : List U} {ys : List V}
    {f : U → V} (hmap : xs.map f = ys) (hnd : ys.Nodup) (hhead : xs.head? = some a₀)
    {x : U} (hx : x ∈ xs) (he : f x = f a₀) : x = a₀ := by
  have hmem : a₀ ∈ xs := List.mem_of_head? hhead
  exact List.inj_on_of_nodup_map (hmap ▸ hnd) hx hmem he

lemma mem_link_interior_base {e : E} {s : Bool} {z : Copy V}
    (h : z ∈ interior (M.link e s)) : z.1 ∈ interior (M.repaired e).path := by
  let p := (M.repaired e).path
  let q := M.link e s
  have hproj : q.support.map Prod.fst = p.support := by
    rw [M.link_support e s, lift_projection]
  refine ⟨by rw [← hproj]; exact List.mem_map_of_mem h.1, ?_, ?_⟩
  · intro he
    exact h.2.1 (eq_head_of_nodup_projection hproj (M.repaired e).simple.support_nodup
      (by rw [← q.cons_tail_support]; rfl) h.1 he)
  · intro he
    have hrev : q.reverse.support.map Prod.fst = p.reverse.support := by
      rw [support_reverse, support_reverse, List.map_reverse, hproj]
    apply h.2.2
    apply eq_head_of_nodup_projection hrev (M.repaired e).simple.reverse.support_nodup
      (by rw [← q.reverse.cons_tail_support]; rfl) ?_ he
    simpa [q] using h.1

variable [Fintype E] [DecidableEq W]

/-- A topological model of an oriented graph of outdegree at most two lifts to a BTD model. -/
noncomputable def toDoubleModel (hdeg : ∀ x,
    (((Finset.univ : Finset E).filter fun e => source e = x)).card ≤ 2) :
    DoubleModel G source target (· ≤ 6) where
  branch x := Prod.fst ⁻¹' M.baseBranch x
  branch_shape x := M.branch_shape x (hdeg x)
  branch_disjoint _ _ h := Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp (M.baseBranch_disjoint h) hx hy
  start e := (M.repaired e).start
  finish e := M.center (target e)
  link := M.link
  link_path e s := by simpa [link] using lift_isPath (M.repaired e).simple s
  link_odd e s := by simpa [link] using (M.repaired e).odd
  start_mem e _ := Or.inr ⟨e, rfl, rfl⟩
  finish_mem _ _ := Or.inl rfl
  interior_avoids _ _ _ := Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp M.baseBranch_avoids hx (M.mem_link_interior_base hy)
  interior_disjoint i j hij := by
    refine Set.disjoint_left.mpr ?_
    intro z hzi hzj
    by_cases he : i.1 = j.1
    · rcases i with ⟨e, s⟩
      rcases j with ⟨f, t⟩
      dsimp at he
      subst f
      have hst : t = !s := by
        cases s <;> cases t <;> first | rfl | exact (hij rfl).elim
      subst t
      exact lift_disjoint (M.repaired e).simple s
        (M.link_support e s ▸ hzi.1) (M.link_support e (!s) ▸ hzj.1)
    · exact Set.disjoint_left.mp (M.interior_disjoint _ _ he)
        ((M.repaired _).inside (M.mem_link_interior_base hzi))
        ((M.repaired _).inside (M.mem_link_interior_base hzj))

end TopologicalModel

end DoubleTreeMinors
