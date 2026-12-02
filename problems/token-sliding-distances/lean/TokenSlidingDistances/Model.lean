import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace TokenSlidingDistances

universe u

/-- An exact-cost walk in a graph whose edge relation records natural-number weights. -/
inductive Walk {V : Type u} (edge : ℕ → V → V → Prop) : ℕ → V → V → Prop
  | nil (x : V) : Walk edge 0 x x
  | cons {a b : ℕ} {x y z : V} : edge a x y → Walk edge b y z → Walk edge (a + b) x z

theorem Walk.append {V : Type u} {edge : ℕ → V → V → Prop}
    {a b : ℕ} {x y z : V} (p : Walk edge a x y) (q : Walk edge b y z) :
    Walk edge (a + b) x z := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => simpa only [Nat.add_assoc] using Walk.cons h (ih q)

theorem Walk.map {V W : Type u} {e : ℕ → V → V → Prop} {f : ℕ → W → W → Prop}
    {n : ℕ} {x y : V} (p : Walk e n x y) (g : V → W)
    (hg : ∀ {w x y}, e w x y → f w (g x) (g y)) : Walk f n (g x) (g y) := by
  induction p with
  | nil => exact Walk.nil _
  | cons h _ ih => exact Walk.cons (hg h) ih

theorem Walk.reverse {V : Type u} {edge : ℕ → V → V → Prop}
    {n : ℕ} {x y : V} (p : Walk edge n x y)
    (hs : ∀ {w x y}, edge w x y → edge w y x) : Walk edge n y x := by
  induction p with
  | nil => exact Walk.nil _
  | @cons a b x y z h p ih =>
    have q := ih.append (Walk.cons (hs h) (Walk.nil x))
    simpa only [Nat.add_zero, Nat.add_comm b a] using q

/-- A walk of length `n` exists and every walk with the same endpoints has length at least `n`. -/
def ExactDistance {V : Type u} (edge : ℕ → V → V → Prop) (x y : V) (n : ℕ) : Prop :=
  Walk edge n x y ∧ ∀ m, Walk edge m x y → n ≤ m

variable {V : Type u} (G : SimpleGraph V)

/-- Frozen positions form an independent set. -/
def Independent (F : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ F → ∀ ⦃y⦄, y ∈ F → ¬ G.Adj x y

/-- A position is unoccupied and is adjacent to none of the frozen positions. -/
def Legal (F : Finset V) (x : V) : Prop :=
  x ∉ F ∧ ∀ ⦃y⦄, y ∈ F → ¬ G.Adj x y

variable [DecidableEq V] in
theorem legal_insert_iff {F : Finset V} {x : V} (hx : x ∉ F) :
    Independent G (insert x F) ↔ Independent G F ∧ Legal G F x := by
  constructor
  · intro h
    refine ⟨fun _ hy _ hz => h (Finset.mem_insert_of_mem hy) (Finset.mem_insert_of_mem hz),
      hx, fun _ hy => h (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy)⟩
  · rintro ⟨h, _, hfree⟩ a ha b hb hab
    rcases Finset.mem_insert.mp ha with hax | haF
    · subst a
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact G.irrefl hab
      · exact hfree hb hab
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hfree haF (G.adj_symm hab)
      · exact h haF hb hab

/-- Each omitted blocker has all its neighbors covered by a retained closed neighborhood. -/
def Covers (F R : Finset V) : Prop :=
  R ⊆ F ∧ ∀ f ∈ F, f ∉ R → ∃ r ∈ R, ∀ x, G.Adj f x → x = r ∨ G.Adj r x

/-- One step in the induced graph of legal positions of the mobile token. -/
def LocalEdge (F : Finset V) (n : ℕ) (x y : V) : Prop :=
  n = 1 ∧ Legal G F x ∧ Legal G F y ∧ G.Adj x y

theorem legal_of_subset {F R : Finset V} (h : R ⊆ F) {x : V} (hx : Legal G F x) :
    Legal G R x :=
  ⟨fun hmem => hx.1 (h hmem), fun _ hmem => hx.2 (h hmem)⟩

theorem omitted_isolated {F R : Finset V} (h : Covers G F R) {x y : V}
    (hx : x ∈ F) (hy : Legal G R y) (hxy : G.Adj x y) : False := by
  by_cases hr : x ∈ R
  · exact hy.2 hr (G.adj_symm hxy)
  · obtain ⟨r, hr, hc⟩ := h.2 x hx hr
    rcases hc y hxy with rfl | hadj
    · exact hy.1 hr
    · exact hy.2 hr (G.adj_symm hadj)

theorem edge_iff_of_covers {F R : Finset V} (h : Covers G F R) {n : ℕ} {x y : V} :
    LocalEdge G F n x y ↔ LocalEdge G R n x y := by
  constructor
  · rintro ⟨hn, hx, hy, hxy⟩
    exact ⟨hn, legal_of_subset G h.1 hx, legal_of_subset G h.1 hy, hxy⟩
  · rintro ⟨hn, hx, hy, hxy⟩
    have legal (a : V) (ha : Legal G R a) (ha' : a ∉ F) : Legal G F a := by
      refine ⟨ha', ?_⟩
      intro f hf haf
      exact omitted_isolated G h hf ha (G.adj_symm haf)
    exact ⟨hn, legal x hx (fun hm => omitted_isolated G h hm hy hxy),
      legal y hy (fun hm => omitted_isolated G h hm hx (G.adj_symm hxy)), hxy⟩

/-- The induced components from a fully legal starting position agree at every walk length. -/
theorem frozen_component {F R : Finset V} (h : Covers G F R) {n : ℕ} {x y : V}
    (_hx : Legal G F x) :
    Walk (LocalEdge G F) n x y ↔ Walk (LocalEdge G R) n x y := by
  constructor
  · intro p
    exact p.map id (fun q => (edge_iff_of_covers G h).mp q)
  · intro p
    exact p.map id (fun q => (edge_iff_of_covers G h).mpr q)

theorem frozen_distance {F R : Finset V} (h : Covers G F R) {n : ℕ} {x y : V}
    (hx : Legal G F x) :
    ExactDistance (LocalEdge G F) x y n ↔ ExactDistance (LocalEdge G R) x y n := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(frozen_component G h hx).mp p, fun _ q => hp _ ((frozen_component G h hx).mpr q)⟩
  · rintro ⟨p, hp⟩
    exact ⟨(frozen_component G h hx).mpr p, fun _ q => hp _ ((frozen_component G h hx).mp q)⟩

variable [DecidableEq V]

/-- A legal elementary slide between full configurations. -/
def Slide (n : ℕ) (I J : Finset V) : Prop :=
  ∃ F x y, Independent G F ∧ LocalEdge G F n x y ∧ I = insert x F ∧ J = insert y F

theorem Slide.reverse {n : ℕ} {I J : Finset V} (h : Slide G n I J) : Slide G n J I := by
  obtain ⟨F, x, y, hF, ⟨hw, hx, hy, hxy⟩, rfl, rfl⟩ := h
  exact ⟨F, y, x, hF, ⟨hw, hy, hx, hxy.symm⟩, rfl, rfl⟩

/-- A weighted edge uses a shortest single-token walk with every other token frozen. -/
def Macro (n : ℕ) (I J : Finset V) : Prop :=
  ∃ F x y, Independent G F ∧ Legal G F x ∧ x ≠ y ∧
    ExactDistance (LocalEdge G F) x y n ∧ I = insert x F ∧ J = insert y F

theorem macro_of_slide {n : ℕ} {I J : Finset V} (s : Slide G n I J) : Macro G n I J := by
  obtain ⟨F, x, y, hF, e, rfl, rfl⟩ := s
  have hxy : x ≠ y := fun h => G.irrefl (h ▸ e.2.2.2)
  refine ⟨F, x, y, hF, e.2.1, hxy, ?_, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa using Walk.cons e (Walk.nil y)
  · intro m p
    cases p with
    | nil => exact (hxy rfl).elim
    | cons h _ => have hn := e.1; have ha := h.1; omega

theorem macro_expands {n : ℕ} {I J : Finset V} (s : Macro G n I J) :
    Walk (Slide G) n I J := by
  obtain ⟨F, x, y, hF, _, _, ⟨p, _⟩, rfl, rfl⟩ := s
  exact p.map (fun v => insert v F) (fun q => ⟨F, _, _, hF, q, rfl, rfl⟩)

/-- Replacing elementary slides by shortest fixed-token runs preserves attainable costs. -/
theorem weighted_walk_iff {n : ℕ} {I J : Finset V} :
    Walk (Macro G) n I J ↔ Walk (Slide G) n I J := by
  constructor
  · intro p
    induction p with
    | nil => exact Walk.nil _
    | cons s _ ih => exact (macro_expands G s).append ih
  · intro p
    exact p.map id (macro_of_slide G)

/-- The exact optimum between full configurations is preserved. -/
theorem weighted_distance_iff {n : ℕ} {I J : Finset V} :
    ExactDistance (Macro G) I J n ↔ ExactDistance (Slide G) I J n := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(weighted_walk_iff G).mp p, fun _ q => hp _ ((weighted_walk_iff G).mpr q)⟩
  · rintro ⟨p, hp⟩
    exact ⟨(weighted_walk_iff G).mpr p, fun _ q => hp _ ((weighted_walk_iff G).mp q)⟩

/-- A fixed-token edge can use any covering subset of the frozen positions. -/
def ReducedMacro (n : ℕ) (I J : Finset V) : Prop :=
  ∃ F R x y, Independent G F ∧ Covers G F R ∧ Legal G F x ∧ x ≠ y ∧
    ExactDistance (LocalEdge G R) x y n ∧ I = insert x F ∧ J = insert y F

theorem reduced_macro_iff {n : ℕ} {I J : Finset V} :
    ReducedMacro G n I J ↔ Macro G n I J := by
  constructor
  · rintro ⟨F, R, x, y, hF, hR, hx, hne, hd, hI, hJ⟩
    exact ⟨F, x, y, hF, hx, hne, (frozen_distance G hR hx).mpr hd, hI, hJ⟩
  · rintro ⟨F, x, y, hF, hx, hne, hd, hI, hJ⟩
    refine ⟨F, F, x, y, hF, ⟨fun _ h => h, ?_⟩, hx, hne, hd, hI, hJ⟩
    exact fun _ hf hn => (hn hf).elim

theorem reduced_weighted_distance_iff {n : ℕ} {I J : Finset V} :
    ExactDistance (ReducedMacro G) I J n ↔ ExactDistance (Slide G) I J n := by
  rw [← weighted_distance_iff]
  have h {m : ℕ} : Walk (ReducedMacro G) m I J ↔ Walk (Macro G) m I J :=
    ⟨fun p => p.map id (fun q => (reduced_macro_iff G).mp q),
      fun p => p.map id (fun q => (reduced_macro_iff G).mpr q)⟩
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨h.mp p, fun _ q => hp _ (h.mpr q)⟩
  · rintro ⟨p, hp⟩
    exact ⟨h.mpr p, fun _ q => hp _ (h.mp q)⟩

end TokenSlidingDistances
