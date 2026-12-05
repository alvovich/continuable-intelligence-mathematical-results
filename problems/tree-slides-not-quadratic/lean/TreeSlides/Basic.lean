import Mathlib

/-!
# Rooted trees, covers and slides

A rooted tree is a root label with a list of rooted trees. `ok B S t`: the set `S` meets every
path on `B + 2` vertices of `t`, in the recursive form. `W B t m S S'`: at most `m` slides from
`S` to `S'` inside `t`; sets are compared on the vertices of `t` only.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace TreeSlides

open Classical

inductive RT (V : Type) : Type
  | node : V → List (RT V) → RT V

variable {V : Type}

namespace RT

def root : RT V → V
  | node v _ => v

def kids : RT V → List (RT V)
  | node _ L => L

@[simp] theorem root_node (v : V) (L : List (RT V)) : root (node v L) = v := rfl

theorem ind {P : RT V → Prop} (h : ∀ v L, (∀ c ∈ L, P c) → P (node v L)) : ∀ t, P t
  | node v L => h v L (fun c _ => ind h c)

def verts : RT V → List V
  | node v L => v :: L.flatMap verts

theorem verts_node (v : V) (L : List (RT V)) : verts (node v L) = v :: L.flatMap verts := by
  rw [verts]

def size (t : RT V) : ℕ := t.verts.length

theorem size_node (v : V) (L : List (RT V)) : size (node v L) = 1 + (L.map size).sum := by
  simp only [size, verts_node, List.length_cons, List.length_flatMap]
  rw [add_comm]; rfl

theorem size_pos (t : RT V) : 1 ≤ size t := by
  cases t; rw [size_node]; omega

theorem root_mem (t : RT V) : t.root ∈ t.verts := by
  cases t; rw [verts_node]; simp

theorem mem_verts_node {v : V} {L : List (RT V)} {x : V} :
    x ∈ verts (node v L) ↔ x = v ∨ ∃ c ∈ L, x ∈ verts c := by
  rw [verts_node]; simp

/-- distinct labels -/
def Good (t : RT V) : Prop := t.verts.Nodup

theorem good_node {v : V} {L : List (RT V)} : Good (node v L) ↔
    (∀ c ∈ L, v ∉ verts c) ∧ (∀ c ∈ L, Good c) ∧
      L.Pairwise (fun a b => List.Disjoint (verts a) (verts b)) := by
  unfold Good
  rw [verts_node, List.nodup_cons, List.nodup_flatMap]
  simp only [List.mem_flatMap, not_exists, not_and]

theorem Good.kid {v : V} {L : List (RT V)} (h : Good (node v L)) {c : RT V} (hc : c ∈ L) : Good c :=
  (good_node.1 h).2.1 c hc

theorem Good.notMem {v : V} {L : List (RT V)} (h : Good (node v L)) {c : RT V} (hc : c ∈ L) :
    v ∉ verts c := (good_node.1 h).1 c hc

theorem Good.ne {v : V} {L : List (RT V)} (h : Good (node v L)) {c : RT V} (hc : c ∈ L) {x : V}
    (hx : x ∈ verts c) : x ≠ v := fun e => h.notMem hc (e ▸ hx)

theorem Good.eq_of_mem {v : V} {L : List (RT V)} (h : Good (node v L)) {c c' : RT V} (hc : c ∈ L)
    (hc' : c' ∈ L) {x : V} (hx : x ∈ verts c) (hx' : x ∈ verts c') : c = c' := by
  by_contra hne
  have hp := (good_node.1 h).2.2
  have hs : Std.Symm (fun a b : RT V => List.Disjoint (verts a) (verts b)) :=
    ⟨fun a b hd => hd.symm⟩
  exact (hp.forall hc hc' hne) hx hx'

theorem Good.eq_of_root {v : V} {L : List (RT V)} (h : Good (node v L)) {c c' : RT V} (hc : c ∈ L)
    (hc' : c' ∈ L) (hr : c.root = c'.root) : c = c' :=
  h.eq_of_mem hc hc' (root_mem c) (hr ▸ root_mem c')

theorem Good.nodup {v : V} {L : List (RT V)} (h : Good (node v L)) : L.Nodup := by
  have hp := (good_node.1 h).2.2
  refine hp.imp ?_
  intro a b hd e
  subst e
  exact hd (root_mem a) (root_mem a)

/-- largest entry -/
def lmax (l : List ℕ) : ℕ := l.foldr max 0

theorem le_lmax {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ lmax l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [lmax, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem lmax_le {l : List ℕ} {b : ℕ} (h : ∀ a ∈ l, a ≤ b) : lmax l ≤ b := by
  induction l with
  | nil => simp [lmax]
  | cons c l ih =>
    simp only [lmax, List.foldr_cons] at ih ⊢
    exact max_le (h c (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem lmax_mono {L : List (RT V)} {f g : RT V → ℕ} (h : ∀ c ∈ L, f c ≤ g c) :
    lmax (L.map f) ≤ lmax (L.map g) := by
  apply lmax_le
  intro a ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
  exact le_trans (h c hc) (le_lmax (List.mem_map_of_mem hc))

theorem lmax_perm {l l' : List ℕ} (h : l.Perm l') : lmax l = lmax l' :=
  le_antisymm (lmax_le fun _ ha => le_lmax (h.mem_iff.1 ha))
    (lmax_le fun _ ha => le_lmax (h.mem_iff.2 ha))

/-- every entry is at most `B`, and so is the sum of two entries of different children -/
def Fits (B : ℕ) (L : List (RT V)) (f : RT V → ℕ) : Prop :=
  (∀ c ∈ L, f c ≤ B) ∧ ∀ c ∈ L, ∀ c' ∈ L, c.root ≠ c'.root → f c + f c' ≤ B

theorem Fits.mono {B : ℕ} {L : List (RT V)} {f g : RT V → ℕ} (h : Fits B L g)
    (hfg : ∀ c ∈ L, f c ≤ g c) : Fits B L f :=
  ⟨fun c hc => le_trans (hfg c hc) (h.1 c hc), fun c hc c' hc' hn =>
    le_trans (Nat.add_le_add (hfg c hc) (hfg c' hc')) (h.2 c hc c' hc' hn)⟩

theorem Fits.subset {B : ℕ} {L L' : List (RT V)} {f : RT V → ℕ} (h : Fits B L f) (hs : L' ⊆ L) :
    Fits B L' f :=
  ⟨fun c hc => h.1 c (hs hc), fun c hc c' hc' hn => h.2 c (hs hc) c' (hs hc') hn⟩

/-- number of vertices on a longest free path going down from the root -/
def val (S : Finset V) : RT V → ℕ
  | node v L => if v ∈ S then 0 else 1 + lmax (L.map (val S))

theorem val_node (S : Finset V) (v : V) (L : List (RT V)) :
    val S (node v L) = if v ∈ S then 0 else 1 + lmax (L.map (val S)) := by
  rw [val]

/-- `S` is a path vertex cover for paths on `B + 2` vertices -/
def ok (B : ℕ) (S : Finset V) : RT V → Prop
  | node v L => (∀ c, (_ : c ∈ L) → ok B S c) ∧ (v ∈ S ∨ Fits B L (val S))
termination_by t => sizeOf t

theorem ok_node {B : ℕ} {S : Finset V} {v : V} {L : List (RT V)} :
    ok B S (node v L) ↔ (∀ c ∈ L, ok B S c) ∧ (v ∈ S ∨ Fits B L (val S)) := by
  rw [ok]

/-- number of tokens on the vertices of `t` -/
def cnt (S : Finset V) (t : RT V) : ℕ := t.verts.countP (fun x => decide (x ∈ S))

theorem cnt_node (S : Finset V) (v : V) (L : List (RT V)) :
    cnt S (node v L) = (if v ∈ S then 1 else 0) + (L.map (cnt S)).sum := by
  simp only [cnt, verts_node, List.countP_cons, List.countP_flatMap, decide_eq_true_eq]
  rw [add_comm]; rfl

theorem cnt_le (S : Finset V) (t : RT V) : cnt S t ≤ size t := List.countP_le_length

/-- the two sets agree on the vertices of `t` -/
def Eqv (t : RT V) (S S' : Finset V) : Prop := ∀ x ∈ t.verts, (x ∈ S ↔ x ∈ S')

theorem Eqv.refl (t : RT V) (S : Finset V) : Eqv t S S := fun _ _ => Iff.rfl

theorem Eqv.symm {t : RT V} {S S' : Finset V} (h : Eqv t S S') : Eqv t S' S :=
  fun x hx => (h x hx).symm

theorem Eqv.trans {t : RT V} {S S' S'' : Finset V} (h : Eqv t S S') (h' : Eqv t S' S'') :
    Eqv t S S'' := fun x hx => (h x hx).trans (h' x hx)

theorem eqv_node {v : V} {L : List (RT V)} {S S' : Finset V} :
    Eqv (node v L) S S' ↔ (v ∈ S ↔ v ∈ S') ∧ ∀ c ∈ L, Eqv c S S' := by
  constructor
  · intro h
    exact ⟨h v (mem_verts_node.2 (Or.inl rfl)), fun c hc x hx =>
      h x (mem_verts_node.2 (Or.inr ⟨c, hc, hx⟩))⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases mem_verts_node.1 hx with rfl | ⟨c, hc, hx⟩
    · exact h1
    · exact h2 c hc x hx

theorem Eqv.val_eq {S S' : Finset V} : ∀ {t : RT V}, Eqv t S S' → val S t = val S' t := by
  intro t
  induction t using ind with
  | h v L ih =>
    intro h
    rw [eqv_node] at h
    rw [val_node, val_node, List.map_congr_left (fun c hc => ih c hc (h.2 c hc))]
    simp only [h.1]

theorem Eqv.ok_iff {B : ℕ} {S S' : Finset V} : ∀ {t : RT V}, Eqv t S S' → (ok B S t ↔ ok B S' t) := by
  intro t
  induction t using ind with
  | h v L ih =>
    intro h
    rw [eqv_node] at h
    rw [ok_node, ok_node, h.1]
    have h1 : (∀ c ∈ L, ok B S c) ↔ ∀ c ∈ L, ok B S' c :=
      forall₂_congr fun c hc => ih c hc (h.2 c hc)
    have h2 : Fits B L (val S) ↔ Fits B L (val S') :=
      ⟨fun hf => hf.mono fun c hc => (h.2 c hc).val_eq.symm.le,
        fun hf => hf.mono fun c hc => (h.2 c hc).val_eq.le⟩
    rw [h1, h2]

theorem Eqv.cnt_eq {S S' : Finset V} {t : RT V} (h : Eqv t S S') : cnt S t = cnt S' t := by
  unfold cnt
  apply List.countP_congr
  intro x hx
  simpa using h x hx

/-- parent and child -/
inductive Adj : RT V → V → V → Prop
  | down {v : V} {L : List (RT V)} {c : RT V} : c ∈ L → Adj (node v L) v c.root
  | up {v : V} {L : List (RT V)} {c : RT V} : c ∈ L → Adj (node v L) c.root v
  | sub {v : V} {L : List (RT V)} {c : RT V} {a b : V} : c ∈ L → Adj c a b → Adj (node v L) a b

theorem adj_node {v : V} {L : List (RT V)} {a b : V} : Adj (node v L) a b ↔
    (a = v ∧ ∃ c ∈ L, b = c.root) ∨ (b = v ∧ ∃ c ∈ L, a = c.root) ∨ ∃ c ∈ L, Adj c a b := by
  constructor
  · intro h
    cases h with
    | down hc => exact Or.inl ⟨rfl, _, hc, rfl⟩
    | up hc => exact Or.inr (Or.inl ⟨rfl, _, hc, rfl⟩)
    | sub hc h => exact Or.inr (Or.inr ⟨_, hc, h⟩)
  · rintro (⟨rfl, c, hc, rfl⟩ | ⟨rfl, c, hc, rfl⟩ | ⟨c, hc, h⟩)
    · exact Adj.down hc
    · exact Adj.up hc
    · exact Adj.sub hc h

theorem Adj.symm {t : RT V} {a b : V} (h : Adj t a b) : Adj t b a := by
  induction h with
  | down hc => exact Adj.up hc
  | up hc => exact Adj.down hc
  | sub hc _ ih => exact Adj.sub hc ih

theorem Adj.mem {t : RT V} {a b : V} (h : Adj t a b) : a ∈ t.verts ∧ b ∈ t.verts := by
  induction h with
  | down hc =>
    exact ⟨mem_verts_node.2 (Or.inl rfl), mem_verts_node.2 (Or.inr ⟨_, hc, root_mem _⟩)⟩
  | up hc =>
    exact ⟨mem_verts_node.2 (Or.inr ⟨_, hc, root_mem _⟩), mem_verts_node.2 (Or.inl rfl)⟩
  | sub hc _ ih =>
    exact ⟨mem_verts_node.2 (Or.inr ⟨_, hc, ih.1⟩), mem_verts_node.2 (Or.inr ⟨_, hc, ih.2⟩)⟩

/-- one slide inside `t`; outside `t` nothing is said -/
def Step (B : ℕ) (t : RT V) (S S' : Finset V) : Prop :=
  ok B S t ∧ ok B S' t ∧ ∃ a b, Adj t a b ∧ a ∈ S ∧ b ∉ S ∧ a ∉ S' ∧ b ∈ S' ∧
    ∀ x ∈ t.verts, x ≠ a → x ≠ b → (x ∈ S ↔ x ∈ S')

theorem Step.symm {B : ℕ} {t : RT V} {S S' : Finset V} (h : Step B t S S') : Step B t S' S := by
  obtain ⟨h1, h2, a, b, hab, ha, hb, ha', hb', hx⟩ := h
  exact ⟨h2, h1, b, a, hab.symm, hb', ha', hb, ha, fun x hxt h1 h2 => (hx x hxt h2 h1).symm⟩

/-- at most `m` slides inside `t` -/
inductive W (B : ℕ) (t : RT V) : ℕ → Finset V → Finset V → Prop
  | nil {m : ℕ} {S S' : Finset V} : ok B S t → Eqv t S S' → W B t m S S'
  | step {m : ℕ} {S S' S'' : Finset V} : Step B t S S' → W B t m S' S'' → W B t (m + 1) S S''

theorem Step.congr_left {B : ℕ} {t : RT V} {S S' S₁ : Finset V} (h : Step B t S S') (e : Eqv t S S₁) :
    Step B t S₁ S' := by
  obtain ⟨h1, h2, a, b, hab, ha, hb, ha', hb', hx⟩ := h
  exact ⟨e.ok_iff.1 h1, h2, a, b, hab, (e a hab.mem.1).1 ha, fun h => hb ((e b hab.mem.2).2 h), ha',
    hb', fun x hxt h1 h2 => (e x hxt).symm.trans (hx x hxt h1 h2)⟩

theorem W.congr_left {B : ℕ} {t : RT V} {m : ℕ} {S S' S₁ : Finset V} (h : W B t m S S')
    (e : Eqv t S S₁) : W B t m S₁ S' := by
  cases h with
  | nil h1 h2 => exact W.nil (e.ok_iff.1 h1) (e.symm.trans h2)
  | step h1 h2 => exact W.step (h1.congr_left e) h2

theorem W.congr_right {B : ℕ} {t : RT V} {m : ℕ} {S S' S₁ : Finset V} (h : W B t m S S')
    (e : Eqv t S' S₁) : W B t m S S₁ := by
  induction h with
  | nil h1 h2 => exact W.nil h1 (h2.trans e)
  | step h1 _ ih => exact W.step h1 (ih e)

theorem W.ok_left {B : ℕ} {t : RT V} {m : ℕ} {S S' : Finset V} (h : W B t m S S') : ok B S t := by
  cases h with
  | nil h1 _ => exact h1
  | step h1 _ => exact h1.1

theorem W.ok_right {B : ℕ} {t : RT V} {m : ℕ} {S S' : Finset V} (h : W B t m S S') : ok B S' t := by
  induction h with
  | nil h1 h2 => exact h2.ok_iff.1 h1
  | step _ _ ih => exact ih

theorem W.mono {B : ℕ} {t : RT V} {m n : ℕ} {S S' : Finset V} (h : W B t m S S') (hmn : m ≤ n) :
    W B t n S S' := by
  induction h generalizing n with
  | nil h1 h2 => exact W.nil h1 h2
  | step h1 _ ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact W.step h1 (ih (by omega))

theorem W.trans {B : ℕ} {t : RT V} {m n : ℕ} {S S' S'' : Finset V} (h : W B t m S S')
    (h' : W B t n S' S'') : W B t (m + n) S S'' := by
  induction h with
  | nil h1 h2 => exact (h'.congr_left h2.symm).mono (by omega)
  | @step m S S' S₂ h1 _ ih =>
    have := W.step h1 (ih h')
    exact this.mono (by omega)

theorem W.one {B : ℕ} {t : RT V} {S S' : Finset V} (h : Step B t S S') : W B t 1 S S' :=
  W.step h (W.nil h.2.1 (Eqv.refl _ _))

theorem W.symm {B : ℕ} {t : RT V} {m : ℕ} {S S' : Finset V} (h : W B t m S S') : W B t m S' S := by
  induction h with
  | nil h1 h2 => exact W.nil (h2.ok_iff.1 h1) h2.symm
  | step h1 _ ih => exact ih.trans (W.one h1.symm)

/-- The three kinds of slides of `node v L`. -/
theorem step_cases {B : ℕ} {v : V} {L : List (RT V)} {S S' : Finset V} (hg : Good (node v L))
    (h : Step B (node v L) S S') :
    (∃ c ∈ L, Step B c S S' ∧ (v ∈ S ↔ v ∈ S') ∧ ∀ c' ∈ L, c' ≠ c → Eqv c' S S') ∨
    (∃ c ∈ L, v ∈ S ∧ c.root ∉ S ∧ v ∉ S' ∧ c.root ∈ S' ∧ (∀ c' ∈ L, c' ≠ c → Eqv c' S S') ∧
      ∀ x ∈ c.verts, x ≠ c.root → (x ∈ S ↔ x ∈ S')) ∨
    (∃ c ∈ L, v ∈ S' ∧ c.root ∉ S' ∧ v ∉ S ∧ c.root ∈ S ∧ (∀ c' ∈ L, c' ≠ c → Eqv c' S S') ∧
      ∀ x ∈ c.verts, x ≠ c.root → (x ∈ S ↔ x ∈ S')) := by
  obtain ⟨h1, h2, a, b, hab, ha, hb, ha', hb', hx⟩ := h
  have key : ∀ c ∈ L, ∀ x ∈ c.verts, x ≠ a → x ≠ b → (x ∈ S ↔ x ∈ S') := fun c hc x hxc =>
    hx x (mem_verts_node.2 (Or.inr ⟨c, hc, hxc⟩))
  rcases adj_node.1 hab with ⟨rfl, c, hc, rfl⟩ | ⟨rfl, c, hc, rfl⟩ | ⟨c, hc, h⟩
  · refine Or.inr (Or.inl ⟨c, hc, ha, hb, ha', hb', ?_, ?_⟩)
    · intro c' hc' hne x hxc
      refine key c' hc' x hxc (hg.ne hc' hxc) ?_
      rintro rfl
      exact hne (hg.eq_of_mem hc' hc hxc (root_mem c))
    · intro x hxc hn
      exact key c hc x hxc (hg.ne hc hxc) hn
  · refine Or.inr (Or.inr ⟨c, hc, hb', ha', hb, ha, ?_, ?_⟩)
    · intro c' hc' hne x hxc
      refine key c' hc' x hxc ?_ (hg.ne hc' hxc)
      rintro rfl
      exact hne (hg.eq_of_mem hc' hc hxc (root_mem c))
    · intro x hxc hn
      exact key c hc x hxc hn (hg.ne hc hxc)
  · refine Or.inl ⟨c, hc, ⟨(ok_node.1 h1).1 c hc, (ok_node.1 h2).1 c hc, a, b, h, ha, hb, ha', hb',
      key c hc⟩, ?_, ?_⟩
    · exact hx v (mem_verts_node.2 (Or.inl rfl)) (hg.ne hc h.mem.1).symm (hg.ne hc h.mem.2).symm
    · intro c' hc' hne x hxc
      refine key c' hc' x hxc ?_ ?_
      · rintro rfl
        exact hne (hg.eq_of_mem hc' hc hxc h.mem.1)
      · rintro rfl
        exact hne (hg.eq_of_mem hc' hc hxc h.mem.2)

/-- restrict a set to agree with `S'` on `t` and with `S` elsewhere -/
def patch [DecidableEq V] (t : RT V) (S S' : Finset V) : Finset V :=
  S.filter (fun x => x ∉ t.verts) ∪ S'.filter (fun x => x ∈ t.verts)

theorem mem_patch_of_mem [DecidableEq V] {t : RT V} {S S' : Finset V} {x : V} (h : x ∈ t.verts) :
    x ∈ patch t S S' ↔ x ∈ S' := by simp [patch, h]

theorem mem_patch_of_notMem [DecidableEq V] {t : RT V} {S S' : Finset V} {x : V}
    (h : x ∉ t.verts) : x ∈ patch t S S' ↔ x ∈ S := by simp [patch, h]

/-- With the root occupied, slides inside a child are slides of the tree. -/
theorem W.lift [DecidableEq V] {B : ℕ} {v : V} {L : List (RT V)} (hg : Good (node v L)) {c : RT V}
    (hc : c ∈ L) {m : ℕ} {S S' : Finset V} (h : W B c m S S') :
    ∀ (R : Finset V), Eqv c R S → v ∈ R → (∀ c' ∈ L, ok B R c') →
      W B (node v L) m R (patch c R S') := by
  have hpv : ∀ R S : Finset V, v ∈ R → v ∈ patch c R S := fun R S hv =>
    (mem_patch_of_notMem (hg.notMem hc)).2 hv
  have hpo : ∀ R S : Finset V, ∀ c' ∈ L, c' ≠ c → Eqv c' R (patch c R S) := by
    intro R S c' hc' hne x hx
    rw [mem_patch_of_notMem]
    intro hxc
    exact hne (hg.eq_of_mem hc' hc hx hxc)
  induction h with
  | nil h1 h2 =>
    intro R hR hv hok
    refine W.nil (ok_node.2 ⟨hok, Or.inl hv⟩) (eqv_node.2 ⟨?_, ?_⟩)
    · exact ⟨fun _ => hpv R _ hv, fun _ => hv⟩
    · intro c' hc'
      by_cases hcc : c' = c
      · subst hcc
        intro x hx
        rw [mem_patch_of_mem hx]
        exact (hR.trans h2) x hx
      · exact hpo R _ c' hc' hcc
  | @step m S₁ S₂ S₃ h1 _ ih =>
    intro R hR hv hok
    have e2 : Eqv c (patch c R S₂) S₂ := fun x hx => mem_patch_of_mem hx
    have hok2 : ∀ c' ∈ L, ok B (patch c R S₂) c' := by
      intro c' hc'
      by_cases hcc : c' = c
      · subst hcc
        exact e2.ok_iff.2 h1.2.1
      · exact (hpo R _ c' hc' hcc).ok_iff.1 (hok c' hc')
    have h3 := ih (patch c R S₂) e2 (hpv R S₂ hv) hok2
    have he : Eqv (node v L) (patch c (patch c R S₂) S₃) (patch c R S₃) := by
      intro x _
      by_cases hx : x ∈ c.verts
      · rw [mem_patch_of_mem hx, mem_patch_of_mem hx]
      · rw [mem_patch_of_notMem hx, mem_patch_of_notMem hx, mem_patch_of_notMem hx]
    refine W.step ⟨ok_node.2 ⟨hok, Or.inl hv⟩, ok_node.2 ⟨hok2, Or.inl (hpv R S₂ hv)⟩, ?_⟩
      (h3.congr_right he)
    obtain ⟨_, _, a, b, hab, ha, hb, ha', hb', hx⟩ := h1
    refine ⟨a, b, Adj.sub hc hab, (hR a hab.mem.1).2 ha, fun h => hb ((hR b hab.mem.2).1 h),
      fun h => ha' ((mem_patch_of_mem hab.mem.1).1 h), (mem_patch_of_mem hab.mem.2).2 hb', ?_⟩
    intro x _ hxa hxb
    by_cases hxc : x ∈ c.verts
    · rw [mem_patch_of_mem hxc]
      exact (hR x hxc).trans (hx x hxc hxa hxb)
    · rw [mem_patch_of_notMem hxc]

end RT

end TreeSlides
