import TreeSlides.Reroot

/-!
# The cubic bound for rooted trees
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.openClassical false

noncomputable section

namespace TreeSlides

open Classical

namespace RT

variable {V : Type} {B : ℕ}

/-- a path from a vertex to the root, with the other children on it -/
abbrev Ctx (V : Type) : Type := List (V × List (RT V) × List (RT V))

/-- the part above, as a list of children -/
def upl : Ctx V → List (RT V)
  | [] => []
  | (w, R₁, R₂) :: X => [node w (upl X ++ (R₁ ++ R₂))]

/-- the tree with its old root -/
def plug : Ctx V → RT V → RT V
  | [], c => c
  | (w, R₁, R₂) :: X, c => plug X (node w (R₁ ++ c :: R₂))

/-- the tree with the new root -/
def foc (X : Ctx V) : RT V → RT V
  | node v M => node v (upl X ++ M)

theorem perm_mid (X : Ctx V) (R₁ R₂ : List (RT V)) (c : RT V) :
    (upl X ++ (R₁ ++ c :: R₂)).Perm (c :: (upl X ++ (R₁ ++ R₂))) :=
  (List.perm_middle.append_left _).trans List.perm_middle

theorem same_foc : ∀ (X : Ctx V) (c : RT V), Good (plug X c) → Same B (plug X c) (foc X c) := by
  intro X
  induction X with
  | nil =>
    intro c _
    cases c
    exact Same.refl _
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    rintro ⟨v, M⟩ hg
    have h1 : Same B (plug X (node w (R₁ ++ node v M :: R₂)))
        (node w (upl X ++ (R₁ ++ node v M :: R₂))) := ih _ hg
    have h2 : Same B (node w (upl X ++ (R₁ ++ node v M :: R₂)))
        (node w (node v M :: (upl X ++ (R₁ ++ R₂)))) := same_perm (perm_mid X R₁ R₂ _)
    have hg2 := h2.good (h1.good hg)
    exact (h1.trans h2).trans (same_flip hg2)

theorem exists_ctx {x : V} (c : RT V) : ∀ X : Ctx V, x ∈ c.verts →
    ∃ Y d, d.root = x ∧ plug Y d = plug X c := by
  induction c using ind with
  | h v L ih =>
    intro X hx
    rcases mem_verts_node.1 hx with rfl | ⟨c, hc, hxc⟩
    · exact ⟨X, _, rfl, rfl⟩
    · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hc
      obtain ⟨Y, d, h1, h2⟩ := ih c hc ((v, L₁, L₂) :: X) hxc
      exact ⟨Y, d, h1, h2⟩

theorem verts_plug : ∀ X : Ctx V, ∃ l : List V, ∀ a, (plug X a).verts.Perm (a.verts ++ l) := by
  intro X
  induction X with
  | nil => exact ⟨[], fun a => by rw [List.append_nil]; exact List.Perm.refl _⟩
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    obtain ⟨l, hl⟩ := ih
    refine ⟨w :: ((R₁ ++ R₂).flatMap verts ++ l), fun a => (hl _).trans ?_⟩
    rw [verts_node, List.perm_iff_count]
    intro y
    simp only [List.flatMap_append, List.flatMap_cons, List.count_cons, List.count_append]
    omega

theorem size_le_plug (X : Ctx V) (c : RT V) : size c ≤ size (plug X c) := by
  obtain ⟨l, hl⟩ := verts_plug X
  have := (hl c).length_eq
  rw [List.length_append] at this
  unfold size; omega

theorem good_remove {X : Ctx V} {w : V} {R₁ R₂ : List (RT V)} {c : RT V}
    (h : Good (plug X (node w (R₁ ++ c :: R₂)))) : Good (plug X (node w (R₁ ++ R₂))) := by
  obtain ⟨l, hl⟩ := verts_plug X
  unfold Good at h ⊢
  rw [(hl _).nodup_iff] at h ⊢
  refine h.sublist (List.Sublist.append_right ?_ l)
  rw [verts_node, verts_node]
  refine List.Sublist.cons_cons _ ?_
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons]
  exact List.Sublist.append_left (List.sublist_append_right _ _) _

/-- labels decrease downwards -/
inductive Dec [LinearOrder V] : RT V → Prop
  | mk {v : V} {L : List (RT V)} : (∀ c ∈ L, Dec c) → (∀ c ∈ L, c.root < v) → Dec (node v L)

theorem dec_node [LinearOrder V] {v : V} {L : List (RT V)} :
    Dec (node v L) ↔ (∀ c ∈ L, Dec c) ∧ ∀ c ∈ L, c.root < v :=
  ⟨fun h => by cases h with | mk h1 h2 => exact ⟨h1, h2⟩, fun h => Dec.mk h.1 h.2⟩

theorem dec_of_pairwise [LinearOrder V] (t : RT V) :
    t.verts.Pairwise (fun a b => b < a) → Dec t := by
  induction t using ind with
  | h v L ih =>
    intro h
    rw [verts_node, List.pairwise_cons] at h
    refine Dec.mk (fun c hc => ih c hc (h.2.sublist ?_)) fun c hc =>
      h.1 _ (List.mem_flatMap.2 ⟨c, hc, root_mem c⟩)
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem hc)

theorem dec_plug [LinearOrder V] : ∀ (X : Ctx V) (c : RT V), Dec (plug X c) →
    Dec c ∧ ∀ u ∈ upl X, c.root < u.root := by
  intro X
  induction X with
  | nil => intro c h; exact ⟨h, by simp [upl]⟩
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    intro c h
    have h1 := dec_node.1 (ih _ h).1
    refine ⟨h1.1 c (by simp), fun u hu => ?_⟩
    simp only [upl, List.mem_singleton] at hu
    subst hu
    exact h1.2 c (by simp)

theorem dec_plug_congr [LinearOrder V] : ∀ (X : Ctx V) (a b : RT V), Dec (plug X a) → Dec b →
    b.root = a.root → Dec (plug X b) := by
  intro X
  induction X with
  | nil => intro a b _ h _; exact h
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    intro a b h hb hr
    refine ih _ _ h ?_ rfl
    have h1 := dec_node.1 (dec_plug X _ h).1
    refine Dec.mk (fun c hc => ?_) fun c hc => ?_
    · rcases List.mem_append.1 hc with h | h
      · exact h1.1 c (by simp [h])
      · rcases List.mem_cons.1 h with rfl | h
        · exact hb
        · exact h1.1 c (by simp [h])
    · rcases List.mem_append.1 hc with h | h
      · exact h1.2 c (by simp [h])
      · rcases List.mem_cons.1 h with rfl | h
        · rw [hr]; exact h1.2 a (by simp)
        · exact h1.2 c (by simp [h])

theorem exists_order [Finite V] {t : RT V} (hg : Good t) : ∃ i : LinearOrder V, @Dec V i t := by
  have := Fintype.ofFinite V
  let f : V → ℕ ×ₗ Fin (Fintype.card V) := fun x =>
    toLex (t.verts.length - t.verts.idxOf x, Fintype.equivFin V x)
  have hf : Function.Injective f := by
    intro x y h
    have h1 : (ofLex (f x)).2 = (ofLex (f y)).2 := by rw [h]
    exact (Fintype.equivFin V).injective h1
  have key : ∀ (a : ℕ) (ha : a < t.verts.length), t.verts.idxOf t.verts[a] = a :=
    fun a ha => List.Nodup.idxOf_getElem hg a ha
  let i : LinearOrder V := LinearOrder.lift' f hf
  refine ⟨i, dec_of_pairwise t ?_⟩
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  change f t.verts[b] < f t.verts[a]
  rw [Prod.Lex.toLex_lt_toLex]
  left
  simp only [key]
  omega

theorem chg_le [LinearOrder V] {v : V} {X : Ctx V} {R₁ R₂ : List (RT V)}
    (h : ∀ u ∈ upl X, v < u.root) :
    chg B v (upl X ++ (R₁ ++ R₂)) ≤ 1 + 2 * ((R₁.map size).sum + (R₂.map size).sum) := by
  have hl : (upl X).length ≤ 1 := by
    cases X with
    | nil => simp [upl]
    | cons e X => simp [upl]
  have h0 : ((upl X).map fun x => if x.root < v then cap B x else 0).sum = 0 := by
    rw [List.sum_eq_zero]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [if_neg (lt_asymm (h x hx))]
  have h1 : ∀ R : List (RT V), (R.map fun x => if x.root < v then cap B x else 0).sum + R.length ≤
      2 * (R.map size).sum := by
    intro R
    induction R with
    | nil => simp
    | cons c R ih =>
      have h2 := size_pos c
      have h3 : (if c.root < v then cap B c else 0) ≤ size c := by
        split
        · exact Nat.sub_le _ _
        · exact Nat.zero_le _
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have h2 := h1 R₁
  have h3 := h1 R₂
  unfold chg
  simp only [List.map_append, List.sum_append, List.length_append]
  omega

/-- The root of the packing moves upwards. -/
theorem up [LinearOrder V] : ∀ (X : Ctx V) (c : RT V), Good (plug X c) → Dec (plug X c) →
    ∀ (S : Finset V) (n : ℕ), NR B (foc X c) S → n = cnt S (foc X c) → Kan B (foc X c) n S →
    ∃ S', W B (plug X c) (2 * (size (plug X c) - size c) * (size (plug X c) + 1)) S S' ∧
      Kan B (plug X c) n S' := by
  intro X
  induction X with
  | nil =>
    rintro ⟨v, M⟩ _ _ S n hN _ hk
    exact ⟨S, (W.nil hN.1 (Eqv.refl _ _)).mono (Nat.zero_le _), hk⟩
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    rintro ⟨v, M⟩ hg hd S n hN hn hk
    set p := node w (R₁ ++ node v M :: R₂) with hp
    have hs := same_foc (B := B) ((w, R₁, R₂) :: X) (node v M) hg
    have hgf : Good (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) := hs.good hg
    obtain ⟨hdc, hup⟩ := dec_plug ((w, R₁, R₂) :: X) (node v M) hd
    have hdX := dec_plug X p hd
    have hvw : v < w := hup (node w (upl X ++ (R₁ ++ R₂))) (by simp [upl])
    have hupX : ∀ u ∈ upl X, v < u.root := fun u hu => hvw.trans (hdX.2 u hu)
    have hszf : size (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) = size (plug X p) := hs.size.symm
    obtain ⟨S₁, hW₁, hk₁⟩ := reroot hgf hN hn hk (D := chg B v (upl X ++ (R₁ ++ R₂)))
      (Or.inr ⟨le_rfl, fun c hc => ((dec_node.1 hdc).2 c hc).trans hvw⟩)
    have hgr := (same_flip (B := B) hgf).good hgf
    have hperm := (perm_mid X R₁ R₂ (node v M)).symm
    have hk₂ : Kan B (foc X p) n S₁ := kan_perm hgr.inj hperm hk₁
    have hsf : Same B (plug X p) (foc X p) := same_foc X p hg
    have hsb : Same B (node v (node w (upl X ++ (R₁ ++ R₂)) :: M)) (foc X p) := hs.symm.trans hsf
    have hN₁ : NR B (foc X p) S₁ := hsb.NR (hN.of_W hW₁)
    have hn₁ : n = cnt S₁ (foc X p) := by
      rw [← hsb.cnt, ← hW₁.cnt_eq hgf]; exact hn
    obtain ⟨S₂, hW₂, hk₃⟩ := ih p hg hd S₁ n hN₁ hn₁ hk₂
    refine ⟨S₂, ((hs.symm.W hW₁).trans hW₂).mono ?_, hk₃⟩
    have hpl : plug ((w, R₁, R₂) :: X) (node v M) = plug X p := rfl
    rw [hszf, hpl, ← add_mul]
    refine Nat.mul_le_mul_right _ ?_
    have h1 := chg_le (B := B) (R₁ := R₁) (R₂ := R₂) hupX
    have h2 := size_le_plug X p
    have h3 : size p = 1 + ((R₁.map size).sum + (size (node v M) + (R₂.map size).sum)) := by
      rw [hp, size_node]; simp
    omega

/-- The root of the packing moves downwards. -/
theorem moveDown [LinearOrder V] : ∀ (X : Ctx V) (c : RT V), Good (plug X c) →
    ∀ (S : Finset V) (n : ℕ), NR B (plug X c) S → n = cnt S (plug X c) → Kan B (plug X c) n S →
    ∃ m S', W B (plug X c) m S S' ∧ Kan B (foc X c) n S' := by
  intro X
  induction X with
  | nil =>
    rintro ⟨v, M⟩ _ S n hN _ hk
    exact ⟨0, S, W.nil hN.1 (Eqv.refl _ _), hk⟩
  | cons e X ih =>
    obtain ⟨w, R₁, R₂⟩ := e
    rintro ⟨v, M⟩ hg S n hN hn hk
    set p := node w (R₁ ++ node v M :: R₂) with hp
    obtain ⟨m, S₁, hW₁, hk₁⟩ := ih p hg S n hN hn hk
    have hsf : Same B (plug X p) (foc X p) := same_foc X p hg
    have hgf : Good (node w (upl X ++ (R₁ ++ node v M :: R₂))) := hsf.good hg
    have hperm := perm_mid X R₁ R₂ (node v M)
    have hk₂ : Kan B (node w (node v M :: (upl X ++ (R₁ ++ R₂)))) n S₁ :=
      kan_perm hgf.inj hperm hk₁
    have hs2 : Same B (plug X p) (node w (node v M :: (upl X ++ (R₁ ++ R₂)))) :=
      hsf.trans (same_perm hperm)
    obtain ⟨S₂, hW₂, hk₃⟩ := reroot (hs2.good hg) (hs2.NR (hN.of_W hW₁))
      (hn.trans ((hW₁.cnt_eq hg).trans (hs2.cnt S₁))) hk₂ (Or.inl le_rfl)
    exact ⟨_, S₂, hW₁.trans (hs2.symm.W hW₂), hk₃⟩

/-- The root of the packing moves downwards, with the bound. -/
theorem moveDown' [LinearOrder V] (X : Ctx V) (c : RT V) (hg : Good (plug X c)) (hd : Dec (plug X c))
    (S : Finset V) (n : ℕ) (hN : NR B (plug X c) S) (hn : n = cnt S (plug X c))
    (hk : Kan B (plug X c) n S) :
    ∃ S', W B (plug X c) (2 * size (plug X c) * (size (plug X c) + 1)) S S' ∧
      Kan B (foc X c) n S' := by
  obtain ⟨m, S₁, hW₁, hk₁⟩ := moveDown X c hg S n hN hn hk
  have hs := same_foc (B := B) X c hg
  obtain ⟨S₂, hW₂, hk₂⟩ := up X c hg hd S₁ n (hs.NR (hN.of_W hW₁))
    (hn.trans ((hW₁.cnt_eq hg).trans (hs.cnt S₁))) hk₁
  refine ⟨S₁, (hW₂.symm.congr_left (hk₂.unique hk)).mono ?_, hk₁⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- slides that keep `F` occupied -/
def FW (B : ℕ) (t : RT V) (F : Finset V) : Finset V → Finset V → Prop :=
  Relation.ReflTransGen (fun S S' => Step B t S S' ∧ F ⊆ S ∧ F ⊆ S')

theorem FW.mono {t : RT V} {F F' : Finset V} (h : F' ⊆ F) {S S' : Finset V} (hW : FW B t F S S') :
    FW B t F' S S' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h.trans h2, h.trans h3⟩) _ _ hW

/-- the first vertex of `F` that is vacated -/
theorem first_exit {t : RT V} {F : Finset V} (hF : ∀ x ∈ F, x ∈ t.verts) {m : ℕ} {S S' : Finset V}
    (hW : W B t m S S') (hS : F ⊆ S) {x : V} (hx : x ∈ F) (hx' : x ∉ S') :
    ∃ r ∈ F, ∃ S₂, FW B t (F.erase r) S S₂ ∧ r ∉ S₂ := by
  induction hW with
  | nil _ h2 => exact absurd ((h2 x (hF x hx)).1 (hS hx)) hx'
  | @step m S S₁ S₂ h1 _ ih =>
    by_cases hF1 : F ⊆ S₁
    · obtain ⟨r, hr, S₃, h3, h4⟩ := ih hF1 hx'
      exact ⟨r, hr, S₃, Relation.ReflTransGen.head
        ⟨h1, (Finset.erase_subset _ _).trans hS, (Finset.erase_subset _ _).trans hF1⟩ h3, h4⟩
    · obtain ⟨r, hr, hr1⟩ := Finset.not_subset.1 hF1
      refine ⟨r, hr, S₁, Relation.ReflTransGen.single
        ⟨h1, (Finset.erase_subset _ _).trans hS, ?_⟩, hr1⟩
      obtain ⟨_, _, a, b, hab, ha, hb, ha', hb', hxx⟩ := h1
      have hra : r = a := by
        by_contra hne
        have hrb : r ≠ b := fun e => hb (e ▸ hS hr)
        exact hr1 ((hxx r (hF r hr) hne hrb).1 (hS hr))
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_erase.1 hy
      have hya : y ≠ a := fun e => hy1 (e.trans hra.symm)
      by_cases hyb : y = b
      · rw [hyb]; exact hb'
      · exact (hxx y (hF y hy2) hya hyb).1 (hS hy2)

/-- If every vertex outside a set `F` of occupied vertices can be vacated with `F` kept occupied,
then some occupied vertex `r` can be kept occupied while each other vertex is vacated. -/
theorem exists_last {t : RT V} {S : Finset V} (hN : NR B t S) : ∀ (n : ℕ) (F : Finset V),
    F.card = n + 1 → F ⊆ S → (∀ x ∈ F, x ∈ t.verts) →
    (∀ x ∈ t.verts, x ∉ F → ∃ S', FW B t F S S' ∧ x ∉ S') →
    ∃ r ∈ S, r ∈ t.verts ∧ ∀ x ∈ t.verts, x ≠ r → ∃ S', FW B t {r} S S' ∧ x ∉ S' := by
  intro n
  induction n with
  | zero =>
    intro F hc hS hF hx
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 hc
    exact ⟨r, hS (by simp), hF r (by simp), fun x hxt hne => hx x hxt (by simpa using hne)⟩
  | succ n ih =>
    intro F hc hS hF hx
    obtain ⟨y, hy⟩ : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, S', hW, hyS'⟩ := hN.2 y (hF y hy)
    obtain ⟨r, hr, S₂, h3, h4⟩ := first_exit hF hW hS hy hyS'
    refine ih (F.erase r) (by rw [Finset.card_erase_of_mem hr]; omega)
      ((Finset.erase_subset _ _).trans hS) (fun x hx => hF x (Finset.mem_of_mem_erase hx)) ?_
    intro x hxt hxF
    by_cases hxr : x = r
    · exact ⟨S₂, h3, hxr ▸ h4⟩
    · obtain ⟨S₃, h5, h6⟩ := hx x hxt (fun h => hxF (Finset.mem_erase.2 ⟨hxr, h⟩))
      exact ⟨S₃, h5.mono (Finset.erase_subset _ _), h6⟩

theorem FW.kid {v : V} {L : List (RT V)} (hg : Good (node v L)) {S S' : Finset V}
    (h : FW B (node v L) {v} S S') (hok : ok B S (node v L)) {c : RT V} (hc : c ∈ L) :
    ∃ m, W B c m S S' := by
  induction h with
  | refl => exact ⟨0, W.nil ((ok_node.1 hok).1 c hc) (Eqv.refl _ _)⟩
  | @tail S₁ S₂ _ h2 ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨hs, h3, h4⟩ := h2
    have hv1 : v ∈ S₁ := h3 (by simp)
    have hv2 : v ∈ S₂ := h4 (by simp)
    rcases step_cases hg hs with ⟨c₀, _, hs', _, ho⟩ | ⟨_, _, _, _, hn, _⟩ | ⟨_, _, _, _, hn, _⟩
    · by_cases e : c = c₀
      · subst e; exact ⟨m + 1, hm.trans (W.one hs')⟩
      · exact ⟨m, hm.congr_right (ho c hc e)⟩
    · exact absurd hv2 hn
    · exact absurd hv1 hn

/-- Independent slides in the children, with the root occupied. -/
theorem combine {v : V} {L : List (RT V)} (hg : Good (node v L)) {S : Finset V} (hv : v ∈ S)
    (hok : ok B S (node v L)) {P : RT V → Finset V → Prop}
    (hP : ∀ c S S', Eqv c S S' → P c S → P c S') {f : RT V → ℕ}
    (h : ∀ c ∈ L, ∃ S', W B c (f c) S S' ∧ P c S') :
    ∃ S', W B (node v L) (L.map f).sum S S' ∧ v ∈ S' ∧ ∀ c ∈ L, P c S' := by
  have key : ∀ L₀ : List (RT V), L₀.Nodup → L₀ ⊆ L →
      ∃ S', W B (node v L) (L₀.map f).sum S S' ∧ v ∈ S' ∧ (∀ c ∈ L₀, P c S') ∧
        ∀ c ∈ L, c ∉ L₀ → Eqv c S S' := by
    intro L₀
    induction L₀ with
    | nil =>
      intro _ _
      exact ⟨S, W.nil hok (Eqv.refl _ _), hv, by simp, fun c _ _ => Eqv.refl c S⟩
    | cons c₀ L₀ ih =>
      intro hn hs
      rw [List.nodup_cons] at hn
      have hs' : L₀ ⊆ L := fun x hx => hs (List.mem_cons_of_mem _ hx)
      have hc₀ : c₀ ∈ L := hs (by simp)
      obtain ⟨S₁, hW₁, hv₁, hP₁, hE₁⟩ := ih hn.2 hs'
      obtain ⟨S₂, hW₂, hP₂⟩ := h c₀ hc₀
      have hl := hW₂.lift hg hc₀ S₁ (hE₁ c₀ hc₀ hn.1).symm hv₁ (ok_node.1 hW₁.ok_right).1
      have hother : ∀ c ∈ L, c ≠ c₀ → Eqv c S₁ (patch c₀ S₁ S₂) := by
        intro c hc hne x hx
        rw [mem_patch_of_notMem]
        exact fun hx' => hne (hg.eq_of_mem hc hc₀ hx hx')
      refine ⟨patch c₀ S₁ S₂, (hW₁.trans hl).mono ?_,
        (mem_patch_of_notMem (hg.notMem hc₀)).2 hv₁, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons]; omega
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hP c S₂ _ (fun x hx => (mem_patch_of_mem hx).symm) hP₂
        · have hne : c ≠ c₀ := fun e => hn.1 (e ▸ hc)
          exact hP c S₁ _ (hother c (hs' hc) hne) (hP₁ c hc)
      · intro c hc hn'
        simp only [List.mem_cons, not_or] at hn'
        exact (hE₁ c hc hn'.2).trans (hother c hc hn'.1)
  obtain ⟨S', h1, h2, h3, _⟩ := key L hg.nodup (List.Subset.refl _)
  exact ⟨S', h1, h2, h3⟩

theorem sum_le_cub (l : List ℕ) : (l.map fun a => 9 * a ^ 3 + 2 * a * (a + 1)).sum ≤
    9 * l.sum ^ 3 + 2 * l.sum * (l.sum + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    generalize l.sum = q at *
    have e : 9 * (a + q) ^ 3 + 2 * (a + q) * (a + q + 1) = (9 * a ^ 3 + 2 * a * (a + 1)) +
        (9 * q ^ 3 + 2 * q * (q + 1)) + (27 * a ^ 2 * q + 27 * a * q ^ 2 + 4 * a * q) := by ring
    omega

theorem sum_le_cub' (l : List ℕ) : (l.map fun a => 18 * a ^ 3).sum ≤ 18 * l.sum ^ 3 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    generalize l.sum = q at *
    have e : 18 * (a + q) ^ 3 = 18 * a ^ 3 + 18 * q ^ 3 +
        (54 * a ^ 2 * q + 54 * a * q ^ 2) := by ring
    omega

section

variable [LinearOrder V]

theorem kan_empty {t : RT V} {S : Finset V} : fat B S t → (∀ x ∈ t.verts, x ∉ S) →
    need B t ≤ 0 → Kan B t 0 S := by
  induction t using ind with
  | h v L ih =>
    intro hf hS hn
    rw [fat_node] at hf
    rw [need_node] at hn
    rw [kan_node]
    refine ⟨?_, ?_⟩
    · have := hS v (mem_verts_node.2 (Or.inl rfl))
      simp [this]
    · rw [show 0 - 1 - (L.map (need B)).sum = 0 by omega]
      intro c hc
      have h0 : need B c = 0 := by
        have := List.single_le_sum (l := L.map (need B)) (by simp) _ (List.mem_map_of_mem hc)
        omega
      rw [gs_zero, h0]
      exact ih c hc (hf.1 c hc) (fun x hx => hS x (mem_verts_node.2 (Or.inr ⟨c, hc, hx⟩))) h0.le

/-- A state in which every vertex can be vacated reaches the canonical state with the same number of
tokens in at most `9 * size ^ 3` slides, when the labels decrease downwards. -/
theorem pack : ∀ (N : ℕ) (t : RT V), size t ≤ N → Good t → Dec t → ∀ S, NR B t S →
    ∃ S', W B t (9 * size t ^ 3) S S' ∧ Kan B t (cnt S t) S' := by
  intro N
  induction N with
  | zero => intro t ht; have := size_pos t; omega
  | succ N ih =>
    intro t ht hg hdec S hN
    by_cases hemp : ∀ x ∈ t.verts, x ∉ S
    · have hc : cnt S t = 0 := by
        unfold cnt; rw [List.countP_eq_zero]; intro x hx; simpa using hemp x hx
      have hf := hN.fat hg
      refine ⟨S, W.nil hN.1 (Eqv.refl _ _), ?_⟩
      rw [hc]
      exact kan_empty hf hemp (hc ▸ hf.need_le)
    · push Not at hemp
      obtain ⟨y, hy, hyS⟩ := hemp
      set F := t.verts.toFinset.filter (fun x => x ∈ S) with hFdef
      have hFpos : 0 < F.card := Finset.card_pos.2 ⟨y, by simp [hFdef, hy, hyS]⟩
      obtain ⟨r, hrS, hrt, hr⟩ := exists_last hN (F.card - 1) F (by omega)
        (fun x hx => (Finset.mem_filter.1 hx).2)
        (fun x hx => List.mem_toFinset.1 (Finset.mem_filter.1 hx).1)
        (fun x hx hxF => ⟨S, Relation.ReflTransGen.refl, fun hxS => hxF (by simp [hFdef, hx, hxS])⟩)
      obtain ⟨X, d, hroot, hplug⟩ := exists_ctx (x := r) t [] hrt
      have hplug : plug X d = t := hplug
      obtain ⟨v, M⟩ := d
      rw [root_node] at hroot
      subst hroot
      subst hplug
      have hsame : Same B (plug X (node v M)) (node v (upl X ++ M)) := same_foc X (node v M) hg
      set L := upl X ++ M with hL
      have hg' := hsame.good hg
      have hN' := hsame.NR hN
      have hsz := size_node v L
      have hkid : ∀ c ∈ L, NR B c S := by
        intro c hc
        refine ⟨(ok_node.1 hN'.1).1 c hc, fun x hx => ?_⟩
        obtain ⟨S', h1, h2⟩ := hr x (hsame.perm.mem_iff.2 (mem_verts_node.2 (Or.inr ⟨c, hc, hx⟩)))
          (hg'.ne hc hx)
        have h3 : FW B (node v L) {v} S S' :=
          Relation.ReflTransGen.mono (fun _ _ ⟨a1, a2, a3⟩ => ⟨hsame.step a1, a2, a3⟩) _ _ h1
        obtain ⟨m, hm⟩ := h3.kid hg' hN'.1 hc
        exact ⟨m, S', hm, h2⟩
      have hpart : ∀ c ∈ L, ∃ S', W B c (9 * size c ^ 3 + 2 * size c * (size c + 1)) S S' ∧
          Kan B c (cnt S c) S' := by
        intro c hc
        have hlt := size_lt_of_mem (v := v) hc
        have hss := hsame.size
        rcases List.mem_append.1 hc with hcX | hcM
        · -- the upper component
          cases X with
          | nil => simp [upl] at hcX
          | cons e X =>
            obtain ⟨w, R₁, R₂⟩ := e
            simp only [upl, List.mem_singleton] at hcX
            have hgU : Good (plug X (node w (R₁ ++ R₂))) := good_remove hg
            have hdp := dec_node.1 (dec_plug X _ hdec).1
            have hdU : Dec (plug X (node w (R₁ ++ R₂))) := by
              refine dec_plug_congr X _ _ hdec (Dec.mk (fun x hx => hdp.1 x ?_)
                fun x hx => hdp.2 x ?_) rfl
              · rcases List.mem_append.1 hx with h | h <;> simp [h]
              · rcases List.mem_append.1 hx with h | h <;> simp [h]
            have hsU : Same B (plug X (node w (R₁ ++ R₂))) c := by
              rw [hcX]; exact same_foc X _ hgU
            have hNU := hsU.symm.NR (hkid c hc)
            have hszU := hsU.size
            obtain ⟨S₁, hW₁, hk₁⟩ := ih _ (by omega) hgU hdU S hNU
            have hn : cnt S (plug X (node w (R₁ ++ R₂))) = cnt S₁ (plug X (node w (R₁ ++ R₂))) :=
              hW₁.cnt_eq hgU
            obtain ⟨S₂, hW₂, hk₂⟩ := moveDown' X _ hgU hdU S₁ _ (hNU.of_W hW₁) hn hk₁
            refine ⟨S₂, hsU.W ((hW₁.trans hW₂).mono (by rw [hszU])), ?_⟩
            rw [← hsU.cnt, hcX]
            exact hk₂
        · have hdM := (dec_node.1 (dec_plug X _ hdec).1).1 c hcM
          obtain ⟨S₁, hW₁, hk₁⟩ := ih c (by omega) (hg'.kid hc) hdM S (hkid c hc)
          exact ⟨S₁, hW₁.mono (Nat.le_add_right _ _), hk₁⟩
      obtain ⟨S₁, hW₁, hv₁, hk₁⟩ := combine hg' hrS hN'.1 (P := fun c S' => Kan B c (cnt S c) S')
        (fun _ _ _ e h => h.congr e) hpart
      have hfat := (fat_node.1 (hN'.fat hg')).1
      have hcap : ∀ c ∈ L, (cnt S c - need B c) ≤ cap B c := fun c _ => by
        have := cnt_le S c
        unfold cap; omega
      have hs₁ : Sides B L (fun c => cnt S c - need B c) S₁ := by
        intro c hc
        have h1 := (hfat c hc).need_le
        rw [show need B c + (cnt S c - need B c) = cnt S c by omega]
        exact hk₁ c hc
      have hfree := (hN'.of_W hW₁).free hg' hv₁ (fun c hc => (hs₁.spec hg' hcap hc).2.1)
      obtain ⟨S₂, hW₂, hk₂⟩ := norm_cnt hg' hcap hs₁ hv₁ hfree
      rw [← hW₁.cnt_eq hg'] at hk₂
      obtain ⟨S₃, hW₃, hk₃⟩ := up X (node v M) hg hdec S₂ _ (hN'.of_W (hW₁.trans hW₂))
        ((hW₁.trans hW₂).cnt_eq hg') hk₂
      rw [← hsame.cnt] at hk₃
      refine ⟨S₃, ((hsame.symm.W (hW₁.trans hW₂)).trans hW₃).mono ?_, hk₃⟩
      have h1 := sum_le_cub (L.map size)
      rw [List.map_map] at h1
      have h2 : (L.map fun c => 9 * size c ^ 3 + 2 * size c * (size c + 1)).sum ≤
          9 * (L.map size).sum ^ 3 + 2 * (L.map size).sum * ((L.map size).sum + 1) := h1
      have h3 : 2 * (size (plug X (node v M)) - size (node v M)) *
          (size (plug X (node v M)) + 1) ≤
          2 * size (plug X (node v M)) * (size (plug X (node v M)) + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hsize := hsame.size
      rw [hsz] at hsize
      rw [hsize] at h3 ⊢
      rw [hsz]
      generalize (L.map size).sum = q at *
      have e1 : 9 * (1 + q) ^ 3 = 9 * q ^ 3 + 27 * q ^ 2 + 27 * q + 9 := by ring
      have e2 : 9 * q ^ 3 + 2 * q * (q + 1) + (1 + q) ^ 2 + 2 * (1 + q) * (1 + q + 1) =
          9 * q ^ 3 + 5 * q ^ 2 + 10 * q + 5 := by ring
      have e3 : 5 * q ^ 2 ≤ 27 * q ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      omega

end

/-- any vertex can be made the root -/
theorem exists_root (B : ℕ) {t : RT V} (hg : Good t) {x : V} (hx : x ∈ t.verts) :
    ∃ t', t'.root = x ∧ Same B t t' := by
  obtain ⟨X, d, h1, h2⟩ := exists_ctx (x := x) t [] hx
  have h2 : plug X d = t := h2
  subst h2
  refine ⟨foc X d, ?_, same_foc X d hg⟩
  cases d; exact h1

/-- Two states joined by slides are joined by at most `18 * size ^ 3` slides. -/
theorem bound [Finite V] : ∀ (N : ℕ) (t : RT V), size t ≤ N → Good t → ∀ (m : ℕ) (X Y : Finset V),
    W B t m X Y → W B t (18 * size t ^ 3) X Y := by
  intro N
  induction N with
  | zero => intro t ht; have := size_pos t; omega
  | succ N ih =>
    intro t ht hg m X Y hXY
    by_cases hN : NR B t X
    · obtain ⟨inst, hdec⟩ := exists_order hg
      obtain ⟨S₁, hW₁, hk₁⟩ := pack (size t) t le_rfl hg hdec X hN
      obtain ⟨S₂, hW₂, hk₂⟩ := pack (size t) t le_rfl hg hdec Y (hN.of_W hXY)
      rw [← hXY.cnt_eq hg] at hk₂
      exact ((hW₁.congr_right (hk₁.unique hk₂)).trans hW₂.symm).mono (by omega)
    · unfold NR at hN
      push Not at hN
      obtain ⟨x, hx, hxX⟩ := hN hXY.ok_left
      obtain ⟨t', hroot, hsame⟩ := exists_root B hg hx
      have hg' := hsame.good hg
      obtain ⟨v, L⟩ := t'
      rw [root_node] at hroot
      subst hroot
      have hXY' := hsame.W hXY
      have hin : ∀ m S', W B (node v L) m X S' → v ∈ S' := fun m S' h => hxX m S' (hsame.symm.W h)
      have hkid : ∀ (m : ℕ) (S S' : Finset V), W B (node v L) m S S' →
          (∀ n S', W B (node v L) n S S' → v ∈ S') → ∀ c ∈ L, W B c m S S' := by
        intro m S S' h
        induction h with
        | nil h1 h2 =>
          intro _ c hc
          exact W.nil ((ok_node.1 h1).1 c hc) ((eqv_node.1 h2).2 c hc)
        | @step m S S₁ S₂ h1 _ ih =>
          intro hall c hc
          have hv1 : v ∈ S := hall 0 S (W.nil h1.1 (Eqv.refl _ _))
          have hv2 : v ∈ S₁ := hall 1 S₁ (W.one h1)
          have h3 := ih (fun n S' h => hall (n + 1) S' (W.step h1 h)) c hc
          rcases step_cases hg' h1 with ⟨c₀, _, hs', _, ho⟩ | ⟨_, _, _, _, hn, _⟩ |
            ⟨_, _, _, _, hn, _⟩
          · by_cases e : c = c₀
            · subst e; exact W.step hs' h3
            · exact (h3.congr_left (ho c hc e).symm).mono (by omega)
          · exact absurd hv2 hn
          · exact absurd hv1 hn
      obtain ⟨S₁, hW₁, hv₁, hE⟩ := combine hg' (hin 0 X (W.nil hXY'.ok_left (Eqv.refl _ _)))
        hXY'.ok_left (P := fun c S' => Eqv c Y S') (fun _ _ _ e h => Eqv.trans h e)
        (f := fun c => 18 * size c ^ 3) (fun c hc => by
          have := size_lt_of_mem (v := v) hc
          have := hsame.size
          exact ⟨Y, ih c (by omega) (hg'.kid hc) m X Y (hkid m X Y hXY' hin c hc), Eqv.refl _ _⟩)
      have hE' : Eqv (node v L) S₁ Y := eqv_node.2
        ⟨⟨fun _ => hin m Y hXY', fun _ => hv₁⟩, fun c hc => (hE c hc).symm⟩
      refine hsame.symm.W ((hW₁.congr_right hE').mono ?_)
      have h1 := sum_le_cub' (L.map size)
      rw [List.map_map] at h1
      have h2 : (L.map fun c => 18 * size c ^ 3).sum ≤ 18 * (L.map size).sum ^ 3 := h1
      rw [hsame.size, size_node]
      refine h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))

end RT

end TreeSlides
