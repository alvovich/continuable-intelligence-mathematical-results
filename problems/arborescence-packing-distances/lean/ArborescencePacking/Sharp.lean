import ArborescencePacking.General

/-!
# The bound is attained for every `k`

For `1 ≤ q ≤ k` a digraph with a pair at difference `q` and distance `2 q - 1`. Gluing at the root
gives distance `2 p - ⌈p / k⌉` for every `p`, which is the upper bound.
-/

set_option autoImplicit false

namespace ArborescencePacking

open Finset

namespace Sharp

/-- Vertices: `x i` sends to `v i` and `v (i + 1)`; `w` is the centre; `r` is the root. -/
inductive SV (ι : Type) : Type
  | x (i : ι) | v (i : ι) | w | r
  deriving DecidableEq, Fintype

/-- Arcs into `x i`, `v i`, `w` with a tree label, and the inserted arcs `f i`. -/
inductive SA (ι κ : Type) : Type
  | x (i : ι) (j : ι ⊕ κ) | v (i : ι) (j : ι ⊕ κ) | w (j : ι ⊕ κ) | f (i : ι)
  deriving DecidableEq, Fintype

variable {q : ℕ} [NeZero q] {κ : Type} [DecidableEq κ] [Fintype κ]

/-- The digraph: `v i` is fed by `x (i - 1)` or by `x i`. -/
def D (q : ℕ) (κ : Type) [DecidableEq κ] : Multidigraph (SV (ZMod q)) (SA (ZMod q) κ) where
  tail
    | .x i j => if j = .inl (i + 1) then .r else .w
    | .v i j => if j = .inl i then .x (i - 1) else .w
    | .w (.inl i) => .v i
    | .w (.inr _) => .r
    | .f i => .x i
  head
    | .x i _ => .x i
    | .v i _ => .v i
    | .w _ => .w
    | .f i => .v i

/-- The trees of the first state. -/
def labS : SA (ZMod q) κ → Option (ZMod q ⊕ κ)
  | .x _ j => some j
  | .v _ j => some j
  | .w j => some j
  | .f _ => none

/-- The trees of the last state. -/
def labT : SA (ZMod q) κ → Option (ZMod q ⊕ κ)
  | .x i j => some (Equiv.swap (.inl i) (.inl (i + 1)) j)
  | .v i j => if j = .inl i then none else some j
  | .w j => some j
  | .f i => some (.inl i)

/-- The first state. -/
def S (q : ℕ) [NeZero q] (κ : Type) [DecidableEq κ] [Fintype κ] : Finset (SA (ZMod q) κ) :=
  univ.filter fun a => (labS a).isSome

/-- The last state. -/
def T (q : ℕ) [NeZero q] (κ : Type) [DecidableEq κ] [Fintype κ] : Finset (SA (ZMod q) κ) :=
  univ.filter fun a => (labT a).isSome

theorem mem_S (a : SA (ZMod q) κ) : a ∈ S q κ ↔ (labS a).isSome :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem mem_T (a : SA (ZMod q) κ) : a ∈ T q κ ↔ (labT a).isSome :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

/-- A state from a labelling of its arcs by trees. -/
theorem mem_of_labels {V A τ : Type*} [DecidableEq V] [DecidableEq A] [Fintype A] [DecidableEq τ]
    [Fintype τ] (E : Multidigraph V A) (r : V) (lab : A → Option τ)
    (h : ∀ j, E.IsArborescence r (univ.filter fun a => lab a = some j)) :
    (univ.filter fun a => (lab a).isSome) ∈ E.rootedFamily (Fintype.card τ) r := by
  let φ := Fintype.equivFin τ
  refine ⟨fun i => univ.filter fun a => lab a = some (φ.symm i), ?_, ?_, fun i => h _⟩
  · intro i j hij
    refine disjoint_left.mpr fun a ha ha' => hij ?_
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp ha').2
    rw [h1] at h2
    exact φ.symm.injective (Option.some.inj h2)
  · ext a
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, Option.isSome_iff_exists]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨j, hj⟩ => ⟨φ j, by rw [hj, Equiv.symm_apply_apply]⟩⟩

/-- Heights of the trees. -/
def height (y : ZMod q → ZMod q) (j : ZMod q ⊕ κ) : SV (ZMod q) → ℕ
  | .r => 0
  | .w => 3
  | .x i => match j with
    | .inl l => if i = y l then 1 else 4
    | .inr _ => 4
  | .v i => if j = .inl i then 2 else 4

theorem arb_of {lab : SA (ZMod q) κ → Option (ZMod q ⊕ κ)} (y : ZMod q → ZMod q)
    (hx : ∀ i j, ∃ a, lab a = some j ∧ (D q κ).head a = .x i ∧
      (∀ b, lab b = some j → (D q κ).head b = .x i → b = a) ∧
      height y j ((D q κ).tail a) < height y j (.x i))
    (hv : ∀ i j, ∃ a, lab a = some j ∧ (D q κ).head a = .v i ∧
      (∀ b, lab b = some j → (D q κ).head b = .v i → b = a) ∧
      height y j ((D q κ).tail a) < height y j (.v i))
    (hw : ∀ j, ∃ a, lab a = some j ∧ (D q κ).head a = .w ∧
      (∀ b, lab b = some j → (D q κ).head b = .w → b = a) ∧
      height y j ((D q κ).tail a) < height y j .w) (j : ZMod q ⊕ κ) :
    (D q κ).IsArborescence .r (univ.filter fun a => lab a = some j) := by
  have key : ∀ u : SV (ZMod q), u ≠ .r → ∃ a, lab a = some j ∧ (D q κ).head a = u ∧
      (∀ b, lab b = some j → (D q κ).head b = u → b = a) ∧
      height y j ((D q κ).tail a) < height y j u := by
    rintro (i | i | _ | _) hu
    · exact hx i j
    · exact hv i j
    · exact hw j
    · exact absurd rfl hu
  have hnr : ∀ a : SA (ZMod q) κ, (D q κ).head a ≠ .r := by
    rintro (_ | _ | _ | _) <;> simp [D]
  refine ⟨(D q κ).acyclic_of_height (height y j) fun a ha => ?_, fun u => ?_⟩
  · obtain ⟨b, -, -, huniq, hlt⟩ := key _ (hnr a)
    rw [huniq a (mem_filter.mp ha).2 rfl] at hlt ⊢
    exact hlt
  · by_cases hu : u = .r
    · rw [if_pos hu, Multidigraph.indegree, card_eq_zero, filter_eq_empty_iff]
      exact fun a _ h => hnr a (h.trans hu)
    · rw [if_neg hu]
      obtain ⟨a, ha, hah, huniq, -⟩ := key u hu
      refine card_eq_one.mpr ⟨a, ?_⟩
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => huniq b h.1 h.2, fun h => h ▸ ⟨ha, hah⟩⟩

theorem S_mem : S q κ ∈ (D q κ).rootedFamily (Fintype.card (ZMod q ⊕ κ)) .r := by
  refine mem_of_labels _ _ _ (arb_of (fun l => l - 1) (fun i j => ?_) (fun i j => ?_) fun j => ?_)
  · refine ⟨.x i j, rfl, rfl, ?_, ?_⟩
    · rintro (_ | _ | _ | _) hl hh <;> simp_all [D, labS]
    · rcases j with l | c
      · by_cases h : l = i + 1
        · subst h
          simp [D, height]
        · have h' : i ≠ l - 1 := fun e => h (by rw [e]; ring)
          simp [D, height, h, h']
      · simp [D, height]
  · refine ⟨.v i j, rfl, rfl, ?_, ?_⟩
    · rintro (_ | _ | _ | _) hl hh <;> simp_all [D, labS]
    · by_cases h : j = .inl i
      · subst h
        simp [D, height]
      · simp [D, height, h]
  · refine ⟨.w j, rfl, rfl, ?_, ?_⟩
    · rintro (_ | _ | _ | _) hl hh <;> simp_all [D, labS]
    · rcases j with l | c <;> simp [D, height]

theorem T_mem : T q κ ∈ (D q κ).rootedFamily (Fintype.card (ZMod q ⊕ κ)) .r := by
  refine mem_of_labels _ _ _ (arb_of (fun l => l) (fun i j => ?_) (fun i j => ?_) fun j => ?_)
  · refine ⟨.x i (Equiv.swap (.inl i) (.inl (i + 1)) j), ?_, rfl, ?_, ?_⟩
    · simp [labT]
    · rintro (⟨i', j'⟩ | ⟨i', j'⟩ | j' | i') hl hh
      · obtain rfl : i' = i := by simpa [D] using hh
        have : Equiv.swap (Sum.inl i') (Sum.inl (i' + 1)) j' = j := by simpa [labT] using hl
        rw [← this, Equiv.swap_apply_self]
      all_goals simp [D] at hh
    · by_cases h : j = .inl i
      · subst h
        simp [D, height]
      · have h1 : Equiv.swap (Sum.inl i) (Sum.inl (i + 1)) j ≠ .inl (i + 1) := by
          intro e
          have := congrArg (Equiv.swap (Sum.inl i) (Sum.inl (i + 1))) e
          rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          exact h this
        rcases j with l | c
        · have h2 : i ≠ l := fun e => h (by rw [e])
          simp [D, height, h1, h2]
        · simp [D, height, h1]
  · by_cases h : j = .inl i
    · subst h
      refine ⟨.f i, rfl, rfl, ?_, ?_⟩
      · rintro (⟨i', j'⟩ | ⟨i', j'⟩ | j' | i') hl hh
        · simp [D] at hh
        · obtain rfl : i' = i := by simpa [D] using hh
          simp only [labT] at hl
          split_ifs at hl with hj
          exact absurd (Option.some.inj hl) hj
        · simp [D] at hh
        · obtain rfl : i' = i := by simpa [D] using hh
          rfl
      · simp [D, height]
    · refine ⟨.v i j, by simp [labT, h], rfl, ?_, ?_⟩
      · rintro (⟨i', j'⟩ | ⟨i', j'⟩ | j' | i') hl hh
        · simp [D] at hh
        · obtain rfl : i' = i := by simpa [D] using hh
          simp only [labT] at hl
          split_ifs at hl with hj
          rw [Option.some.inj hl]
        · simp [D] at hh
        · obtain rfl : i' = i := by simpa [D] using hh
          simp only [labT] at hl
          exact absurd (Option.some.inj hl).symm h
      · simp [D, height, h]
  · refine ⟨.w j, rfl, rfl, ?_, ?_⟩
    · rintro (⟨i', j'⟩ | ⟨i', j'⟩ | j' | i') hl hh
      · simp [D] at hh
      · simp [D] at hh
      · rw [Option.some.inj hl]
      · simp [D] at hh
    · rcases j with l | c <;> simp [D, height]

theorem f_notMem_S (i : ZMod q) : SA.f i ∉ S q κ := by simp [mem_S, labS]

theorem f_mem_T (i : ZMod q) : SA.f i ∈ T q κ := by simp [mem_T, labT]

theorem e_notMem_T (i : ZMod q) : SA.v i (.inl i) ∉ T q κ := by simp [mem_T, labT]

theorem card_S_sdiff_T : (S q κ \ T q κ).card = q := by
  have : S q κ \ T q κ = univ.image fun i : ZMod q => SA.v i (.inl i) := by
    ext a
    rcases a with ⟨i, j⟩ | ⟨i, j⟩ | j | i
    · simp [mem_S, mem_T, labS, labT]
    · by_cases h : j = .inl i
      · subst h
        simp [mem_S, mem_T, labS, labT]
      · have : ¬ ∃ a, a = i ∧ Sum.inl a = j := by
          rintro ⟨a, rfl, rfl⟩
          exact h rfl
        simp [mem_S, mem_T, labS, labT, h, this]
    · simp [mem_S, mem_T, labS, labT]
    · simp [mem_S, mem_T, labS, labT]
  rw [this, card_image_of_injective _ fun a b h => by simpa using h, card_univ, ZMod.card]

/-- No state has already moved `v i` and not yet moved `v j`. -/
theorem blocked {U : Finset (SA (ZMod q) κ)}
    (hU : U ∈ (D q κ).rootedFamily (Fintype.card (ZMod q ⊕ κ)) .r) {i j : ZMod q} (hij : i ≠ j)
    (hi : SA.v i (.inl i) ∉ U) (hj : SA.f j ∉ U) : False := by
  set d := (j - i).val with hd
  have hd0 : 0 < d := ZMod.val_pos.mpr (sub_ne_zero.mpr hij.symm)
  have hdq : d < q := ZMod.val_lt _
  have hone : (1 : ZMod q).val = 1 := ZMod.val_one'' (by omega)
  let inY : SV (ZMod q) → Prop
    | .x l => (l - i).val < d
    | .v l => (l - i).val ≤ d
    | .w => True
    | .r => False
  classical
  let Y : Finset (SV (ZMod q)) := univ.filter inY
  have hcut := (D q κ).rooted_cut hU (X := Y) ⟨.w, by simp [Y, inY]⟩ (by simp [Y, inY])
  let E₁ : Finset (SA (ZMod q) κ) :=
    ((univ : Finset (ZMod q)).filter fun l => (l - i).val < d).image fun l => .x l (.inl (l + 1))
  let E₂ : Finset (SA (ZMod q) κ) :=
    ((univ : Finset (ZMod q)).filter fun l => d < (l - i).val).image fun l => .w (.inl l)
  let E₃ : Finset (SA (ZMod q) κ) := (univ : Finset κ).image fun c => .w (.inr c)
  have hinj : Function.Injective fun l : ZMod q => (l - i).val := fun a b h =>
    sub_left_injective (ZMod.val_injective q h)
  have h1 : E₁.card ≤ d := by
    refine card_image_le.trans ?_
    rw [← card_range d]
    exact card_le_card_of_injOn _ (fun l hl => by simpa using (mem_filter.mp hl).2) hinj.injOn
  have h2 : E₂.card ≤ q - (d + 1) := by
    refine card_image_le.trans ?_
    rw [← Nat.card_Ico]
    refine card_le_card_of_injOn _ (fun l hl => ?_) hinj.injOn
    have := (mem_filter.mp hl).2
    have hlt := ZMod.val_lt (l - i)
    simp only [coe_Ico, Set.mem_Ico]
    omega
  have h3 : E₃.card ≤ Fintype.card κ := card_image_le
  have hsub : (U.filter fun a => (D q κ).tail a ∉ Y ∧ (D q κ).head a ∈ Y) ⊆ E₁ ∪ (E₂ ∪ E₃) := by
    intro a ha
    obtain ⟨haU, ht, hh⟩ := mem_filter.mp ha
    replace ht : ¬ inY ((D q κ).tail a) := fun h => ht (mem_filter.mpr ⟨mem_univ _, h⟩)
    replace hh : inY ((D q κ).head a) := (mem_filter.mp hh).2
    rcases a with ⟨l, m⟩ | ⟨l, m⟩ | (l | c) | l
    · by_cases hm : m = .inl (l + 1)
      · subst hm
        exact mem_union_left _ (mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩)
      · simp [D, hm, inY] at ht
    · exfalso
      by_cases hm : m = .inl l
      · subst hm
        have ht' : ¬ (l - 1 - i).val < d := by simpa [D, inY] using ht
        have hh' : (l - i).val ≤ d := hh
        by_cases hl : l = i
        · exact hi (hl ▸ haU)
        · have hpos : 0 < (l - i).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hl)
          have hv : (l - i - 1).val = (l - i).val - 1 := by
            rw [ZMod.val_sub (by omega), hone]
          rw [show l - 1 - i = l - i - 1 by ring, hv] at ht'
          omega
      · simp [D, hm, inY] at ht
    · refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨l, mem_filter.mpr
        ⟨mem_univ _, ?_⟩, rfl⟩))
      exact not_le.mp ht
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨c, mem_univ _, rfl⟩))
    · exfalso
      have ht' : ¬ (l - i).val < d := ht
      have hh' : (l - i).val ≤ d := hh
      have : l = j := hinj (by change (l - i).val = (j - i).val; omega)
      exact hj (this ▸ haU)
  have h4 := card_le_card hsub
  have h5 := card_union_le E₁ (E₂ ∪ E₃)
  have h6 := card_union_le E₂ E₃
  rw [Fintype.card_sum, ZMod.card] at hcut
  omega

theorem const_of_steps {X : Type*} (h : ℕ → X) {a b : ℕ} (hab : a ≤ b)
    (hs : ∀ m, a ≤ m → m < b → h m = h (m + 1)) : h a = h b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    exact (ih fun m h1 h2 => hs m h1 (by omega)).trans (hs b hb (by omega))

/-- Every sequence between the two states has length at least `2 q - 1`. -/
theorem lower {l : ℕ} (hseq : HasSequence
    ((D q κ).rootedFamily (Fintype.card (ZMod q ⊕ κ)) .r) (S q κ) (T q κ) l) : 2 * q ≤ l + 1 := by
  obtain ⟨t, h0, hl, hF, hE⟩ := hseq
  let u : ℕ → Finset (SA (ZMod q) κ) := fun n => t ⟨min n l, by omega⟩
  have hu0 : u 0 = S q κ := by simpa [u] using h0
  have hul : u l = T q κ := by
    have : (⟨min l l, by omega⟩ : Fin (l + 1)) = Fin.last l := by ext; simp
    simp only [u]
    rw [this, hl]
  have huF : ∀ n, u n ∈ (D q κ).rootedFamily (Fintype.card (ZMod q ⊕ κ)) .r := fun n => hF _
  have huE : ∀ n < l, Exchange (u n) (u (n + 1)) := by
    intro n hn
    have h1 : (⟨min n l, by omega⟩ : Fin (l + 1)) = (⟨n, hn⟩ : Fin l).castSucc := by
      ext; simp; omega
    have h2 : (⟨min (n + 1) l, by omega⟩ : Fin (l + 1)) = (⟨n, hn⟩ : Fin l).succ := by
      ext; simp; omega
    simp only [u]
    rw [h1, h2]
    exact hE ⟨n, hn⟩
  let g : ZMod q → ℕ → Finset (SA (ZMod q) κ) := fun i n =>
    (u n).filter fun a => (D q κ).head a = .v i
  let C : ZMod q → Finset ℕ := fun i => (range l).filter fun n => g i n ≠ g i (n + 1)
  have hg0 : ∀ i n, g i n = g i 0 → SA.f i ∉ u n := by
    intro i n h hm
    have : SA.f i ∈ g i n := mem_filter.mpr ⟨hm, rfl⟩
    rw [h] at this
    exact f_notMem_S i (hu0 ▸ (mem_filter.mp this).1)
  have hgl : ∀ i n, g i n = g i l → SA.v i (.inl i) ∉ u n := by
    intro i n h hm
    have : SA.v i (.inl i) ∈ g i n := mem_filter.mpr ⟨hm, rfl⟩
    rw [h] at this
    exact e_notMem_T i (hul ▸ (mem_filter.mp this).1)
  have hC : ∀ i, 1 ≤ (C i).card := by
    intro i
    by_contra hlt
    have hemp : C i = ∅ := card_eq_zero.mp (by omega)
    have hcon : g i 0 = g i l := const_of_steps _ (Nat.zero_le _) fun m _ hm => by
      by_contra hne
      have : m ∈ C i := mem_filter.mpr ⟨mem_range.mpr hm, hne⟩
      rw [hemp] at this
      exact notMem_empty _ this
    exact hg0 i l hcon.symm (hul ▸ f_mem_T i)
  -- one exchange changes the arcs entering one vertex only
  have hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    refine disjoint_left.mpr fun n hn hn' => ?_
    obtain ⟨hnl, hi⟩ := mem_filter.mp hn
    obtain ⟨-, hj⟩ := mem_filter.mp hn'
    obtain ⟨a, ha, f, hf, hun⟩ := exchange_iff_erase_insert.mp (huE n (mem_range.mp hnl))
    have hheads : (D q κ).head f = (D q κ).head a := by
      by_contra hne
      have h1 := (D q κ).rooted_indegree (huF n) ((D q κ).head f)
      have h2 := (D q κ).rooted_indegree (huF (n + 1)) ((D q κ).head f)
      have h3 : (u (n + 1)).filter (fun b => (D q κ).head b = (D q κ).head f) =
          insert f ((u n).filter fun b => (D q κ).head b = (D q κ).head f) := by
        ext b
        rw [hun]
        simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | h, hb⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h.2, hb⟩
        · rintro (rfl | ⟨h, hb⟩)
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr ⟨fun e => hne (by rw [← hb, e]), h⟩, hb⟩
      unfold Multidigraph.indegree at h1 h2
      rw [h3, card_insert_of_notMem fun h => hf (mem_filter.mp h).1] at h2
      omega
    have hsame : ∀ z, g z n ≠ g z (n + 1) → (D q κ).head a = .v z := by
      intro z hz
      by_contra hne
      refine hz ?_
      ext b
      simp only [g, mem_filter, hun, mem_insert, mem_erase]
      constructor
      · rintro ⟨h, hb⟩
        exact ⟨Or.inr ⟨fun e => hne (e ▸ hb), h⟩, hb⟩
      · rintro ⟨rfl | h, hb⟩
        · exact absurd (hheads ▸ hb) hne
        · exact ⟨h.2, hb⟩
    have := (hsame i hi).symm.trans (hsame j hj)
    exact hij (by simpa using this)
  have hconst : ∀ i s, C i = {s} →
      (∀ n ≤ s, g i n = g i 0) ∧ ∀ n, s < n → n ≤ l → g i n = g i l := by
    intro i s hs
    have hstep : ∀ m < l, m ≠ s → g i m = g i (m + 1) := by
      intro m hm hms
      by_contra hne
      have : m ∈ C i := mem_filter.mpr ⟨mem_range.mpr hm, hne⟩
      rw [hs, mem_singleton] at this
      exact hms this
    have hsl : s < l := mem_range.mp (mem_filter.mp (hs ▸ mem_singleton_self s : s ∈ C i)).1
    refine ⟨fun n hn => ?_, fun n hn hnl => ?_⟩
    · exact (const_of_steps _ (Nat.zero_le n) fun m _ hm => hstep m (by omega) (by omega)).symm
    · exact const_of_steps _ hnl fun m hm hml => hstep m hml (by omega)
  -- two vertices cannot both move by a single exchange
  have hlt : ∀ i j s s', i ≠ j → C i = {s} → C j = {s'} → s < s' → False := by
    intro i j s s' hij hs hs' hss
    have hsl : s' < l := mem_range.mp (mem_filter.mp (hs' ▸ mem_singleton_self s' : s' ∈ C j)).1
    exact blocked (huF (s + 1)) hij
      (hgl i _ ((hconst i s hs).2 (s + 1) (by omega) (by omega)))
      (hg0 j _ ((hconst j s' hs').1 (s + 1) (by omega)))
  have hone : ((univ : Finset (ZMod q)).filter fun i => (C i).card = 1).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    by_contra hij
    obtain ⟨s, hs⟩ := card_eq_one.mp (mem_filter.mp hi).2
    obtain ⟨s', hs'⟩ := card_eq_one.mp (mem_filter.mp hj).2
    rcases lt_trichotomy s s' with h | h | h
    · exact hlt i j s s' hij hs hs' h
    · have := hdis i j hij
      rw [hs, hs', h] at this
      simp at this
    · exact hlt j i s' s (Ne.symm hij) hs' hs h
  have hsum : ∑ i, (C i).card ≤ l := by
    rw [← card_biUnion fun i _ j _ hij => hdis i j hij, ← card_range l]
    exact card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ _)
  have h2 : ∑ _i : ZMod q, 2 ≤ ∑ i, ((C i).card + if (C i).card = 1 then 1 else 0) :=
    sum_le_sum fun i _ => by
      have := hC i
      split_ifs <;> omega
  rw [sum_add_distrib, ← card_filter, sum_const, card_univ, ZMod.card, smul_eq_mul] at h2
  omega

/-- Distance `2 q - 1` occurs for `1 ≤ q ≤ k`. -/
theorem attained {k : ℕ} (hq : 1 ≤ q) (hk : q ≤ k) : Attained k q (2 * q - 1) := by
  have hc : Fintype.card (ZMod q ⊕ Fin (k - q)) = k := by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]
    omega
  have hS := S_mem (q := q) (κ := Fin (k - q))
  have hT := T_mem (q := q) (κ := Fin (k - q))
  have hlow := fun l => lower (q := q) (κ := Fin (k - q)) (l := l)
  rw [hc] at hS hT hlow
  obtain ⟨l, n, hln, hn, hseq⟩ := exists_sequence_k _ _ (hq.trans hk) q _ hS _ hT card_S_sdiff_T
  have h1 := hlow l hseq
  have h2 : n ≠ 0 := by
    rintro rfl
    omega
  obtain rfl : l = 2 * q - 1 := by omega
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _, hS, _, hT,
    card_S_sdiff_T, hseq, fun m hm => ?_⟩
  have := hlow m hm
  omega

end Sharp

theorem attained_zero (k : ℕ) : Attained k 0 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨Unit, Empty, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨Empty.elim, Empty.elim⟩, (), ∅, ⟨fun i => i.elim0, fun i => i.elim0, rfl, fun i => i.elim0⟩,
      ∅, ⟨fun i => i.elim0, fun i => i.elim0, rfl, fun i => i.elim0⟩, by simp, ?_, ?_⟩
    · exact hasSequence_zero.mpr ⟨⟨fun i => i.elim0, fun i => i.elim0, rfl, fun i => i.elim0⟩, rfl⟩
    · exact fun _ _ => Nat.zero_le _
  · obtain ⟨V, A, hV, hA, dV, dA, D, r, S, hS, -⟩ := Sharp.attained (q := 1) le_rfl hk
    exact ⟨V, A, hV, hA, dV, dA, D, r, S, hS, S, hS, by simp, hasSequence_zero.mpr ⟨hS, rfl⟩,
      fun _ _ => Nat.zero_le _⟩

/-- The value `2 p - ⌈p / k⌉` occurs for every `k ≥ 1` and every `p`. -/
theorem attained_k {k : ℕ} (hk : 1 ≤ k) (p : ℕ) : Attained k p (2 * p - (p + k - 1) / k) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa using attained_zero k
    by_cases hpk : p ≤ k
    · have : NeZero p := ⟨by omega⟩
      have h1 : (p + k - 1) / k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [h1]
      exact Sharp.attained hp hpk
    · have : NeZero k := ⟨by omega⟩
      have h := (ih (p - k) (by omega)).add (Sharp.attained hk le_rfl)
      have h1 : (p + k - 1) / k = (p - k + k - 1) / k + 1 := by
        rw [show p + k - 1 = (p - k + k - 1) + k by omega, Nat.add_div_right _ (by omega)]
      have h2 : (p - k + k - 1) / k ≤ p - k := by
        rw [Nat.div_le_iff_le_mul_add_pred hk]
        have : p - k ≤ k * (p - k) := Nat.le_mul_of_pos_left _ hk
        omega
      rw [show 2 * (p - k) - (p - k + k - 1) / k + (2 * k - 1) = 2 * p - (p + k - 1) / k by omega,
        show p - k + k = p by omega] at h
      exact h

/-- The exact value for every `k`: the bound holds for every pair and is attained, with a fixed
root and with free roots. -/
theorem maximum : StatementMaximum := fun _ hk p =>
  ⟨within_k hk p, withinFree_k hk p, attained_k hk p, (attained_k hk p).free⟩

/-- The largest distance at difference `p` with a fixed root. -/
theorem isGreatest_distance {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    IsGreatest {n | Attained k p n} (2 * p - (p + k - 1) / k) :=
  ⟨attained_k hk p, fun _ hn => not_lt.mp fun hlt => not_within_of_attained hn hlt (within_k hk p)⟩

/-- The largest distance at difference `p` with free roots. -/
theorem isGreatest_distance_free {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    IsGreatest {n | AttainedFree k p n} (2 * p - (p + k - 1) / k) := by
  refine ⟨(attained_k hk p).free, fun n hn => ?_⟩
  obtain ⟨V, A, _, _, _, _, D, S, hS, T, hT, hp, -, hmin⟩ := hn
  obtain ⟨l, hl, hseq⟩ := withinFree_k hk p V A D S hS T hT hp
  exact (hmin hseq).trans hl

/-- The hypotheses of both bounds of `maximum` have a model. -/
theorem maximum_witness : ∃ (k : ℕ) (_ : 1 ≤ k) (p : ℕ),
    (∃ (V A : Type) (_ : Finite V) (_ : Finite A) (_ : DecidableEq V) (_ : DecidableEq A)
      (D : Multidigraph V A) (r : V) (S : Finset A) (_ : S ∈ D.rootedFamily k r) (T : Finset A)
      (_ : T ∈ D.rootedFamily k r) (_ : (S \ T).card = p), True) ∧
    ∃ (V A : Type) (_ : Finite V) (_ : Finite A) (_ : DecidableEq V) (_ : DecidableEq A)
      (D : Multidigraph V A) (S : Finset A) (_ : S ∈ D.freeFamily k) (T : Finset A)
      (_ : T ∈ D.freeFamily k) (_ : (S \ T).card = p), True := general_witness

end ArborescencePacking
