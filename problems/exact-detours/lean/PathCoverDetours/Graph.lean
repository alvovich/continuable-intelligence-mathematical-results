import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Range
import Mathlib.Order.Interval.Finset.Nat

/-! # Paths and covers of a subdivided star -/

namespace PathCoverDetours

/-- A center and one finite path for each arm. Depths are counted from zero within an arm. -/
abbrev Vertex (L : Fin 4 → ℕ) := Option (Σ a : Fin 4, Fin (L a))

variable {L : Fin 4 → ℕ}

/-- The center. -/
abbrev root : Vertex L := none

/-- A vertex at zero-based depth `d` in arm `a`. -/
abbrev tip (a : Fin 4) (d : ℕ) (h : d < L a) : Vertex L := some ⟨a, ⟨d, h⟩⟩

/-- Adjacency is a unit move in an arm or a move between the center and its first vertex. -/
def Adj (L : Fin 4 → ℕ) : Vertex L → Vertex L → Prop
  | none, none => False
  | none, some v => v.2.val = 0
  | some u, none => u.2.val = 0
  | some u, some v =>
    u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)

/-- The subdivided-star graph. -/
def graph (L : Fin 4 → ℕ) : SimpleGraph (Vertex L) where
  Adj := Adj L
  symm := by
    constructor
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro v h
    cases v with
    | none => exact h
    | some v =>
      rcases h.2 with hh | hh <;> omega

/-- A simple path is a list of distinct, consecutively adjacent vertices. -/
def IsPath (p : List (Vertex L)) : Prop := p.Nodup ∧ p.IsChain (Adj L)

/-- Every simple path with at least `k` vertices meets the occupied set. -/
def Cover (k : ℕ) (S : Finset (Vertex L)) : Prop :=
  ∀ p, IsPath p → k ≤ p.length → ∃ x ∈ p, x ∈ S

/-- The coverage convention agrees with hitting every simple path on exactly `k` vertices. -/
theorem cover_iff_exact (k : ℕ) (S : Finset (Vertex L)) :
    Cover k S ↔ ∀ p, IsPath p → p.length = k → ∃ x ∈ p, x ∈ S := by
  constructor
  · exact fun h p hp hlen => h p hp hlen.ge
  · intro h p hp hlen
    have hsub := List.take_sublist k p
    have hp' : IsPath (p.take k) :=
      ⟨hp.1.sublist hsub, hp.2.take k⟩
    obtain ⟨x, hx, hxS⟩ := h _ hp' (by simpa [List.length_take] using Nat.min_eq_left hlen)
    exact ⟨x, hsub.subset hx, hxS⟩

/-- A slide replaces one occupied vertex with a vacant adjacent vertex. -/
def Slide (k : ℕ) (S T : Finset (Vertex L)) : Prop :=
  Cover k S ∧ Cover k T ∧ ∃ u ∈ S, ∃ v ∉ S, Adj L u v ∧ T = insert v (S.erase u)

theorem Slide.reverse {k : ℕ} {S T : Finset (Vertex L)} (h : Slide k S T) :
    Slide k T S := by
  obtain ⟨hS, hT, u, hu, v, hv, huv, rfl⟩ := h
  have hne : u ≠ v := by
    intro he
    exact hv (he ▸ hu)
  refine ⟨hT, hS, v, Finset.mem_insert_self _ _, u, ?_, (graph L).symm.symm u v huv, ?_⟩
  · simp [hne]
  · rw [Finset.erase_insert (fun h => hv (Finset.mem_of_mem_erase h)),
      Finset.insert_erase hu]

/-- Routes count elementary slides. -/
inductive Route (k : ℕ) : ℕ → Finset (Vertex L) → Finset (Vertex L) → Prop
  | nil (S) : Route k 0 S S
  | cons {n S T U} : Slide k S T → Route k n T U → Route k (n + 1) S U

theorem Route.append {k n m : ℕ} {S T U : Finset (Vertex L)}
    (h : Route k n S T) (h' : Route k m T U) : Route k (n + m) S U := by
  induction h with
  | nil => simpa using h'
  | @cons n S T X hs _ ih =>
    simpa [Nat.add_right_comm] using Route.cons hs (ih h')

theorem Route.reverse {k n : ℕ} {S T : Finset (Vertex L)} (h : Route k n S T) :
    Route k n T S := by
  induction h with
  | nil => exact Route.nil _
  | cons hs _ ih => exact ih.append (Route.cons hs.reverse (Route.nil _))


/-- Test whether a vertex belongs to one particular arm. -/
def InArm (a : Fin 4) : Vertex L → Prop
  | none => False
  | some v => v.1 = a

/-- Its zero-based depth on an arm, with value zero at the center. -/
def depth : Vertex L → ℕ
  | none => 0
  | some v => v.2.val

theorem tip_injective {a : Fin 4} {i j : ℕ} {hi : i < L a} {hj : j < L a}
    (h : tip a i hi = tip a j hj) : i = j :=
  congrArg depth h

theorem tip_arm_eq {a b : Fin 4} {i j : ℕ} {hi : i < L a} {hj : j < L b}
    (h : tip a i hi = tip b j hj) : a = b := by
  exact congrArg (fun v : Vertex L => v.map Sigma.fst) h |> Option.some.inj

theorem path_reverse {p : List (Vertex L)} (h : IsPath p) : IsPath p.reverse :=
  ⟨List.nodup_reverse.mpr h.1,
    List.isChain_reverse.mpr (h.2.imp (fun {_ _} ha => (graph L).symm.symm _ _ ha))⟩

/-- An increasing segment in a single arm. -/
def segment (a : Fin 4) (s n : ℕ) (h : s + n ≤ L a) : List (Vertex L) :=
  (List.finRange n).map fun i => tip a (s + i.val) (by omega)

@[simp] theorem segment_length (a : Fin 4) (s n : ℕ) (h : s + n ≤ L a) :
    (segment a s n h).length = n := by
  simp [segment]

theorem mem_segment {a : Fin 4} {s n : ℕ} {h : s + n ≤ L a} {v : Vertex L} :
    v ∈ segment a s n h ↔
      ∃ d, ∃ hd : d < L a, s ≤ d ∧ d < s + n ∧ v = tip a d hd := by
  simp only [segment, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨s + i.val, by omega, by omega, by omega, rfl⟩
  · rintro ⟨d, hd, hsd, hdn, rfl⟩
    refine ⟨⟨d - s, by omega⟩, ?_⟩
    have he : s + (d - s) = d := by omega
    exact congrArg (fun t : Fin (L a) => (some ⟨a, t⟩ : Vertex L))
      (Fin.ext (a := ⟨s + (d - s), by omega⟩) (b := ⟨d, hd⟩) he)

theorem segment_path (a : Fin 4) (s n : ℕ) (h : s + n ≤ L a) :
    IsPath (segment a s n h) := by
  constructor
  · apply List.Nodup.map _ (List.nodup_finRange n)
    intro i j hij
    apply Fin.ext
    have he := tip_injective hij
    omega
  · rw [segment, List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map, List.length_finRange] at hi
    simp only [List.getElem_map, List.getElem_finRange]
    exact ⟨rfl, Or.inl (by change s + i + 1 = s + (i + 1); omega)⟩

theorem segment_head (a : Fin 4) (s n : ℕ) (h : s + n ≤ L a) {v : Vertex L}
    (hv : v ∈ (segment a s n h).head?) :
    ∃ hs : s < L a, v = tip a s hs := by
  unfold segment at hv
  rw [List.head?_map] at hv
  cases n with
  | zero => simp at hv
  | succ n =>
    rw [List.finRange_succ] at hv
    have hv' : v = tip a s (by omega) := by simpa using hv.symm
    exact ⟨by omega, hv'⟩

/-- The path between two arm prefixes, with the center between them. -/
theorem through_root_path (a b : Fin 4) (ha : a ≠ b) (m n : ℕ)
    (hm : m ≤ L a) (hn : n ≤ L b) :
    IsPath ((segment a 0 m (by omega : 0 + m ≤ L a)).reverse ++
      root :: segment b 0 n (by omega : 0 + n ≤ L b)) := by
  have hA := path_reverse (segment_path a 0 m (by omega : 0 + m ≤ L a))
  have hB := segment_path b 0 n (by omega : 0 + n ≤ L b)
  constructor
  · apply List.nodup_append.mpr
    refine ⟨hA.1, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, hB.1⟩
      intro hc
      obtain ⟨_, _, _, _, hh⟩ := mem_segment.mp hc
      cases hh
    · intro u hu v hv he
      subst v
      obtain ⟨i, hi, _, _, rfl⟩ := mem_segment.mp (List.mem_reverse.mp hu)
      rcases List.mem_cons.mp hv with hh | hh
      · cases hh
      · obtain ⟨j, hj, _, _, he⟩ := mem_segment.mp hh
        exact ha (tip_arm_eq he)
  · apply hA.2.append
    · apply hB.2.cons
      intro v hv
      obtain ⟨_, rfl⟩ := segment_head b 0 n _ hv
      rfl
    · intro u hu v hv
      rw [List.getLast?_reverse] at hu
      obtain ⟨_, rfl⟩ := segment_head a 0 m _ hu
      have hv' : v = (root : Vertex L) := by simpa using hv.symm
      subst v
      rfl


/-- An arm path with an increasing first step continues with increasing depths. -/
theorem increasing_depth {a : Fin 4} {i : ℕ} {hi : i < L a} {p : List (Vertex L)}
    (h : IsPath (tip a i hi :: p)) (hn : root ∉ p)
    (hfirst : ∀ z ∈ p.head?, depth z = i + 1) :
    ∀ j, ∀ hj : j < (tip a i hi :: p).length,
      ∃ hd : i + j < L a, (tip a i hi :: p)[j] = tip a (i + j) hd := by
  let q := tip a i hi :: p
  have hc := List.isChain_iff_getElem.mp h.2
  have hdiff := List.nodup_iff_injective_get.mp h.1
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      intro hj
      simpa using (show ∃ hd : i < L a, tip a i hi = tip a i hd from ⟨hi, rfl⟩)
    | succ j =>
      intro hj
      have hj' : j < q.length := by
        change j + 1 < q.length at hj
        omega
      obtain ⟨hd, he⟩ := ih j (by omega) hj'
      have ha := hc j hj
      change Adj L q[j] q[j + 1] at ha
      rw [he] at ha
      have hno : q[j + 1] ≠ root := by
        intro hroot
        have hm : q[j + 1] ∈ q := List.getElem_mem hj
        rw [hroot] at hm
        exact hn ((List.mem_cons.mp hm).resolve_left (by simp))
      generalize hv : q[j + 1] = v at ha hno
      cases v with
      | none => exact (hno rfl).elim
      | some v =>
        obtain ⟨c, ⟨d, hdl⟩⟩ := v
        obtain ⟨hac, hstep⟩ := ha
        change a = c at hac
        subst c
        rcases hstep with hstep | hstep
        · change i + j + 1 = d at hstep
          have heq : i + (j + 1) = d := by omega
          subst d
          exact ⟨hdl, rfl⟩
        · change d + 1 = i + j at hstep
          have hjpos : 0 < j := by
            by_contra! hjzero
            have hjzero' : j = 0 := by omega
            subst j
            cases p with
            | nil => simp at hj
            | cons z zs =>
              have hfirst' := hfirst z (by simp)
              have hv' : z = tip a d hdl := hv
              rw [hv'] at hfirst'
              change d = i + 1 at hfirst'
              omega
          have hdj : j - 1 < q.length := by omega
          obtain ⟨hle, he'⟩ := ih (j - 1) (by omega) hdj
          have hh : i + (j - 1) = d := by omega
          have he'' : q[j - 1] = tip a d hdl := by
            rw [he']
            exact congrArg (fun t : Fin (L a) => (some ⟨a, t⟩ : Vertex L))
              (Fin.ext (a := ⟨_, hle⟩) (b := ⟨_, hdl⟩) hh)
          have hiEq := hdiff (show q.get ⟨j - 1, hdj⟩ =
            q.get ⟨j + 1, hj⟩ from he''.trans hv.symm)
          have heq : j - 1 = j + 1 := congrArg Fin.val hiEq
          omega


/-- The part of a simple path after its visit to the center is an arm prefix. -/
theorem root_prefix {p : List (Vertex L)} (h : IsPath (root :: p)) (hp : p ≠ []) :
    ∃ a : Fin 4, p.length ≤ L a ∧
      ∀ d, ∀ hd : d < L a, d < p.length → tip a d hd ∈ p := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons u q =>
    have hn : root ∉ u :: q := (List.nodup_cons.mp h.1).1
    have hu := (List.isChain_cons_cons.mp h.2).1
    cases u with
    | none => exact (hn (by simp)).elim
    | some u =>
      obtain ⟨a, ⟨i, hi⟩⟩ := u
      change i = 0 at hu
      subst i
      have hq : IsPath (tip a 0 hi :: q) := ⟨(List.nodup_cons.mp h.1).2,
        (List.isChain_cons_cons.mp h.2).2⟩
      have hnq : root ∉ q := fun hm => hn (List.mem_cons_of_mem _ hm)
      have hf : ∀ z ∈ q.head?, depth z = 0 + 1 := by
        cases q with
        | nil => simp
        | cons v vs =>
          intro z hz
          have hze : z = v := by simpa using hz.symm
          subst z
          have ha := (List.isChain_cons_cons.mp hq.2).1
          cases v with
          | none => exact (hnq (by simp)).elim
          | some v =>
            rcases ha.2 with he | he
            · exact he.symm
            · change v.2.val + 1 = 0 at he
              omega
      have hlen : 0 < (tip a 0 hi :: q).length := by simp
      obtain ⟨hmax, _⟩ := increasing_depth hq hnq hf ((tip a 0 hi :: q).length - 1) (by omega)
      refine ⟨a, ?_, ?_⟩
      · change q.length + 1 ≤ L a
        change 0 + (q.length + 1 - 1) < L a at hmax
        omega
      intro d hd hdq
      obtain ⟨hda, he⟩ := increasing_depth hq hnq hf d hdq
      have hm := List.getElem_mem hdq
      rw [he] at hm
      simpa only [Nat.zero_add] using hm

theorem chain_same_arm {p : List (Vertex L)} {u : Vertex L} {a : Fin 4}
    (h : (u :: p).IsChain (Adj L)) (hu : InArm a u) (hn : root ∉ p) :
    ∀ v ∈ u :: p, InArm a v := by
  induction p generalizing u with
  | nil =>
    intro v hv
    have he : v = u := by simpa using hv
    subst v
    exact hu
  | cons v p ih =>
    obtain ⟨huv, ht⟩ := List.isChain_cons_cons.mp h
    have hv : InArm a v := by
      cases u with
      | none => exact hu.elim
      | some u =>
        cases v with
        | none => exact (hn (by simp)).elim
        | some v => exact huv.1.symm.trans hu
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hu
    · exact ih ht hv (fun hroot => hn (List.mem_cons_of_mem _ hroot)) w hw

theorem depth_step {u v : Vertex L} {a : Fin 4}
    (hu : InArm a u) (hv : InArm a v) (h : Adj L u v) :
    depth u + 1 = depth v ∨ depth v + 1 = depth u := by
  cases u with
  | none => exact hu.elim
  | some u =>
    cases v with
    | none => exact hv.elim
    | some v => exact h.2

theorem chain_hits_threshold {p : List (Vertex L)} {u v : Vertex L} {a : Fin 4} {d : ℕ}
    (h : (u :: p).IsChain (Adj L)) (ha : ∀ x ∈ u :: p, InArm a x)
    (hu : depth u ≤ d) (hv : v ∈ u :: p) (hd : d ≤ depth v) :
    ∃ w ∈ u :: p, depth w = d := by
  induction p generalizing u with
  | nil =>
    have he : v = u := by simpa using hv
    subst v
    exact ⟨u, by simp, by omega⟩
  | cons w p ih =>
    by_cases he : depth u = d
    · exact ⟨u, by simp, he⟩
    · have hv' : v ∈ w :: p := by
        rcases List.mem_cons.mp hv with rfl | hv'
        · omega
        · exact hv'
      obtain ⟨huw, ht⟩ := List.isChain_cons_cons.mp h
      have hstep := depth_step (ha u (by simp)) (ha w (by simp)) huw
      have hw : depth w ≤ d := by omega
      obtain ⟨z, hz, hez⟩ := ih ht (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hw hv'
      exact ⟨z, List.mem_cons_of_mem _ hz, hez⟩

theorem depth_mem_interval {p : List (Vertex L)} {a : Fin 4} {d : ℕ}
    (h : p.IsChain (Adj L)) (ha : ∀ x ∈ p, InArm a x)
    {u v : Vertex L} (hu : u ∈ p) (hv : v ∈ p) (hud : depth u ≤ d) (hdv : d ≤ depth v) :
    ∃ w ∈ p, depth w = d := by
  obtain ⟨q, t, rfl⟩ := List.append_of_mem hu
  rcases List.mem_append.mp hv with hv | hv
  · have hr : (u :: q.reverse).IsChain (Adj L) := by
      have hsplit : (q ++ [u] ++ t).IsChain (Adj L) := by
        simpa only [List.append_assoc, List.singleton_append] using h
      have he := hsplit.left_of_append
      have he' : (q ++ [u]).reverse.IsChain (Adj L) :=
        List.isChain_reverse.mpr (he.imp (fun {_ _} hz => (graph L).symm.symm _ _ hz))
      simpa using he'
    have ha' : ∀ x ∈ u :: q.reverse, InArm a x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha x (by simp)
      · exact ha x (List.mem_append_left _ (List.mem_reverse.mp hx))
    obtain ⟨w, hw, he⟩ := chain_hits_threshold hr ha' hud
      (List.mem_cons_of_mem _ (List.mem_reverse.mpr hv)) hdv
    refine ⟨w, ?_, he⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · simp
    · exact List.mem_append_left _ (List.mem_reverse.mp hw)
  · obtain ⟨w, hw, he⟩ := chain_hits_threshold h.right_of_append
      (fun x hx => ha x (List.mem_append_right _ hx)) hud hv hdv
    exact ⟨w, List.mem_append_right _ hw, he⟩


/-- Every root-free simple path contains every depth in its occupied interval. -/
theorem arm_path_interval {p : List (Vertex L)} (h : IsPath p) (hp : p ≠ [])
    (hn : root ∉ p) :
    ∃ a : Fin 4, ∃ s : ℕ, s + p.length ≤ L a ∧
      ∀ d, ∀ hd : d < L a, s ≤ d → d < s + p.length → tip a d hd ∈ p := by
  classical
  cases p with
  | nil => exact (hp rfl).elim
  | cons x p =>
    cases x with
    | none => exact (hn (by simp)).elim
    | some x =>
      let q : List (Vertex L) := some x :: p
      let a := x.1
      have ha : ∀ v ∈ q, InArm a v :=
        chain_same_arm h.2 rfl (fun hv => hn (List.mem_cons_of_mem _ hv))
      let D := q.toFinset.image depth
      have hD : D.Nonempty := ⟨depth (some x), Finset.mem_image.mpr ⟨some x, by simp [q], rfl⟩⟩
      let s := D.min' hD
      let t := D.max' hD
      have hs := Finset.min'_mem D hD
      have ht := Finset.max'_mem D hD
      obtain ⟨u, hu, hus⟩ := Finset.mem_image.mp hs
      obtain ⟨v, hv, hvt⟩ := Finset.mem_image.mp ht
      change depth u = s at hus
      change depth v = t at hvt
      have hlen : q.length ≤ t + 1 - s := by
        have hinj : Set.InjOn depth (↑q.toFinset : Set (Vertex L)) := by
          intro y hy z hz he
          have hay := ha y (List.mem_toFinset.mp hy)
          have haz := ha z (List.mem_toFinset.mp hz)
          cases y with
          | none => exact hay.elim
          | some y =>
            cases z with
            | none => exact haz.elim
            | some z =>
              obtain ⟨ay, y⟩ := y
              obtain ⟨az, z⟩ := z
              change ay = a at hay
              change az = a at haz
              subst ay
              subst az
              exact congrArg (fun i : Fin (L a) => (some ⟨a, i⟩ : Vertex L)) (Fin.ext he)
        have hcard : D.card = q.length := by
          change (q.toFinset.image depth).card = q.length
          rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup h.1]
        have hsub : D ⊆ Finset.Icc s t := by
          intro d hd
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hd, Finset.le_max' _ _ hd⟩
        have hc := Finset.card_le_card hsub
        rwa [Nat.card_Icc, hcard] at hc
      have htL : t < L a := by
        have hAv := ha v (List.mem_toFinset.mp hv)
        rw [← hvt]
        cases v with
        | none => exact hAv.elim
        | some w =>
          obtain ⟨b, i⟩ := w
          change b = a at hAv
          subst b
          exact i.isLt
      have hst : s ≤ t := Finset.min'_le D t ht
      change q.length ≤ t + 1 - s at hlen
      refine ⟨a, s, by change s + q.length ≤ L a; omega, ?_⟩
      intro d hd hsd hdl
      change d < s + q.length at hdl
      obtain ⟨w, hw, he⟩ := depth_mem_interval (d := d) h.2 ha (List.mem_toFinset.mp hu)
        (List.mem_toFinset.mp hv) (by omega) (by omega)
      have hAw := ha w hw
      cases w with
      | none => exact hAw.elim
      | some w =>
        obtain ⟨b, ⟨j, hj⟩⟩ := w
        change b = a at hAw
        change j = d at he
        subst b
        subst j
        exact hw

/-- A cover test in terms of internal intervals and empty prefixes meeting the center. -/
theorem cover_iff_intervals_prefixes {k : ℕ} (hk : 2 ≤ k) (S : Finset (Vertex L)) :
    Cover k S ↔
      (∀ a : Fin 4, ∀ s, s + k ≤ L a →
        ∃ d, ∃ hd : d < L a, s ≤ d ∧ d < s + k ∧ tip a d hd ∈ S) ∧
      (root ∉ S → ∀ a b : Fin 4, a ≠ b → ∀ m n, m ≤ L a → n ≤ L b →
        k ≤ m + 1 + n →
        (∃ d, ∃ hd : d < L a, d < m ∧ tip a d hd ∈ S) ∨
        (∃ d, ∃ hd : d < L b, d < n ∧ tip b d hd ∈ S)) := by
  constructor
  · intro h
    constructor
    · intro a s hlen
      obtain ⟨v, hv, hS⟩ := h _ (segment_path a s k hlen) (by simp)
      obtain ⟨d, hd, hsd, hdl, rfl⟩ := mem_segment.mp hv
      exact ⟨d, hd, hsd, hdl, hS⟩
    · intro hroot a b hab m n hm hn hlen
      have hp := through_root_path a b hab m n hm hn
      obtain ⟨v, hv, hS⟩ := h _ hp
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen)
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨d, hd, _, hdm, rfl⟩ := mem_segment.mp (List.mem_reverse.mp hv)
        exact Or.inl ⟨d, hd, by omega, hS⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact (hroot hS).elim
        · obtain ⟨d, hd, _, hdn, rfl⟩ := mem_segment.mp hv
          exact Or.inr ⟨d, hd, by omega, hS⟩
  · rintro ⟨hinterval, hprefix⟩ p hp hlen
    classical
    by_cases hroot : root ∈ p
    · by_cases hrS : root ∈ S
      · exact ⟨root, hroot, hrS⟩
      obtain ⟨q, t, rfl⟩ := List.append_of_mem hroot
      have ht : IsPath (root :: t) :=
        ⟨hp.1.sublist (List.sublist_append_right q _), hp.2.right_of_append⟩
      have hsplit : IsPath ((q ++ [root]) ++ t) := by
        simpa only [List.append_assoc, List.singleton_append] using hp
      have hq : IsPath (root :: q.reverse) := by
        have hr := path_reverse (p := q ++ [root])
          ⟨hsplit.1.sublist (List.sublist_append_left _ t), hsplit.2.left_of_append⟩
        simpa using hr
      by_cases hqn : q = []
      · subst q
        have htn : t ≠ [] := by
          intro he
          simp [he] at hlen
          omega
        obtain ⟨b, hb, hbt⟩ := root_prefix ht htn
        let a : Fin 4 := if b = 0 then 1 else 0
        have hab : a ≠ b := by
          by_cases hh : b = 0
          · simp [a, hh]
          · simpa [a, hh] using Ne.symm hh
        rcases hprefix hrS a b hab 0 t.length (Nat.zero_le _) hb
          (by simpa [Nat.add_comm] using hlen) with hh | hh
        · obtain ⟨d, _, hd, _⟩ := hh
          omega
        · obtain ⟨d, hd, hdt, hS⟩ := hh
          exact ⟨_, by simpa using List.mem_cons_of_mem root (hbt d hd hdt), hS⟩
      · obtain ⟨a, ha, haq⟩ := root_prefix hq (by simpa using hqn)
        by_cases htn : t = []
        · subst t
          let b : Fin 4 := if a = 0 then 1 else 0
          have hab : a ≠ b := by
            by_cases hh : a = 0 <;> simp [b, hh]
          rcases hprefix hrS a b hab q.length 0 (by simpa using ha) (Nat.zero_le _)
            (by simpa using hlen) with hh | hh
          · obtain ⟨d, hd, hdq, hS⟩ := hh
            have hmem := haq d hd (by simpa using hdq)
            exact ⟨_, List.mem_append_left _ (List.mem_reverse.mp hmem), hS⟩
          · obtain ⟨d, _, hd, _⟩ := hh
            omega
        · obtain ⟨b, hb, hbt⟩ := root_prefix ht htn
          have hab : a ≠ b := by
            intro he
            subst b
            have hql : 0 < q.reverse.length := by
              simpa using List.length_pos_iff.mpr hqn
            have htl := List.length_pos_iff.mpr htn
            have hqa := List.mem_reverse.mp (haq 0 (by omega) hql)
            have htb := hbt 0 (by omega) htl
            exact (List.nodup_append.mp hp.1).2.2 _ hqa _
              (List.mem_cons_of_mem _ htb) rfl
          rcases hprefix hrS a b hab q.length t.length (by simpa using ha) hb
            (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen) with hh | hh
          · obtain ⟨d, hd, hdq, hS⟩ := hh
            have hm := List.mem_reverse.mp (haq d hd (by simpa using hdq))
            exact ⟨_, List.mem_append_left _ hm, hS⟩
          · obtain ⟨d, hd, hdt, hS⟩ := hh
            exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (hbt d hd hdt)), hS⟩
    · have hpne : p ≠ [] := by
        intro he
        simp [he] at hlen
        omega
      obtain ⟨a, s, hs, hp'⟩ := arm_path_interval hp hpne hroot
      obtain ⟨d, hd, hsd, hdl, hS⟩ := hinterval a s (by omega)
      exact ⟨_, hp' d hd hsd (by omega), hS⟩

end PathCoverDetours
