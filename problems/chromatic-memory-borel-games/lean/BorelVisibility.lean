import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace BorelVisibility

variable {A O M : Type*}

/-- The side information is selected after the hidden symbol has been stored. -/
structure RoundInput (R : A → O → Prop) where
  hidden : A
  side : O
  compatible : R hidden side

/-- Observations retained outside the controller's memory. -/
structure PublicRound (A O : Type*) where
  side : O
  echo : A
  challenge : A

/-- Both the hidden and public fields of a round. -/
structure Round (A O : Type*) extends PublicRound A O where
  hidden : A

/-- A controller state at the start of a round. -/
structure State (A O M : Type*) where
  history : List (PublicRound A O)
  memory : M

/-- The whole public past is permitted, including the clock. The store update
sees the hidden symbol. The echo receives the updated memory and side information. -/
structure Controller (A O M : Type*) where
  initial : M
  store : List (PublicRound A O) → M → A → M
  echo : List (PublicRound A O) → M → O → A
  update : List (PublicRound A O) → M → PublicRound A O → M

variable {R : A → O → Prop}

/-- Adam chooses the challenge after observing the echo. -/
structure Opponent (R : A → O → Prop) (M : Type*) where
  input : State A O M → RoundInput R
  challenge : State A O M → RoundInput R → A → A

def Controller.round (C : Controller A O M) (D : Opponent R M)
    (s : State A O M) : Round A O :=
  let x := D.input s
  let e := C.echo s.history (C.store s.history s.memory x.hidden) x.side
  ⟨⟨x.side, e, D.challenge s x e⟩, x.hidden⟩

def Controller.step (C : Controller A O M) (D : Opponent R M)
    (s : State A O M) : State A O M :=
  let p := (C.round D s).toPublicRound
  let stored := C.store s.history s.memory (D.input s).hidden
  ⟨s.history ++ [p], C.update s.history stored p⟩

def Controller.state (C : Controller A O M) (D : Opponent R M) (n : ℕ) : State A O M :=
  Nat.rec (motive := fun _ => State A O M) ⟨[], C.initial⟩ (fun _ s => C.step D s) n

def Controller.play (C : Controller A O M) (D : Opponent R M) (n : ℕ) : Round A O :=
  C.round D (C.state D n)

def infinitelyOften (p : ℕ → Prop) : Prop :=
  ∀ n, ∃ t ≥ n, p t

def eveWins (p : ℕ → Round A O) : Prop :=
  (infinitelyOften fun n => (p n).challenge = (p n).hidden) ↔
    (infinitelyOften fun n => (p n).challenge = (p n).echo)

def Controller.wins (C : Controller A O M) (R : A → O → Prop) : Prop :=
  ∀ D : Opponent R M, eveWins (C.play D)

/-- Two distinct symbols conflict when both are possible at the same observed value. -/
def conflictGraph (R : A → O → Prop) : SimpleGraph A where
  Adj a b := a ≠ b ∧ ∃ o, R a o ∧ R b o
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, by
    obtain ⟨o, ha, hb⟩ := h.2
    exact ⟨o, hb, ha⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def ProperCode (R : A → O → Prop) (code : A → M) : Prop :=
  ∀ ⦃a b⦄, (conflictGraph R).Adj a b → code a ≠ code b

theorem code_correct_iff [Nonempty A] (code : A → M) :
    ProperCode R code ↔ ∃ echo : M → O → A, ∀ a o, R a o → echo (code a) o = a := by
  classical
  constructor
  · intro proper
    let echo (m : M) (o : O) : A :=
      if h : ∃ a, R a o ∧ code a = m then h.choose else Classical.choice inferInstance
    refine ⟨echo, ?_⟩
    intro a o ha
    have hex : ∃ b, R b o ∧ code b = code a := ⟨a, ha, rfl⟩
    change (if h : ∃ b, R b o ∧ code b = code a then h.choose
      else Classical.choice inferInstance) = a
    rw [dif_pos hex]
    by_contra ne
    exact proper ⟨ne, o, hex.choose_spec.1, ha⟩ hex.choose_spec.2
  · rintro ⟨echo, h⟩ a b ⟨ne, o, ha, hb⟩ eq
    exact ne ((h a o ha).symm.trans (eq ▸ h b o hb))

private theorem eveWins_of_echo (p : ℕ → Round A O)
    (h : ∀ n, (p n).echo = (p n).hidden) : eveWins p := by
  unfold eveWins
  simp only [h]

private theorem not_eveWins_of_spoiled (p : ℕ → Round A O)
    (hc : ∀ n, (p n).challenge = (p n).hidden)
    (he : ∀ n, (p n).challenge ≠ (p n).echo) : ¬eveWins p := by
  intro h
  have hin : infinitelyOften fun n => (p n).challenge = (p n).hidden :=
    fun n => ⟨n, le_rfl, hc n⟩
  obtain ⟨n, _, hn⟩ := h.mp hin 0
  exact he n hn

theorem winning_controller_of_code [Nonempty A] (code : A → M)
    (proper : ProperCode R code) : ∃ C : Controller A O M, C.wins R := by
  obtain ⟨echo, h⟩ := code_correct_iff code |>.mp proper
  let C : Controller A O M :=
    ⟨code (Classical.choice inferInstance), fun _ _ a => code a,
      fun _ m o => echo m o, fun _ m _ => m⟩
  refine ⟨C, fun D => eveWins_of_echo _ ?_⟩
  intro n
  exact h (D.input (C.state D n)).hidden (D.input (C.state D n)).side
    (D.input (C.state D n)).compatible

private theorem failed_store_has_bad_input (C : Controller A O M) (s : State A O M)
    (h : ¬ProperCode R (C.store s.history s.memory)) :
    ∃ x : RoundInput R,
      C.echo s.history (C.store s.history s.memory x.hidden) x.side ≠ x.hidden := by
  classical
  by_contra hnone
  push Not at hnone
  apply h
  intro a b hab same
  obtain ⟨ne, o, ha, hb⟩ := hab
  have heqa := hnone ⟨a, o, ha⟩
  have heqb := hnone ⟨b, o, hb⟩
  change C.echo s.history (C.store s.history s.memory a) o = a at heqa
  change C.echo s.history (C.store s.history s.memory b) o = b at heqb
  rw [same] at heqa
  exact ne (heqa.symm.trans heqb)

/-- Every round can be spoiled, even if the store map changes with the public history. -/
theorem everywhere_spoiler (C : Controller A O M)
    (h : ¬∃ code : A → M, ProperCode R code) :
    ∃ D : Opponent R M, ∀ n,
      (C.play D n).challenge = (C.play D n).hidden ∧
        (C.play D n).challenge ≠ (C.play D n).echo := by
  classical
  have hex (s : State A O M) := failed_store_has_bad_input C s
    (fun hs => h ⟨C.store s.history s.memory, hs⟩)
  let D : Opponent R M := ⟨fun s => (hex s).choose, fun _ x _ => x.hidden⟩
  refine ⟨D, fun n => ⟨rfl, ?_⟩⟩
  exact Ne.symm (hex (C.state D n)).choose_spec

theorem winning_controller_iff_code [Nonempty A] :
    (∃ C : Controller A O M, C.wins R) ↔ ∃ code : A → M, ProperCode R code := by
  classical
  constructor
  · rintro ⟨C, hC⟩
    by_contra hn
    obtain ⟨D, hD⟩ := everywhere_spoiler C hn
    exact not_eveWins_of_spoiled _ (fun n => (hD n).1) (fun n => (hD n).2) (hC D)
  · rintro ⟨code, h⟩
    exact winning_controller_of_code code h

theorem winning_controller_iff_colorable [Nonempty A] (k : ℕ) :
    (∃ C : Controller A O (Fin k), C.wins R) ↔ (conflictGraph R).Colorable k := by
  rw [winning_controller_iff_code]
  constructor
  · rintro ⟨code, h⟩
    exact ⟨SimpleGraph.Coloring.mk code (fun {a b} adj => @h a b adj)⟩
  · rintro ⟨c⟩
    exact ⟨c, fun {_ _} adj => c.valid adj⟩

/-- The chromatic threshold for the explicit observation relation. -/
theorem winning_controller_iff_chromatic_le [Nonempty A] (k : ℕ) :
    (∃ C : Controller A O (Fin k), C.wins R) ↔ (conflictGraph R).chromaticNumber ≤ k :=
  (winning_controller_iff_colorable k).trans SimpleGraph.chromaticNumber_le_iff_colorable.symm

def graphRelation (G : SimpleGraph A) (a : A) : A ⊕ (A × A) → Prop
  | .inl b => a = b
  | .inr (b, c) => G.Adj b c ∧ (a = b ∨ a = c)

theorem graphRelation_total (G : SimpleGraph A) (a : A) :
    ∃ o, graphRelation G a o :=
  ⟨.inl a, rfl⟩

theorem conflictGraph_graphRelation (G : SimpleGraph A) :
    conflictGraph (graphRelation G) = G := by
  ext a b
  constructor
  · rintro ⟨hne, o, ha, hb⟩
    cases o with
    | inl x => exact False.elim (hne (ha.trans hb.symm))
    | inr p =>
      rcases p with ⟨x, y⟩
      obtain ⟨hxy, hax | hay⟩ := ha
      · obtain ⟨_, hbx | hby⟩ := hb
        · exact False.elim (hne (hax.trans hbx.symm))
        · exact hax.symm ▸ hby.symm ▸ hxy
      · obtain ⟨_, hbx | hby⟩ := hb
        · exact hay.symm ▸ hbx.symm ▸ G.symm.symm x y hxy
        · exact False.elim (hne (hay.trans hby.symm))
  · intro h
    exact ⟨G.ne_of_adj h, .inr (a, b), ⟨h, Or.inl rfl⟩, ⟨h, Or.inr rfl⟩⟩

open Classical in
theorem graphRelation_fiber_bound [Fintype A] (G : SimpleGraph A) (o : A ⊕ (A × A)) :
    Fintype.card {a // graphRelation G a o} ≤ 2 := by
  classical
  cases o with
  | inl x =>
    have hinj : Function.Injective (fun _ : {a // graphRelation G a (.inl x)} => false) := by
      intro a b _
      exact Subtype.ext (a.property.trans b.property.symm)
    simpa using Fintype.card_le_of_injective _ hinj
  | inr p =>
    rcases p with ⟨x, y⟩
    let code (a : {a // graphRelation G a (.inr (x, y))}) := decide (a.val = x)
    have hinj : Function.Injective code := by
      intro a b eq
      apply Subtype.ext
      have hax : a.val = x ↔ b.val = x := by
        change decide (a.val = x) = decide (b.val = x) at eq
        rw [← decide_eq_true_eq (p := a.val = x), ← decide_eq_true_eq (p := b.val = x), eq]
      rcases a.property.2 with ha | ha
      · exact ha.trans (hax.mp ha).symm
      · rcases b.property.2 with hb | hb
        · exact (hax.mpr hb).trans hb.symm
        · exact ha.trans hb.symm
    simpa using Fintype.card_le_of_injective _ hinj

theorem graph_memory_iff_colorable [Nonempty A] (G : SimpleGraph A) (k : ℕ) :
    (∃ C : Controller A (A ⊕ (A × A)) (Fin k), C.wins (graphRelation G)) ↔ G.Colorable k := by
  rw [winning_controller_iff_colorable, conflictGraph_graphRelation]

def functionRelation (f : A → O) (a : A) (o : O) : Prop := f a = o

open Classical in
theorem function_memory_iff_fiber_bound [Nonempty A] [Fintype A] (f : A → O) (k : ℕ) :
    (∃ C : Controller A O (Fin k), C.wins (functionRelation f)) ↔
      ∀ o, Fintype.card {a // f a = o} ≤ k := by
  classical
  rw [winning_controller_iff_code]
  constructor
  · rintro ⟨code, h⟩ o
    have hinj : Function.Injective (fun a : {a // f a = o} => code a.val) := by
      intro a b eq
      apply Subtype.ext
      by_contra hn
      exact h ⟨hn, o, a.property, b.property⟩ eq
    simpa using Fintype.card_le_of_injective _ hinj
  · intro h
    let codeAt (o : O) (a : {b // f b = o}) : Fin k :=
      Fin.castLE (h o) (Fintype.equivFin _ a)
    have injectiveAt (o : O) : Function.Injective (codeAt o) :=
      (Fin.castLE_injective (h o)).comp (Fintype.equivFin _).injective
    let code (a : A) := codeAt (f a) ⟨a, rfl⟩
    have code_eq (a : A) (o : O) (ha : f a = o) : code a = codeAt o ⟨a, ha⟩ := by
      subst o
      rfl
    refine ⟨code, ?_⟩
    intro a b hab eq
    obtain ⟨ne, o, ha, hb⟩ := hab
    have same := (code_eq a o ha).symm.trans (eq.trans (code_eq b o hb))
    exact ne (congrArg Subtype.val (injectiveAt o same))


theorem graph_memory_iff_chromatic_le [Nonempty A] (G : SimpleGraph A) (k : ℕ) :
    (∃ C : Controller A (A ⊕ (A × A)) (Fin k), C.wins (graphRelation G)) ↔
      G.chromaticNumber ≤ k :=
  (graph_memory_iff_colorable G k).trans SimpleGraph.chromaticNumber_le_iff_colorable.symm

theorem pairwise_ambiguity_memory [Nonempty A] [Fintype A] (k : ℕ) :
    (∃ C : Controller A (A ⊕ (A × A)) (Fin k), C.wins (graphRelation ⊤)) ↔
      Fintype.card A ≤ k := by
  rw [graph_memory_iff_colorable]
  constructor
  · rintro ⟨c⟩
    have inj : Function.Injective c := by
      intro a b h
      by_contra ne
      exact c.valid (show (⊤ : SimpleGraph A).Adj a b from ne) h
    simpa using Fintype.card_le_of_injective _ inj
  · intro h
    let code := Fin.castLE h ∘ Fintype.equivFin A
    have inj : Function.Injective code :=
      (Fin.castLE_injective h).comp (Fintype.equivFin A).injective
    refine ⟨SimpleGraph.Coloring.mk code (fun {_ _} adj same => ?_)⟩
    exact adj (inj same)

/-- A play without an observation restriction can echo at each round. -/
theorem full_information_win (p : ℕ → Round A O) (h : ∀ n, (p n).echo = (p n).hidden) :
    eveWins p :=
  eveWins_of_echo p h

/-- Binary blocks for the two finite alphabets. -/
structure BinaryCode (X : Type*) (d : ℕ) where
  encode : X → Fin d → Bool
  injective : Function.Injective encode

def blockBranch {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (t : ℕ) : Bool :=
  let r := p (t / (a + 1 + o + a + a))
  let i := t % (a + 1 + o + a + a)
  have hi : i < a + 1 + o + a + a := Nat.mod_lt _ (by omega)
  if h : i < a then ca.encode r.hidden ⟨i, h⟩
  else if hm : i = a then false
  else if h : i < a + 1 + o then co.encode r.side ⟨i - (a + 1), by omega⟩
  else if h : i < a + 1 + o + a then ca.encode r.echo ⟨i - (a + 1 + o), by omega⟩
  else ca.encode r.challenge ⟨i - (a + 1 + o + a), by omega⟩

/-- Only the last edge of each block can have priority 2. -/
def priorityTwo (a o : ℕ) (p : ℕ → Round A O) (t : ℕ) : Prop :=
  t % (a + 1 + o + a + a) = a + 1 + o + a + a - 1 ∧
    (p (t / (a + 1 + o + a + a))).challenge =
      (p (t / (a + 1 + o + a + a))).hidden

def echoMatchesChallenge (a o : ℕ) (x : ℕ → Bool) (r : ℕ) : Prop :=
  ∀ i : Fin a, x ((a + 1 + o + a + a) * r + (a + 1 + o) + i.val) =
    x ((a + 1 + o + a + a) * r + (a + 1 + o + a) + i.val)

private theorem block_index {L r i : ℕ} (h : i < L) :
    (L * r + i) / L = r ∧ (L * r + i) % L = i := by
  have hL : 0 < L := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem blockBranch_echo {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (r : ℕ) (i : Fin a) :
    blockBranch ca co p ((a + 1 + o + a + a) * r + (a + 1 + o) + i.val) =
      ca.encode (p r).echo i := by
  rw [Nat.add_assoc]
  have h := block_index (r := r) (L := a + 1 + o + a + a)
    (i := a + 1 + o + i.val) (by omega)
  unfold blockBranch
  simp only [h.1, h.2]
  have hfirst : ¬a + 1 + o + i.val < a := by omega
  have hmark : a + 1 + o + i.val ≠ a := by omega
  have hside : ¬a + 1 + o + i.val < a + 1 + o := by omega
  have hecho : a + 1 + o + i.val < a + 1 + o + a := by omega
  simp [hfirst, hmark, hside, hecho, Fin.eta]

theorem blockBranch_challenge {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (r : ℕ) (i : Fin a) :
    blockBranch ca co p ((a + 1 + o + a + a) * r + (a + 1 + o + a) + i.val) =
      ca.encode (p r).challenge i := by
  rw [Nat.add_assoc]
  have h := block_index (r := r) (L := a + 1 + o + a + a)
    (i := a + 1 + o + a + i.val) (by omega)
  unfold blockBranch
  simp only [h.1, h.2]
  have hfirst : ¬a + 1 + o + a + i.val < a := by omega
  have hmark : a + 1 + o + a + i.val ≠ a := by omega
  have hside : ¬a + 1 + o + a + i.val < a + 1 + o := by omega
  have hecho : ¬a + 1 + o + a + i.val < a + 1 + o + a := by omega
  simp [hfirst, hmark, hside, hecho, Fin.eta]

theorem echo_matches_on_blocks {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (r : ℕ) :
    echoMatchesChallenge a o (blockBranch ca co p) r ↔ (p r).challenge = (p r).echo := by
  unfold echoMatchesChallenge
  simp only [blockBranch_echo, blockBranch_challenge]
  constructor
  · intro h
    exact ca.injective (funext fun i => (h i).symm)
  · intro h i
    rw [h]

private theorem recurring_on_block_ends {L : ℕ} (pos : 0 < L) (P : ℕ → Prop) :
    (infinitelyOften fun t => t % L = L - 1 ∧ P (t / L)) ↔ infinitelyOften P := by
  constructor
  · intro h n
    obtain ⟨t, ht, _, hp⟩ := h (L * n)
    exact ⟨t / L, (Nat.le_div_iff_mul_le pos).2 (Nat.mul_comm _ _ ▸ ht), hp⟩
  · intro h n
    obtain ⟨r, hr, hp⟩ := h n
    have hi : L - 1 < L := by omega
    have ht := block_index (r := r) hi
    refine ⟨L * r + (L - 1), ?_, ht.2, by simpa only [ht.1] using hp⟩
    exact hr.trans (le_trans (Nat.le_mul_of_pos_left _ pos) (Nat.le_add_right _ _))

theorem block_objective_iff {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) :
    ((infinitelyOften (priorityTwo a o p)) ↔
      infinitelyOften (echoMatchesChallenge a o (blockBranch ca co p))) ↔ eveWins p := by
  unfold eveWins priorityTwo
  have recur := recurring_on_block_ends (L := a + 1 + o + a + a)
    (by omega) (fun n => (p n).challenge = (p n).hidden)
  rw [recur]
  have observed : (infinitelyOften (echoMatchesChallenge a o (blockBranch ca co p))) ↔
      (infinitelyOften fun n => (p n).challenge = (p n).echo) := by
    unfold infinitelyOften
    exact forall_congr' fun n => exists_congr fun t =>
      and_congr_right fun _ => echo_matches_on_blocks ca co p t
  rw [observed]

/-- Branch sets from equality of two designated finite blocks are Borel. -/
theorem measurable_echo_branch_set (a o : ℕ) :
    MeasurableSet {x : ℕ → Bool | infinitelyOften (echoMatchesChallenge a o x)} := by
  have hb (r : ℕ) : MeasurableSet {x : ℕ → Bool | echoMatchesChallenge a o x r} := by
    rw [show {x : ℕ → Bool | echoMatchesChallenge a o x r} =
      ⋂ i : Fin a, {x : ℕ → Bool |
        x ((a + 1 + o + a + a) * r + (a + 1 + o) + i.val) =
          x ((a + 1 + o + a + a) * r + (a + 1 + o + a) + i.val)} by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, echoMatchesChallenge]]
    exact MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  rw [show {x : ℕ → Bool | infinitelyOften (echoMatchesChallenge a o x)} =
    ⋂ n : ℕ, ⋃ t : {t : ℕ // n ≤ t}, {x : ℕ → Bool | echoMatchesChallenge a o x t.val} by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, infinitelyOften]
    constructor
    · intro h n
      obtain ⟨t, hnt, hp⟩ := h n
      exact ⟨⟨t, hnt⟩, hp⟩
    · intro h n
      obtain ⟨⟨t, hnt⟩, hp⟩ := h n
      exact ⟨t, hnt, hp⟩]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun t => hb t.val


open Classical in
noncomputable def BinaryCode.ofFintype (X : Type*) [Fintype X] :
    BinaryCode X (Fintype.card X) where
  encode x i := decide (i = Fintype.equivFin X x)
  injective := by
    intro x y eq
    apply (Fintype.equivFin X).injective
    have same := congrFun eq (Fintype.equivFin X x)
    simpa using same.symm

def branchPrefix (x : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => x i.val

theorem branchPrefix_length (x : ℕ → Bool) (n : ℕ) :
    (branchPrefix x n).length = n :=
  List.length_ofFn

theorem branchPrefix_child (x : ℕ → Bool) (n : ℕ) :
    branchPrefix x (n + 1) = branchPrefix x n ++ [x n] := by
  rw [branchPrefix, List.ofFn_succ', List.concat_eq_append]
  rfl

theorem branchPrefix_get (x : ℕ → Bool) {n t : ℕ} (h : t < n) :
    (branchPrefix x n)[t]'(by simpa [branchPrefix_length] using h) = x t := by
  simp [branchPrefix]

/-- Any report computed from a fixed finite address is measurable on the branch space. -/
theorem measurable_address_report {Z : Type*} [MeasurableSpace Z]
    (report : List Bool → Z) (n : ℕ) :
    Measurable (fun x : ℕ → Bool => report (branchPrefix x n)) := by
  let readBits (x : ℕ → Bool) (i : Fin n) := x i.val
  have hread : Measurable readBits :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  exact (measurable_of_countable (fun bits : Fin n → Bool => report (List.ofFn bits))).comp hread

/-- The entire stream of finite-address reports is measurable for the product sigma algebra. -/
theorem measurable_address_report_stream {Z : Type*} [MeasurableSpace Z]
    (report : ℕ → List Bool → Z) :
    Measurable (fun (x : ℕ → Bool) n => report n (branchPrefix x n)) :=
  measurable_pi_lambda _ fun n => measurable_address_report (report n) n

theorem blockBranch_hidden {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (r : ℕ) (i : Fin a) :
    blockBranch ca co p ((a + 1 + o + a + a) * r + i.val) = ca.encode (p r).hidden i := by
  have h := block_index (r := r) (L := a + 1 + o + a + a) (i := i.val) (by omega)
  have hi := i.isLt
  simp [blockBranch, h.1, h.2, hi, Fin.eta]

private theorem hidden_before_echo {a o : ℕ} (v : List Bool) (h : a + 1 + o ≤
    v.length % (a + 1 + o + a + a)) (j : Fin a) :
    (a + 1 + o + a + a) * (v.length / (a + 1 + o + a + a)) + j.val < v.length := by
  have decomposition := Nat.div_add_mod v.length (a + 1 + o + a + a)
  have hj := j.isLt
  omega

private theorem echo_bit_index {a o : ℕ} (v : List Bool)
    (hs : a + 1 + o ≤ v.length % (a + 1 + o + a + a))
    (h : v.length % (a + 1 + o + a + a) < a + 1 + o + a) :
    v.length % (a + 1 + o + a + a) - (a + 1 + o) < a := by
  omega

/-- On echo positions, recover the hidden word from the node address and emit its next bit. -/
def positionalBit (a o : ℕ) (v : List Bool) : Bool :=
  let L := a + 1 + o + a + a
  let i := v.length % L
  if hstart : a + 1 + o ≤ i then
    if hend : i < a + 1 + o + a then
      let j : Fin a := ⟨i - (a + 1 + o), echo_bit_index v hstart hend⟩
      v[L * (v.length / L) + j.val]'(hidden_before_echo v hstart j)
    else false
  else false

theorem positionalBit_at_echo {a o : ℕ} (x : ℕ → Bool) (r : ℕ) (j : Fin a) :
    positionalBit a o (branchPrefix x ((a + 1 + o + a + a) * r + (a + 1 + o) + j.val)) =
      x ((a + 1 + o + a + a) * r + j.val) := by
  rw [Nat.add_assoc]
  have h := block_index (r := r) (L := a + 1 + o + a + a)
    (i := a + 1 + o + j.val) (by omega)
  unfold positionalBit
  simp only [branchPrefix_length, h.1, h.2]
  have hstart : a + 1 + o ≤ a + 1 + o + j.val := Nat.le_add_right _ _
  have hend : a + 1 + o + j.val < a + 1 + o + a := by omega
  simp only [hstart, hend, dif_pos, Nat.add_sub_cancel_left]
  exact branchPrefix_get _ (by omega)

theorem positional_echo_wins {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O)
    (follows : ∀ r (i : Fin a), ca.encode (p r).echo i =
      positionalBit a o (branchPrefix (blockBranch ca co p)
        ((a + 1 + o + a + a) * r + (a + 1 + o) + i.val))) : eveWins p := by
  apply eveWins_of_echo
  intro r
  apply ca.injective
  funext i
  rw [follows, positionalBit_at_echo, blockBranch_hidden]

/-- The one-state arena consists of legal child edges between prefixes of encoded plays. -/
def legalEdge (R : A → O → Prop) {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (v w : List Bool) : Prop :=
  ∃ p : ℕ → Round A O, (∀ r, R (p r).hidden (p r).side) ∧
    ∃ n, v = branchPrefix (blockBranch ca co p) n ∧
      w = branchPrefix (blockBranch ca co p) (n + 1)

theorem legalEdge_is_child {a o : ℕ} {ca : BinaryCode A a} {co : BinaryCode O o}
    {v w : List Bool} (h : legalEdge R ca co v w) : ∃ b : Bool, w = v ++ [b] := by
  obtain ⟨p, _, n, rfl, rfl⟩ := h
  exact ⟨_, branchPrefix_child _ _⟩

theorem blockBranch_legal {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (h : ∀ r, R (p r).hidden (p r).side) (n : ℕ) :
    legalEdge R ca co (branchPrefix (blockBranch ca co p) n)
      (branchPrefix (blockBranch ca co p) (n + 1)) :=
  ⟨p, h, n, rfl, rfl⟩

theorem controller_branch_legal {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (C : Controller A O M) (D : Opponent R M) (n : ℕ) :
    legalEdge R ca co (branchPrefix (blockBranch ca co (C.play D)) n)
      (branchPrefix (blockBranch ca co (C.play D)) (n + 1)) :=
  blockBranch_legal ca co (C.play D)
    (fun r => (D.input (C.state D r)).compatible) n


private theorem blockBranch_at_round {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p q : ℕ → Round A O) {t : ℕ} (h : p (t / (a + 1 + o + a + a)) =
      q (t / (a + 1 + o + a + a))) :
    blockBranch ca co p t = blockBranch ca co q t := by
  unfold blockBranch
  rw [h]

/-- Every infinite legal path from the root has a compatible round decomposition. -/
theorem legal_path_decodes {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (x : ℕ → Bool)
    (h : ∀ n, legalEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1))) :
    ∃ p : ℕ → Round A O, (∀ r, R (p r).hidden (p r).side) ∧ blockBranch ca co p = x := by
  classical
  let L := a + 1 + o + a + a
  have pos : 0 < L := by omega
  have witness (r : ℕ) :
      ∃ p : ℕ → Round A O, (∀ i, R (p i).hidden (p i).side) ∧
        branchPrefix (blockBranch ca co p) (L * r + (L - 1) + 1) =
          branchPrefix x (L * r + (L - 1) + 1) := by
    obtain ⟨p, valid, n, hv, hw⟩ := h (L * r + (L - 1))
    have hn : L * r + (L - 1) = n := by
      simpa only [branchPrefix_length] using congrArg List.length hv
    exact ⟨p, valid, (hn.symm ▸ hw).symm⟩
  let p (r : ℕ) := (witness r).choose r
  refine ⟨p, fun r => (witness r).choose_spec.1 r, ?_⟩
  funext t
  let r := t / L
  have decomp : L * r + t % L = t := Nat.div_add_mod t L
  have ht : t < L * r + (L - 1) + 1 := by
    have hmod := Nat.mod_lt t pos
    omega
  have hp : blockBranch ca co p t = blockBranch ca co (witness r).choose t :=
    blockBranch_at_round ca co p _ rfl
  rw [hp]
  have same := congrArg (fun v : List Bool => v[t]?) (witness r).choose_spec.2
  have read (y : ℕ → Bool) : (branchPrefix y (L * r + (L - 1) + 1))[t]? = some (y t) := by
    rw [List.getElem?_eq_getElem (by simpa only [branchPrefix_length] using ht)]
    exact congrArg some (branchPrefix_get _ ht)
  rw [read, read] at same
  exact Option.some.inj same

/-- Recover the priority at the child using only that child's completed address. -/
def priorityTwoAtChild (a o : ℕ) (w : List Bool) : Prop :=
  let L := a + 1 + o + a + a
  w.length ≠ 0 ∧ w.length % L = 0 ∧
    ∀ i : Fin a, w[L * ((w.length - 1) / L) + i.val]? =
      w[L * ((w.length - 1) / L) + (a + 1 + o + a) + i.val]?

theorem priorityTwoAtChild_iff {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (t : ℕ) :
    priorityTwoAtChild a o (branchPrefix (blockBranch ca co p) (t + 1)) ↔
      priorityTwo a o p t := by
  let L := a + 1 + o + a + a
  have pos : 0 < L := by omega
  have decomp := Nat.div_add_mod t L
  have mod_lt := Nat.mod_lt t pos
  have marker : (t + 1) % L = 0 ↔ t % L = L - 1 := by
    rw [Nat.add_mod]
    by_cases one : L = 1
    · simp [one]
    · have h1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      by_cases last : t % L = L - 1
      · rw [last, Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self]
        simp
      · have lt : t % L + 1 < L := by omega
        rw [Nat.mod_eq_of_lt lt]
        omega
  unfold priorityTwoAtChild priorityTwo
  have succ_ne : t + 1 ≠ 0 := by omega
  simp only [branchPrefix_length, succ_ne, ne_eq, not_false_eq_true, true_and, Nat.add_sub_cancel]
  change (_ % L = 0 ∧ _) ↔ (t % L = L - 1 ∧ _)
  rw [marker]
  apply and_congr_right
  intro last
  have hn : L * (t / L) + L = t + 1 := by omega
  have read (k : ℕ) (h : k < L) :
      (branchPrefix (blockBranch ca co p) (t + 1))[L * (t / L) + k]? =
        some (blockBranch ca co p (L * (t / L) + k)) := by
    have hk : L * (t / L) + k < t + 1 := by omega
    rw [List.getElem?_eq_getElem (by simpa only [branchPrefix_length] using hk)]
    exact congrArg some (branchPrefix_get _ hk)
  constructor
  · intro h
    apply ca.injective
    funext i
    have hi := h i
    change (branchPrefix (blockBranch ca co p) (t + 1))[L * (t / L) + i.val]? =
      (branchPrefix (blockBranch ca co p) (t + 1))[L * (t / L) + (a + 1 + o + a) + i.val]?
      at hi
    rw [Nat.add_assoc, read _ (by omega), read _ (by omega), Option.some.injEq] at hi
    rw [blockBranch_hidden, ← Nat.add_assoc, blockBranch_challenge] at hi
    exact hi.symm
  · intro h i
    change (branchPrefix (blockBranch ca co p) (t + 1))[L * (t / L) + i.val]? =
      (branchPrefix (blockBranch ca co p) (t + 1))[L * (t / L) + (a + 1 + o + a) + i.val]?
    rw [Nat.add_assoc, read _ (by omega), read _ (by omega), Option.some.injEq]
    rw [blockBranch_hidden, ← Nat.add_assoc, blockBranch_challenge, h]

theorem full_address_positional_win {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (x : ℕ → Bool)
    (legal : ∀ n, legalEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1)))
    (follows : ∀ r (i : Fin a), x ((a + 1 + o + a + a) * r + (a + 1 + o) + i.val) =
      positionalBit a o (branchPrefix x ((a + 1 + o + a + a) * r + (a + 1 + o) + i.val))) :
    ((infinitelyOften fun t => priorityTwoAtChild a o (branchPrefix x (t + 1))) ↔
      infinitelyOften (echoMatchesChallenge a o x)) := by
  obtain ⟨p, _, rfl⟩ := legal_path_decodes ca co x legal
  have recurring :
      (infinitelyOften fun t => priorityTwoAtChild a o
        (branchPrefix (blockBranch ca co p) (t + 1))) ↔ infinitelyOften (priorityTwo a o p) := by
    unfold infinitelyOften
    exact forall_congr' fun n => exists_congr fun t =>
      and_congr_right fun _ => priorityTwoAtChild_iff ca co p t
  rw [recurring, block_objective_iff]
  apply positional_echo_wins ca co
  intro r i
  exact (blockBranch_echo ca co p r i).symm.trans (follows r i)

end BorelVisibility
