import BorelVisibility

namespace BorelVisibility

variable {A O M : Type*} {a o : ℕ} {R : A → O → Prop}

/-- The first specified number of bits of a code word. All uses inside a block are
at lengths bounded by the code width. -/
def wordPrefix {X : Type*} {d : ℕ} (c : BinaryCode X d) (x : X) (n : ℕ) : List Bool :=
  branchPrefix (fun i => if h : i < d then c.encode x ⟨i, h⟩ else false) n

@[simp] theorem wordPrefix_length {X : Type*} {d : ℕ} (c : BinaryCode X d) (x : X) (n : ℕ) :
    (wordPrefix c x n).length = n :=
  branchPrefix_length _ _

theorem wordPrefix_succ {X : Type*} {d : ℕ} (c : BinaryCode X d) (x : X) (i : Fin d) :
    wordPrefix c x (i.val + 1) = wordPrefix c x i.val ++ [c.encode x i] := by
  rw [wordPrefix, branchPrefix_child]
  simp [wordPrefix, i.isLt]

theorem wordPrefix_get {X : Type*} {d : ℕ} (c : BinaryCode X d) (x : X) (n : ℕ)
    (i : Fin d) (hi : i.val < n) :
    (wordPrefix c x n)[i.val]'(by simpa using hi) = c.encode x i := by
  unfold wordPrefix
  rw [branchPrefix_get _ hi]
  simp [i.isLt]

theorem wordPrefix_injective {X : Type*} {d : ℕ} (c : BinaryCode X d) :
    Function.Injective (fun x : X => wordPrefix c x d) := by
  intro x y h
  apply c.injective
  funext i
  have same := congrArg (fun w : List Bool => w[i.val]?) h
  simp only [List.getElem?_eq_getElem (by simpa only [wordPrefix_length] using i.isLt :
        i.val < (wordPrefix c x d).length),
    List.getElem?_eq_getElem (by simpa only [wordPrefix_length] using i.isLt :
      i.val < (wordPrefix c y d).length),
    wordPrefix_get c x d i i.isLt, wordPrefix_get c y d i i.isLt, Option.some.injEq] at same
  exact same

/-- Deterministic rules at the successive interfaces of a binary block. A step
after a public bit observes the prefix including that bit. A completed public
word can be decoded by injectivity. No rule sees the address or hidden bits, and
only the rule at the marker receives the hidden symbol. -/
structure BitController (A O M : Type*) (a : ℕ) where
  initial : M
  inputStep : List (PublicRound A O) → M → Fin a → M
  marker : List (PublicRound A O) → M → A → M
  sideStep : List (PublicRound A O) → M → List Bool → M
  echoBit : List (PublicRound A O) → M → O → List Bool → Bool
  echoStep : List (PublicRound A O) → M → O → List Bool → M
  challengeStep : List (PublicRound A O) → M → O → A → List Bool → M
  finish : List (PublicRound A O) → M → PublicRound A O → M

/-- An echo step always extends an admitted echo prefix. -/
def BitController.legal (B : BitController A O M a) (ca : BinaryCode A a) : Prop :=
  ∀ h m s (i : Fin a) w,
    (∃ e, w = wordPrefix ca e i.val) →
    ∃ e, w ++ [B.echoBit h m s w] = wordPrefix ca e (i.val + 1)

/-- Perform one update on each hidden-phase position and then deliver the marker. -/
def BitController.store (B : BitController A O M a) (h : List (PublicRound A O))
    (m : M) (x : A) : M :=
  B.marker h ((List.finRange a).foldl (B.inputStep h) m) x

/-- Feed the side bits in their physical order. -/
def BitController.readSide (B : BitController A O M a) (co : BinaryCode O o)
    (h : List (PublicRound A O)) (m : M) (s : O) : M :=
  (List.range o).foldl (fun state i => B.sideStep h state (wordPrefix co s (i + 1))) m

/-- Generate one echo bit and then process that newly observed prefix. The list
component is the supplied observation of the echo prefix. -/
def BitController.emitStep (B : BitController A O M a) (h : List (PublicRound A O))
    (s : O) (before : M × List Bool) : M × List Bool :=
  let next := before.2 ++ [B.echoBit h before.1 s before.2]
  (B.echoStep h before.1 s next, next)

/-- Simulate the echo on its observed prefixes without changing the state type. -/
def BitController.emit (B : BitController A O M a) (h : List (PublicRound A O))
    (m : M) (s : O) : ℕ → M × List Bool
  | 0 => (m, [])
  | n + 1 => B.emitStep h s (B.emit h m s n)

@[simp] theorem BitController.emit_length (B : BitController A O M a)
    (h : List (PublicRound A O)) (m : M) (s : O) (n : ℕ) :
    (B.emit h m s n).2.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [BitController.emit, BitController.emitStep, ih]

theorem BitController.emit_extends (B : BitController A O M a) (ca : BinaryCode A a)
    (legal : B.legal ca) (h : List (PublicRound A O)) (m : M) (s : O)
    (n : ℕ) (hn : n ≤ a) (x : A) :
    ∃ e, (B.emit h m s n).2 = wordPrefix ca e n := by
  induction n with
  | zero => exact ⟨x, rfl⟩
  | succ n ih =>
    exact legal h (B.emit h m s n).1 s ⟨n, by omega⟩ (B.emit h m s n).2
      (ih (by omega))

/-- Decode the lawfully generated echo, process the challenge bits, and finish
with the new public triple, in that order. The post-store state is the only
mutable state supplied to either the echo or the update. -/
noncomputable def BitController.toRound (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] (legal : B.legal ca) :
    Controller A O M where
  initial := B.initial
  store := B.store
  echo h m s := (B.emit_extends ca legal h (B.readSide co h m s) s a le_rfl
    (Classical.choice inferInstance)).choose
  update h m u :=
    let afterEcho := (B.emit h (B.readSide co h m u.side) u.side a).1
    let afterChallenge := (List.range a).foldl
      (fun state i => B.challengeStep h state u.side u.echo
        (wordPrefix ca u.challenge (i + 1))) afterEcho
    B.finish h afterChallenge u

theorem BitController.toRound_echo_prefix (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] (legal : B.legal ca)
    (h : List (PublicRound A O)) (m : M) (s : O) :
    (B.emit h (B.readSide co h m s) s a).2 = wordPrefix ca ((B.toRound ca co legal).echo h m s) a :=
  (B.emit_extends ca legal h (B.readSide co h m s) s a le_rfl
    (Classical.choice inferInstance)).choose_spec

/-- The observed echo transcript determines its updates at every bit. -/
def BitController.readEcho (B : BitController A O M a) (ca : BinaryCode A a)
    (h : List (PublicRound A O)) (m : M) (s : O) (e : A) : ℕ → M
  | 0 => m
  | n + 1 => B.echoStep h (B.readEcho ca h m s e n) s (wordPrefix ca e (n + 1))

/-- The per-bit rule agrees with the actual choice on each echo prefix. -/
def BitController.followsEcho (B : BitController A O M a) (ca : BinaryCode A a)
    (h : List (PublicRound A O)) (m : M) (s : O) (e : A) : Prop :=
  ∀ i : Fin a, B.echoBit h (B.readEcho ca h m s e i.val) s (wordPrefix ca e i.val) =
    ca.encode e i

theorem BitController.emit_eq_of_followsEcho (B : BitController A O M a)
    (ca : BinaryCode A a) {h : List (PublicRound A O)} {m : M} {s : O} {e : A}
    (hf : B.followsEcho ca h m s e) (n : ℕ) (hn : n ≤ a) :
    B.emit h m s n = (B.readEcho ca h m s e n, wordPrefix ca e n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin a := ⟨n, by omega⟩
    have hbit := hf i
    have hprefix := wordPrefix_succ ca e i
    change wordPrefix ca e (n + 1) = wordPrefix ca e n ++ [ca.encode e i] at hprefix
    change B.echoBit h (B.readEcho ca h m s e n) s (wordPrefix ca e n) = _ at hbit
    simp only [BitController.emit, ih (by omega : n ≤ a), BitController.emitStep,
      BitController.readEcho, hbit]
    rw [hprefix]

/-- Conversely, a generated complete word fixes every earlier prefix and state. -/
theorem BitController.followsEcho_of_emit (B : BitController A O M a)
    (ca : BinaryCode A a) {h : List (PublicRound A O)} {m : M} {s : O} {e : A}
    (he : (B.emit h m s a).2 = wordPrefix ca e a) :
    B.followsEcho ca h m s e := by
  have info (n : ℕ) (hn : n ≤ a) :
      (B.emit h m s n).2 = wordPrefix ca e n →
      B.emit h m s n = (B.readEcho ca h m s e n, wordPrefix ca e n) ∧
        ∀ i : Fin a, i.val < n →
          B.echoBit h (B.readEcho ca h m s e i.val) s (wordPrefix ca e i.val) = ca.encode e i := by
    induction n with
    | zero =>
      intro _
      exact ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ n ih =>
      let j : Fin a := ⟨n, by omega⟩
      intro eq
      change (B.emit h m s n).2 ++ [B.echoBit h (B.emit h m s n).1 s
        (B.emit h m s n).2] = wordPrefix ca e (n + 1) at eq
      rw [show n + 1 = j.val + 1 from rfl, wordPrefix_succ] at eq
      have hbits := (List.append_inj eq (by simp [j])).1
      have hlast := (List.append_inj eq (by simp [j])).2
      obtain ⟨hbefore, previous⟩ := ih (by omega) hbits
      have hc : B.echoBit h (B.readEcho ca h m s e n) s (wordPrefix ca e n) =
          ca.encode e j := by
        simpa only [hbefore, List.cons.injEq, and_true] using hlast
      refine ⟨?_, fun i hi => ?_⟩
      · have hprefix : wordPrefix ca e (n + 1) = wordPrefix ca e n ++ [ca.encode e j] :=
          wordPrefix_succ ca e j
        change B.emitStep h s (B.emit h m s n) = _
        rw [hbefore]
        simp only [BitController.emitStep, BitController.readEcho, hc, ← hprefix]
      · by_cases lt : i.val < n
        · exact previous i lt
        · have same : i = j := Fin.ext (by dsimp [j]; omega)
          simpa only [same] using hc
  exact fun i => (info a le_rfl he).2 i i.isLt

theorem BitController.followsEcho_iff_round (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] (legal : B.legal ca)
    (h : List (PublicRound A O)) (m : M) (s : O) (e : A) :
    B.followsEcho ca h (B.readSide co h m s) s e ↔ e = (B.toRound ca co legal).echo h m s := by
  constructor
  · intro he
    apply wordPrefix_injective ca
    change wordPrefix ca e a = wordPrefix ca ((B.toRound ca co legal).echo h m s) a
    rw [← B.toRound_echo_prefix ca co legal]
    exact (congrArg Prod.snd (B.emit_eq_of_followsEcho ca he a le_rfl)).symm
  · rintro rfl
    exact B.followsEcho_of_emit ca (B.toRound_echo_prefix ca co legal h m s)


private noncomputable def extendEchoAt (ca : BinaryCode A a) (preferred : A) (i : Fin a)
    (w : List Bool) : Bool := by
  classical
  exact if w = wordPrefix ca preferred i.val then ca.encode preferred i
    else if admitted : ∃ e, w = wordPrefix ca e i.val then ca.encode admitted.choose i
    else false

/-- Following the preferred word when possible leaves every admitted echo prefix with
a legal move, including prefixes inconsistent with the controller's past choices. -/
noncomputable def extendEcho (ca : BinaryCode A a) (preferred : A) (w : List Bool) : Bool :=
  if hi : w.length < a then extendEchoAt ca preferred ⟨w.length, hi⟩ w else false

theorem extendEcho_preferred (ca : BinaryCode A a) (e : A) (i : Fin a) :
    extendEcho ca e (wordPrefix ca e i.val) = ca.encode e i := by
  classical
  simp [extendEcho, extendEchoAt, i.isLt, Fin.eta]

theorem extendEcho_legal (ca : BinaryCode A a) (preferred : A) (i : Fin a)
    (w : List Bool) (hw : ∃ e, w = wordPrefix ca e i.val) :
    ∃ e, w ++ [extendEcho ca preferred w] = wordPrefix ca e (i.val + 1) := by
  classical
  obtain ⟨e, he⟩ := hw
  have hlen : w.length = i.val := he ▸ wordPrefix_length ca e i.val
  have hlt : w.length < a := by rw [hlen]; exact i.isLt
  have hi : (⟨w.length, hlt⟩ : Fin a) = i := Fin.ext hlen
  rw [extendEcho, dif_pos hlt, hi, extendEchoAt]
  split
  next hp =>
    exact ⟨preferred, hp.symm ▸ (wordPrefix_succ ca preferred i).symm⟩
  next _ =>
    rw [dif_pos (show ∃ x, w = wordPrefix ca x i.val from ⟨e, he⟩)]
    let h : ∃ x, w = wordPrefix ca x i.val := ⟨e, he⟩
    exact ⟨h.choose, by rw [wordPrefix_succ, ← h.choose_spec]⟩

/-- The inverse realization. Public reports carry all partial words; only the
post-marker round state is kept through the side, echo and challenge phases. -/
noncomputable def Controller.toBits (C : Controller A O M) (ca : BinaryCode A a) :
    BitController A O M a where
  initial := C.initial
  inputStep _ m _ := m
  marker := C.store
  sideStep _ m _ := m
  echoBit h m s := extendEcho ca (C.echo h m s)
  echoStep _ m _ _ := m
  challengeStep _ m _ _ _ := m
  finish := C.update

theorem Controller.toBits_legal (C : Controller A O M) (ca : BinaryCode A a) :
    (C.toBits ca).legal ca :=
  fun h m s i w hw => extendEcho_legal ca (C.echo h m s) i w hw

private theorem foldl_unchanged {I : Type*} (is : List I) (m : M) :
    is.foldl (fun state _ => state) m = m := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ih

private theorem toBits_readEcho (C : Controller A O M) (ca : BinaryCode A a)
    (h : List (PublicRound A O)) (m : M) (s : O) (e : A) (n : ℕ) :
    (C.toBits ca).readEcho ca h m s e n = m := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem controller_ext (C D : Controller A O M) (hi : C.initial = D.initial)
    (hs : C.store = D.store) (he : C.echo = D.echo) (hu : C.update = D.update) : C = D := by
  cases C
  cases D
  cases hi
  cases hs
  cases he
  cases hu
  rfl

theorem Controller.toBits_toRound (C : Controller A O M) (ca : BinaryCode A a)
    (co : BinaryCode O o) [Nonempty A] :
    (C.toBits ca).toRound ca co (C.toBits_legal ca) = C := by
  have store (h : List (PublicRound A O)) (m : M) (x : A) :
      (C.toBits ca).store h m x = C.store h m x := by
    unfold BitController.store
    change C.store h ((List.finRange a).foldl (fun state _ => state) m) x = _
    rw [foldl_unchanged]
  have read (h : List (PublicRound A O)) (m : M) (s : O) :
      (C.toBits ca).readSide co h m s = m :=
    foldl_unchanged _ _
  have follows (h : List (PublicRound A O)) (m : M) (s : O) :
      (C.toBits ca).followsEcho ca h ((C.toBits ca).readSide co h m s) s (C.echo h m s) := by
    intro i
    rw [toBits_readEcho, read]
    exact extendEcho_preferred ca (C.echo h m s) i
  have echo (h : List (PublicRound A O)) (m : M) (s : O) :
      ((C.toBits ca).toRound ca co (C.toBits_legal ca)).echo h m s = C.echo h m s :=
    ((C.toBits ca).followsEcho_iff_round ca co (C.toBits_legal ca) h m s _ |>.mp
      (follows h m s)).symm
  have update (h : List (PublicRound A O)) (m : M) (u : PublicRound A O) :
      ((C.toBits ca).toRound ca co (C.toBits_legal ca)).update h m u = C.update h m u := by
    have run := (C.toBits ca).emit_eq_of_followsEcho ca (follows h m u.side) a le_rfl
    change C.update h ((List.range a).foldl (fun state _ => state)
      ((C.toBits ca).emit h ((C.toBits ca).readSide co h m u.side) u.side a).1) u = _
    rw [run, foldl_unchanged, toBits_readEcho, read]
  exact controller_ext _ _ rfl (funext fun h => funext fun m => funext fun x => store h m x)
    (funext fun h => funext fun m => funext fun s => echo h m s)
    (funext fun h => funext fun m => funext fun u => update h m u)

/-- Read a completed challenge bit by bit, then process the public round update. -/
def BitController.readChallenge (B : BitController A O M a) (ca : BinaryCode A a)
    (h : List (PublicRound A O)) (m : M) (u : PublicRound A O) : M :=
  B.finish h ((List.range a).foldl
    (fun state i => B.challengeStep h state u.side u.echo
      (wordPrefix ca u.challenge (i + 1))) m) u

/-- Actual state transitions on a supplied transcript. The echo updates read
the actual public prefix of that transcript. -/
def BitController.blockStep (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (s : State A O M) (u : Round A O) : State A O M :=
  let afterStore := B.store s.history s.memory u.hidden
  let afterSide := B.readSide co s.history afterStore u.side
  let afterEcho := B.readEcho ca s.history afterSide u.side u.echo a
  ⟨s.history ++ [u.toPublicRound], B.readChallenge ca s.history afterEcho u.toPublicRound⟩

def BitController.blockState (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (p : ℕ → Round A O) (n : ℕ) : State A O M :=
  Nat.rec (motive := fun _ => State A O M) ⟨[], B.initial⟩
    (fun n state => B.blockStep ca co state (p n)) n

def BitController.followsBlocks (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (p : ℕ → Round A O) : Prop :=
  ∀ n, let state := B.blockState ca co p n
       let u := p n
       let stored := B.store state.history state.memory u.hidden
       B.followsEcho ca state.history (B.readSide co state.history stored u.side) u.side u.echo

private theorem controller_history_length (C : Controller A O M) (D : Opponent R M) (n : ℕ) :
    (C.state D n).history.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((C.state D n).history ++ [(C.round D (C.state D n)).toPublicRound]).length = n + 1
    simp [ih]

private theorem BitController.blockStep_eq_round_step (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] (legal : B.legal ca)
    (D : Opponent R M) (s : State A O M) :
    B.blockStep ca co s ((B.toRound ca co legal).round D s) =
      (B.toRound ca co legal).step D s := by
  let C := B.toRound ca co legal
  let x := D.input s
  let stored := B.store s.history s.memory x.hidden
  let afterSide := B.readSide co s.history stored x.side
  let e := C.echo s.history stored x.side
  let u : PublicRound A O := ⟨x.side, e, D.challenge s x e⟩
  have hf := (B.followsEcho_iff_round ca co legal s.history stored x.side e).2 rfl
  have hs := congrArg Prod.fst (B.emit_eq_of_followsEcho ca hf a le_rfl)
  change State.mk (s.history ++ [u]) (B.readChallenge ca s.history
    (B.readEcho ca s.history afterSide x.side e a) u) =
    State.mk (s.history ++ [u])
      (B.readChallenge ca s.history (B.emit s.history afterSide x.side a).1 u)
  rw [hs]

private theorem BitController.blockState_eq_round_state (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] (legal : B.legal ca)
    (D : Opponent R M) (n : ℕ) :
    B.blockState ca co ((B.toRound ca co legal).play D) n = (B.toRound ca co legal).state D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change B.blockStep ca co (B.blockState ca co ((B.toRound ca co legal).play D) n)
      ((B.toRound ca co legal).round D ((B.toRound ca co legal).state D n)) =
        (B.toRound ca co legal).step D ((B.toRound ca co legal).state D n)
    rw [ih, B.blockStep_eq_round_step ca co legal]

/-- The legal bitwise and round protocols have exactly the same transcripts.
A scheduled opponent realizes any transcript compatible with the bit choices. -/
theorem BitController.followsBlocks_iff_round_play (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] (legal : B.legal ca)
    (p : ℕ → Round A O) (valid : ∀ n, R (p n).hidden (p n).side) :
    B.followsBlocks ca co p ↔ ∃ D : Opponent R M, (B.toRound ca co legal).play D = p := by
  let C := B.toRound ca co legal
  constructor
  · intro hf
    let D : Opponent R M :=
      ⟨fun s => ⟨(p s.history.length).hidden, (p s.history.length).side, valid s.history.length⟩,
        fun s _ _ => (p s.history.length).challenge⟩
    refine ⟨D, funext ?_⟩
    have state_and_round (n : ℕ) :
        B.blockState ca co p n = C.state D n ∧ C.play D n = p n := by
      have step (n : ℕ) (hs : B.blockState ca co p n = C.state D n) :
          C.play D n = p n := by
        let s := C.state D n
        have hl : s.history.length = n := controller_history_length C D n
        have follows := hf n
        dsimp only at follows
        rw [hs] at follows
        have he := (B.followsEcho_iff_round ca co legal s.history
          (B.store s.history s.memory (p n).hidden) (p n).side (p n).echo).1 follows
        change Round.mk (PublicRound.mk (p s.history.length).side (C.echo s.history
          (B.store s.history s.memory (p s.history.length).hidden) (p s.history.length).side)
          (p s.history.length).challenge) (p s.history.length).hidden = p n
        rw [hl, ← he]
      induction n with
      | zero => exact ⟨rfl, step 0 rfl⟩
      | succ n ih =>
        have hs : B.blockState ca co p (n + 1) = C.state D (n + 1) := by
          change B.blockStep ca co (B.blockState ca co p n) (p n) = C.step D (C.state D n)
          rw [ih.1, ← ih.2]
          exact B.blockStep_eq_round_step ca co legal D (C.state D n)
        exact ⟨hs, step (n + 1) hs⟩
    exact fun n => (state_and_round n).2
  · rintro ⟨D, rfl⟩ n
    dsimp only
    rw [B.blockState_eq_round_state ca co legal D n]
    exact (B.followsEcho_iff_round ca co legal _ _ _ _).2 rfl

/-- The binary play follows the observation-restricted bitwise strategy. -/
def BitController.followsBranch (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (x : ℕ → Bool) : Prop :=
  ∃ p : ℕ → Round A O, blockBranch ca co p = x ∧ B.followsBlocks ca co p

/-- The actual tree win condition on legal paths following the restricted strategy. -/
def BitController.wins (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (R : A → O → Prop) : Prop :=
  ∀ x : ℕ → Bool, (∀ n, legalEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1))) →
    B.followsBranch ca co x →
    ((infinitelyOften fun t => priorityTwoAtChild a o (branchPrefix x (t + 1))) ↔
      infinitelyOften (echoMatchesChallenge a o x))

theorem encoded_block_objective_iff {a o : ℕ} (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) :
    (((infinitelyOften fun t => priorityTwoAtChild a o
        (branchPrefix (blockBranch ca co p) (t + 1))) ↔
        infinitelyOften (echoMatchesChallenge a o (blockBranch ca co p)))) ↔ eveWins p := by
  have recurring : (infinitelyOften fun t => priorityTwoAtChild a o
      (branchPrefix (blockBranch ca co p) (t + 1))) ↔ infinitelyOften (priorityTwo a o p) := by
    unfold infinitelyOften
    exact forall_congr' fun n => exists_congr fun t =>
      and_congr_right fun _ => priorityTwoAtChild_iff ca co p t
  rw [recurring, block_objective_iff]


private theorem block_quotient_remainder {L r i : ℕ} (hi : i < L) :
    (L * r + i) / L = r ∧ (L * r + i) % L = i := by
  have pos : 0 < L := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hi, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem blockBranch_side (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (r : ℕ) (i : Fin o) :
    blockBranch ca co p ((a + 1 + o + a + a) * r + (a + 1) + i.val) = co.encode (p r).side i := by
  rw [Nat.add_assoc]
  have h := block_quotient_remainder (L := a + 1 + o + a + a) (r := r) (i := a + 1 + i.val)
    (by omega)
  have hi : a + 1 + i.val < a + 1 + o := by omega
  have hb : ¬a + 1 + i.val < a := by omega
  have hm : a + 1 + i.val ≠ a := by omega
  simp [blockBranch, h.1, h.2, hb, hm, hi, Fin.eta]

theorem blockBranch_injective (ca : BinaryCode A a) (co : BinaryCode O o) :
    Function.Injective (blockBranch ca co) := by
  intro p q h
  funext r
  have hidden : (p r).hidden = (q r).hidden := by
    apply ca.injective
    funext i
    rw [← blockBranch_hidden ca co p r i, ← blockBranch_hidden ca co q r i, h]
  have side : (p r).side = (q r).side := by
    apply co.injective
    funext i
    rw [← blockBranch_side ca co p r i, ← blockBranch_side ca co q r i, h]
  have echo : (p r).echo = (q r).echo := by
    apply ca.injective
    funext i
    rw [← blockBranch_echo ca co p r i, ← blockBranch_echo ca co q r i, h]
  have challenge : (p r).challenge = (q r).challenge := by
    apply ca.injective
    funext i
    rw [← blockBranch_challenge ca co p r i, ← blockBranch_challenge ca co q r i, h]
  have round_ext (u v : Round A O) (hh : u.hidden = v.hidden) (hs : u.side = v.side)
      (he : u.echo = v.echo) (hc : u.challenge = v.challenge) : u = v := by
    cases u with
    | mk up uh =>
      cases v with
      | mk vp vh =>
        cases up with
        | mk us ue uc =>
          cases vp with
          | mk vs ve vc =>
            change uh = vh at hh
            change us = vs at hs
            change ue = ve at he
            change uc = vc at hc
            rw [hh, hs, he, hc]
  exact round_ext _ _ hidden side echo challenge

/-- Bitwise wins on the existing one-state prefix tree exactly when the composed
round controller wins, with the original memory type. -/
theorem BitController.wins_iff_round_wins (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] (legal : B.legal ca) :
    B.wins ca co R ↔ (B.toRound ca co legal).wins R := by
  let C := B.toRound ca co legal
  constructor
  · intro h D
    let p := C.play D
    have valid (n : ℕ) : R (p n).hidden (p n).side :=
      (D.input (C.state D n)).compatible
    have follows : B.followsBlocks ca co p :=
      (B.followsBlocks_iff_round_play ca co legal p valid).2 ⟨D, rfl⟩
    exact (encoded_block_objective_iff ca co p).1
      (h (blockBranch ca co p) (blockBranch_legal ca co p valid) ⟨p, rfl, follows⟩)
  · intro h x tree ⟨p, hp, follows⟩
    obtain ⟨q, valid, hq⟩ := legal_path_decodes ca co x tree
    have eq : q = p := blockBranch_injective ca co (hq.trans hp.symm)
    subst q
    obtain ⟨D, same⟩ := (B.followsBlocks_iff_round_play ca co legal p valid).1 follows
    rw [← hp]
    apply (encoded_block_objective_iff ca co p).2
    rw [← same]
    exact h D

/-- The exact memory threshold on the binary arena. -/
theorem winning_bitController_iff_chromatic_le (ca : BinaryCode A a) (co : BinaryCode O o)
    [Nonempty A] (k : ℕ) :
    (∃ B : BitController A O (Fin k) a, B.legal ca ∧ B.wins ca co R) ↔
      (conflictGraph R).chromaticNumber ≤ k := by
  rw [← winning_controller_iff_chromatic_le k]
  constructor
  · rintro ⟨B, legal, wins⟩
    exact ⟨B.toRound ca co legal, (B.wins_iff_round_wins ca co legal).1 wins⟩
  · rintro ⟨C, wins⟩
    refine ⟨C.toBits ca, C.toBits_legal ca, (BitController.wins_iff_round_wins
      (C.toBits ca) ca co (C.toBits_legal ca)).2 ?_⟩
    rwa [Controller.toBits_toRound]

/-- Below the threshold there is a legal bitwise path spoiled in every
round by a deterministic opponent. -/
theorem BitController.everywhere_spoiled_branch (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] (legal : B.legal ca)
    (noCode : ¬∃ code : A → M, ProperCode R code) :
    ∃ p : ℕ → Round A O, (∀ n, legalEdge R ca co (branchPrefix (blockBranch ca co p) n)
      (branchPrefix (blockBranch ca co p) (n + 1))) ∧ B.followsBlocks ca co p ∧
      (∀ n, (p n).challenge = (p n).hidden ∧ (p n).challenge ≠ (p n).echo) := by
  let C := B.toRound ca co legal
  obtain ⟨D, spoiled⟩ := everywhere_spoiler C noCode
  have valid (n : ℕ) : R (C.play D n).hidden (C.play D n).side :=
    (D.input (C.state D n)).compatible
  exact ⟨C.play D, controller_branch_legal ca co C D,
    (B.followsBlocks_iff_round_play ca co legal _ valid).2 ⟨D, rfl⟩, spoiled⟩

private theorem prefix_congr {x y : ℕ → Bool} {n : ℕ} (h : ∀ t < n, x t = y t) :
    branchPrefix x n = branchPrefix y n := by
  unfold branchPrefix
  congr 1
  funext i
  exact h i.val i.isLt

private theorem replaceEcho_legal_move (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (valid : ∀ r, R (p r).hidden (p r).side)
    (r : ℕ) (i : Fin a) (target : A) (follows : ∀ j : Fin a, j.val < i.val →
      ca.encode (p r).echo j = ca.encode target j) :
    let t := (a + 1 + o + a + a) * r + (a + 1 + o) + i.val
    let v := branchPrefix (blockBranch ca co p) t
    legalEdge R ca co v (v ++ [ca.encode target i]) := by
  classical
  let L := a + 1 + o + a + a
  let t := L * r + (a + 1 + o) + i.val
  let q (n : ℕ) := if n = r then
    {p n with toPublicRound := {(p n).toPublicRound with echo := target}}
    else p n
  have hq : q r = {p r with toPublicRound := {(p r).toPublicRound with echo := target}} := by
    simp [q]
  have prior : branchPrefix (blockBranch ca co q) t = branchPrefix (blockBranch ca co p) t := by
    apply prefix_congr
    intro k hk
    by_cases same : k / L = r
    · have hd : L * r + k % L = k := same ▸ Nat.div_add_mod k L
      have hm : k % L < a + 1 + o + i.val := by
        change k < L * r + (a + 1 + o) + i.val at hk
        omega
      by_cases hstart : k % L < a + 1 + o
      · unfold blockBranch
        rw [same, hq]
        change k % (a + 1 + o + a + a) < a + 1 + o at hstart
        simp only [hstart, dif_pos]
      · let j : Fin a := ⟨k % L - (a + 1 + o), by omega⟩
        have hj : j.val < i.val := by dsimp [j]; omega
        have rewriteAt : k = L * r + (a + 1 + o) + j.val := by dsimp [j]; omega
        rw [rewriteAt, blockBranch_echo ca co q r j, blockBranch_echo ca co p r j, hq]
        exact (follows j hj).symm
    · have he : q (k / L) = p (k / L) := if_neg same
      unfold blockBranch
      change _ = _
      dsimp [L] at he
      rw [he]
  have next : blockBranch ca co q t = ca.encode target i := by
    rw [show t = (a + 1 + o + a + a) * r + (a + 1 + o) + i.val from rfl,
      blockBranch_echo, hq]
  have step := blockBranch_legal ca co q
    (fun n => by by_cases e : n = r <;> simpa [q, e] using valid n) t
  rwa [branchPrefix_child, prior, next] at step

/-- At every reachable echo address the full-address strategy makes a legal
move. It prefers the hidden bit and uses the other bit when that is necessary. -/
noncomputable def fullAddressBit (R : A → O → Prop) (ca : BinaryCode A a)
    (co : BinaryCode O o) (v : List Bool) : Bool := by
  classical
  exact if legalEdge R ca co v (v ++ [positionalBit a o v]) then positionalBit a o v
    else !(positionalBit a o v)

theorem fullAddressBit_legal (ca : BinaryCode A a) (co : BinaryCode O o)
    (v : List Bool) (reachable : ∃ w, legalEdge R ca co v w) :
    legalEdge R ca co v (v ++ [fullAddressBit R ca co v]) := by
  classical
  unfold fullAddressBit
  split
  next valid => exact valid
  next invalid =>
    obtain ⟨w, hw⟩ := reachable
    obtain ⟨b, rfl⟩ := legalEdge_is_child hw
    have hne : b ≠ positionalBit a o v := fun h => invalid (h ▸ hw)
    have hbit : b = !(positionalBit a o v) := by
      cases hp : positionalBit a o v <;> cases b <;> simp [hp] at hne ⊢
    rwa [← hbit]

/-- The full-address winner both selects legal moves and wins on every path
consistent with its own choices. -/
theorem fullAddressBit_wins (ca : BinaryCode A a) (co : BinaryCode O o)
    (x : ℕ → Bool) (legal : ∀ n, legalEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1)))
    (follows : ∀ r (i : Fin a), x ((a + 1 + o + a + a) * r + (a + 1 + o) + i.val) =
      fullAddressBit R ca co (branchPrefix x ((a + 1 + o + a + a) * r + (a + 1 + o) + i.val))) :
    ((infinitelyOften fun t => priorityTwoAtChild a o (branchPrefix x (t + 1))) ↔
      infinitelyOften (echoMatchesChallenge a o x)) := by
  classical
  obtain ⟨p, valid, rfl⟩ := legal_path_decodes ca co x legal
  apply (encoded_block_objective_iff ca co p).2
  apply full_information_win
  intro r
  apply ca.injective
  funext i
  have copyAt (k : ℕ) :
      ∀ j : Fin a, j.val = k → ca.encode (p r).echo j = ca.encode (p r).hidden j := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      let t := (a + 1 + o + a + a) * r + (a + 1 + o) + j.val
      let v := branchPrefix (blockBranch ca co p) t
      have hmove : legalEdge R ca co v (v ++ [positionalBit a o v]) := by
        have next := replaceEcho_legal_move ca co p valid r j (p r).hidden
          (fun l hl => ih l.val (hj ▸ hl) l rfl)
        change legalEdge R ca co v (v ++ [ca.encode (p r).hidden j]) at next
        have eq : positionalBit a o v = ca.encode (p r).hidden j := by
          dsimp [v, t]
          rw [positionalBit_at_echo, blockBranch_hidden]
        rwa [eq]
      have hchoice : blockBranch ca co p t = fullAddressBit R ca co v := follows r j
      rw [fullAddressBit, if_pos hmove] at hchoice
      change blockBranch ca co p ((a + 1 + o + a + a) * r + (a + 1 + o) + j.val) =
        positionalBit a o (branchPrefix (blockBranch ca co p)
          ((a + 1 + o + a + a) * r + (a + 1 + o) + j.val)) at hchoice
      rwa [blockBranch_echo, positionalBit_at_echo, blockBranch_hidden] at hchoice
  exact copyAt i.val i rfl


/-- At echo time the legal child bits are exactly the extensions of its
observed prefix in the echo code. -/
def echoSuccessor (ca : BinaryCode A a) (w : List Bool) (b : Bool) : Prop :=
  ∃ e, w ++ [b] = wordPrefix ca e (w.length + 1)

/-- The code-prefix test used by the controller is exactly the child-legality
test of the one-state arena at each actual echo address. -/
theorem echoSuccessor_iff_legalEdge (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (valid : ∀ r, R (p r).hidden (p r).side) (r : ℕ) (i : Fin a) (b : Bool) :
    let t := (a + 1 + o + a + a) * r + (a + 1 + o) + i.val
    let v := branchPrefix (blockBranch ca co p) t
    echoSuccessor ca (wordPrefix ca (p r).echo i.val) b ↔ legalEdge R ca co v (v ++ [b]) := by
  let t := (a + 1 + o + a + a) * r + (a + 1 + o) + i.val
  let v := branchPrefix (blockBranch ca co p) t
  change echoSuccessor ca (wordPrefix ca (p r).echo i.val) b ↔ legalEdge R ca co v (v ++ [b])
  constructor
  · rintro ⟨target, he⟩
    rw [wordPrefix_length, wordPrefix_succ ca target i] at he
    obtain ⟨prior, last⟩ := List.append_inj he (by simp)
    have priorBit (j : Fin a) (hj : j.val < i.val) :
        ca.encode (p r).echo j = ca.encode target j := by
      have eq := congrArg (fun w : List Bool => w[j.val]?) prior
      simpa only [List.getElem?_eq_getElem (by simpa using hj :
          j.val < (wordPrefix ca (p r).echo i.val).length),
        List.getElem?_eq_getElem (by simpa using hj : j.val < (wordPrefix ca target i.val).length),
        wordPrefix_get ca (p r).echo i.val j hj, wordPrefix_get ca target i.val j hj,
        Option.some.injEq] using eq
    have hb : b = ca.encode target i := by exact List.cons.inj last |>.1
    rw [hb]
    exact replaceEcho_legal_move ca co p valid r i target priorBit
  · rintro ⟨q, _, n, hv, he⟩
    have hn : t = n := by
      simpa only [v, branchPrefix_length] using congrArg List.length hv
    subst n
    rw [branchPrefix_child, ← hv] at he
    have hb : b = blockBranch ca co q t := List.cons.inj (List.append_cancel_left he) |>.1
    have next : b = ca.encode (q r).echo i := hb.trans (blockBranch_echo ca co q r i)
    have priorBit (j : Fin a) (hj : j.val < i.val) :
        ca.encode (p r).echo j = ca.encode (q r).echo j := by
      let k := (a + 1 + o + a + a) * r + (a + 1 + o) + j.val
      have hk : k < t := by dsimp [k, t]; omega
      have read (x : ℕ → Bool) : (branchPrefix x t)[k]? = some (x k) := by
        rw [List.getElem?_eq_getElem (by simpa only [branchPrefix_length] using hk)]
        exact congrArg some (branchPrefix_get _ hk)
      have same := congrArg (fun w : List Bool => w[k]?) hv
      change (branchPrefix (blockBranch ca co p) t)[k]? =
        (branchPrefix (blockBranch ca co q) t)[k]? at same
      rw [read, read, Option.some.injEq] at same
      exact (blockBranch_echo ca co p r j).symm.trans
        (same.trans (blockBranch_echo ca co q r j))
    have prior : wordPrefix ca (p r).echo i.val = wordPrefix ca (q r).echo i.val := by
      apply prefix_congr
      intro j hj
      have hja : j < a := by omega
      let index : Fin a := ⟨j, hja⟩
      change (if h : j < a then ca.encode (p r).echo ⟨j, h⟩ else false) =
        (if h : j < a then ca.encode (q r).echo ⟨j, h⟩ else false)
      simp only [dif_pos hja]
      exact priorBit index hj
    exact ⟨(q r).echo, by rw [wordPrefix_length, prior, next, wordPrefix_succ]⟩

private noncomputable def legalEchoSuccessor (ca : BinaryCode A a) (w : List Bool)
    (b : Bool) : Bool :=
  @ite Bool (echoSuccessor ca w b) (Classical.propDecidable _) b (!b)

/-- Make every admitted echo choice total on the open prefix of the current
echo, using only that observation and the controller's proposed bit. -/
noncomputable def BitController.legalize (B : BitController A O M a) (ca : BinaryCode A a) :
    BitController A O M a :=
  { B with echoBit := fun h m s w => legalEchoSuccessor ca w (B.echoBit h m s w) }

theorem BitController.legalize_legal (B : BitController A O M a) (ca : BinaryCode A a) :
    (B.legalize ca).legal ca := by
  classical
  intro h m s i w hw
  obtain ⟨e, he⟩ := hw
  have hlen : w.length = i.val := he ▸ wordPrefix_length ca e i.val
  have with_e : w ++ [ca.encode e i] = wordPrefix ca e (i.val + 1) := by
    rw [he, wordPrefix_succ]
  change ∃ f, w ++ [legalEchoSuccessor ca w (B.echoBit h m s w)] = wordPrefix ca f (i.val + 1)
  unfold legalEchoSuccessor
  split
  next ok => simpa only [echoSuccessor, hlen] using ok
  next bad =>
    have neq : ca.encode e i ≠ B.echoBit h m s w := by
      intro hbit
      exact bad ⟨e, by rw [hlen, ← hbit]; exact with_e⟩
    have complement : ca.encode e i = !(B.echoBit h m s w) := by
      cases h1 : ca.encode e i <;> cases h2 : B.echoBit h m s w <;> simp [h1, h2] at neq ⊢
    exact ⟨e, complement ▸ with_e⟩

private theorem BitController.legalize_readEcho (B : BitController A O M a) (ca : BinaryCode A a)
    (h : List (PublicRound A O)) (m : M) (s : O) (e : A) (n : ℕ) :
    (B.legalize ca).readEcho ca h m s e n = B.readEcho ca h m s e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change B.echoStep h ((B.legalize ca).readEcho ca h m s e n) s (wordPrefix ca e (n + 1)) =
      B.echoStep h (B.readEcho ca h m s e n) s (wordPrefix ca e (n + 1))
    rw [ih]

private theorem BitController.legalize_blockState (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (p : ℕ → Round A O) (n : ℕ) :
    (B.legalize ca).blockState ca co p n = B.blockState ca co p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (B.legalize ca).blockStep ca co ((B.legalize ca).blockState ca co p n) (p n) =
      B.blockStep ca co (B.blockState ca co p n) (p n)
    rw [ih]
    let state := B.blockState ca co p n
    let u := p n
    let side := B.readSide co state.history (B.store state.history state.memory u.hidden) u.side
    change State.mk (state.history ++ [u.toPublicRound]) (B.readChallenge ca state.history
      ((B.legalize ca).readEcho ca state.history side u.side u.echo a) u.toPublicRound) =
        State.mk (state.history ++ [u.toPublicRound])
          (B.readChallenge ca state.history (B.readEcho ca state.history side u.side u.echo a)
            u.toPublicRound)
    rw [B.legalize_readEcho]

def BitController.requestAt (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (p : ℕ → Round A O) (r : ℕ) (i : Fin a) : Bool :=
  let state := B.blockState ca co p r
  let u := p r
  let side := B.readSide co state.history (B.store state.history state.memory u.hidden) u.side
  B.echoBit state.history (B.readEcho ca state.history side u.side u.echo i.val)
    u.side (wordPrefix ca u.echo i.val)

private theorem BitController.followsBlocks_iff_requests (B : BitController A O M a)
    (ca : BinaryCode A a)
    (co : BinaryCode O o) (p : ℕ → Round A O) :
    B.followsBlocks ca co p ↔ ∀ r (i : Fin a), B.requestAt ca co p r i = ca.encode (p r).echo i :=
  Iff.rfl

private theorem BitController.legalize_requestAt (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (p : ℕ → Round A O) (r : ℕ) (i : Fin a) :
    (B.legalize ca).requestAt ca co p r i =
      legalEchoSuccessor ca (wordPrefix ca (p r).echo i.val) (B.requestAt ca co p r i) := by
  simp only [BitController.requestAt, B.legalize_blockState, B.legalize_readEcho]
  rfl

/-- The strategy is legal at every reachable echo decision: the preceding
blocks and the preceding echo bits agree with its own issued choices. The
transcript providing the prefix is compatible, with no constraint on its
future echo choices. -/
def BitController.legalOnItsPaths (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (R : A → O → Prop) : Prop :=
  ∀ (p : ℕ → Round A O), (∀ n, R (p n).hidden (p n).side) →
    ∀ (r : ℕ) (i : Fin a),
      (∀ k < r, ∀ j : Fin a, B.requestAt ca co p k j = ca.encode (p k).echo j) →
      (∀ j : Fin a, j.val < i.val → B.requestAt ca co p r j = ca.encode (p r).echo j) →
      echoSuccessor ca (wordPrefix ca (p r).echo i.val) (B.requestAt ca co p r i)

theorem BitController.legalOnItsPaths_of_legal (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (legal : B.legal ca) : B.legalOnItsPaths ca co R := by
  intro p _ r i _ _
  unfold echoSuccessor
  rw [wordPrefix_length]
  exact legal _ _ _ i _ ⟨(p r).echo, rfl⟩

theorem BitController.legalize_followsBlocks_iff (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (legal : B.legalOnItsPaths ca co R) (p : ℕ → Round A O)
    (valid : ∀ n, R (p n).hidden (p n).side) :
    (B.legalize ca).followsBlocks ca co p ↔ B.followsBlocks ca co p := by
  classical
  simp only [BitController.followsBlocks_iff_requests]
  constructor
  · intro normalized r
    induction r using Nat.strong_induction_on with
    | h r earlierRound =>
      have current (k : ℕ) :
          ∀ i : Fin a, i.val = k → B.requestAt ca co p r i = ca.encode (p r).echo i := by
        induction k using Nat.strong_induction_on with
        | h k earlierBit =>
          intro i hi
          have ok := legal p valid r i earlierRound (fun j hj => earlierBit j.val (hi ▸ hj) j rfl)
          simpa only [B.legalize_requestAt, legalEchoSuccessor, if_pos ok] using normalized r i
      exact fun i => current i.val i rfl
  · intro follows r i
    have ok : echoSuccessor ca (wordPrefix ca (p r).echo i.val) (B.requestAt ca co p r i) := by
      rw [follows r i]
      exact ⟨(p r).echo, by rw [wordPrefix_length, wordPrefix_succ]⟩
    rw [B.legalize_requestAt, legalEchoSuccessor, if_pos ok, follows]

/-- Completion away from the strategy's histories preserves all legal plays
and therefore exactly preserves winning. -/
theorem BitController.legalize_wins_iff (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (legal : B.legalOnItsPaths ca co R) :
    (B.legalize ca).wins ca co R ↔ B.wins ca co R := by
  have paths (x : ℕ → Bool)
      (tree : ∀ n, legalEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1))) :
      (B.legalize ca).followsBranch ca co x ↔ B.followsBranch ca co x := by
    obtain ⟨q, valid, eq⟩ := legal_path_decodes ca co x tree
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    have same : p = q := blockBranch_injective ca co (hp.trans eq.symm)
    subst p
    exact B.legalize_followsBlocks_iff ca co legal q valid
  constructor
  · intro win x tree follows
    exact win x tree ((paths x tree).2 follows)
  · intro win x tree follows
    exact win x tree ((paths x tree).1 follows)

theorem winning_bitController_onItsPaths_iff_chromatic_le (ca : BinaryCode A a)
    (co : BinaryCode O o) [Nonempty A] (k : ℕ) :
    (∃ B : BitController A O (Fin k) a, B.legalOnItsPaths ca co R ∧ B.wins ca co R) ↔
      (conflictGraph R).chromaticNumber ≤ k := by
  rw [← winning_bitController_iff_chromatic_le ca co k]
  constructor
  · rintro ⟨B, legal, wins⟩
    exact ⟨B.legalize ca, B.legalize_legal ca, (B.legalize_wins_iff ca co legal).2 wins⟩
  · rintro ⟨B, legal, wins⟩
    exact ⟨B, B.legalOnItsPaths_of_legal ca co legal, wins⟩

/-- A strategy legal on its own histories has a compatible infinite play
for every deterministic round opponent. -/
theorem BitController.followsBranch_against_each_opponent (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] (legal : B.legalOnItsPaths ca co R)
    (D : Opponent R M) :
    let C := (B.legalize ca).toRound ca co (B.legalize_legal ca)
    let x := blockBranch ca co (C.play D)
    (∀ n, legalEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1))) ∧
      B.followsBranch ca co x := by
  let C := (B.legalize ca).toRound ca co (B.legalize_legal ca)
  let p := C.play D
  have valid (n : ℕ) : R (p n).hidden (p n).side := (D.input (C.state D n)).compatible
  have run := ((B.legalize ca).followsBlocks_iff_round_play ca co
    (B.legalize_legal ca) p valid).2 ⟨D, rfl⟩
  exact ⟨controller_branch_legal ca co C D,
    ⟨p, rfl, (B.legalize_followsBlocks_iff ca co legal p valid).1 run⟩⟩

theorem BitController.exists_legal_play (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) [Nonempty A] (total : ∀ x, ∃ s, R x s)
    (legal : B.legalOnItsPaths ca co R) :
    ∃ x : ℕ → Bool, (∀ n, legalEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1))) ∧
      B.followsBranch ca co x := by
  classical
  let x := Classical.choice (inferInstance : Nonempty A)
  let s := (total x).choose
  let D : Opponent R M := ⟨fun _ => ⟨x, s, (total x).choose_spec⟩, fun _ _ _ => x⟩
  exact ⟨_, B.followsBranch_against_each_opponent ca co legal D⟩


/-- Read exactly the indicated address slice. Slices of legal addresses only
ask for indices that have already arrived. -/
def addressBits (v : List Bool) (base n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n => v[base + i.val]?.getD false

/-- Public heads of completed blocks, and the observed parts of the active
block. The position within the current block is visible, including phases
during which no new data are exposed. -/
structure PublicAddressReport where
  phase : ℕ
  history : List (PublicRound (List Bool) (List Bool))
  side : List Bool
  echo : List Bool
  challenge : List Bool

def publicAddressReport (a o : ℕ) (v : List Bool) : PublicAddressReport :=
  let L := a + 1 + o + a + a
  let r := v.length / L
  let i := v.length % L
  ⟨i, (List.range r).map (fun k =>
    ⟨addressBits v (L * k + (a + 1)) o,
      addressBits v (L * k + (a + 1 + o)) a,
      addressBits v (L * k + (a + 1 + o + a)) a⟩),
    addressBits v (L * r + (a + 1)) (min o (i - (a + 1))),
    addressBits v (L * r + (a + 1 + o)) (min a (i - (a + 1 + o))),
    addressBits v (L * r + (a + 1 + o + a)) (min a (i - (a + 1 + o + a)))⟩

/-- The marker is the single event that supplies the hidden word. This is a
separate store input; later public reports do not contain it. -/
def markerAddressReport (a o : ℕ) (v : List Bool) : Option (List Bool) :=
  let L := a + 1 + o + a + a
  if v.length % L = a + 1 then some (addressBits v (L * (v.length / L)) a)
  else none

private theorem addressBits_eq_wordPrefix {X : Type*} {d : ℕ} (c : BinaryCode X d) (u : X)
    (x : ℕ → Bool) (t base n : ℕ) (hn : n ≤ d)
    (inAddress : ∀ j < n, base + j < t)
    (reads : ∀ i : Fin d, x (base + i.val) = c.encode u i) :
    addressBits (branchPrefix x t) base n = wordPrefix c u n := by
  change List.ofFn _ = List.ofFn _
  congr 1
  funext i
  have hi : i.val < d := Nat.lt_of_lt_of_le i.isLt hn
  have ht := inAddress i.val i.isLt
  have inPrefix : base + i.val < (branchPrefix x t).length := by
    simpa only [branchPrefix_length] using ht
  simp only [dif_pos hi, List.getElem?_eq_getElem inPrefix,
    branchPrefix_get _ ht, Option.getD_some]
  exact reads ⟨i.val, hi⟩

theorem publicAddressReport_on_blocks (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (r i : ℕ) (hi : i < a + 1 + o + a + a) :
    let L := a + 1 + o + a + a
    publicAddressReport a o (branchPrefix (blockBranch ca co p) (L * r + i)) =
      ⟨i, (List.range r).map (fun k => ⟨wordPrefix co (p k).side o,
          wordPrefix ca (p k).echo a, wordPrefix ca (p k).challenge a⟩),
        wordPrefix co (p r).side (min o (i - (a + 1))),
        wordPrefix ca (p r).echo (min a (i - (a + 1 + o))),
        wordPrefix ca (p r).challenge (min a (i - (a + 1 + o + a)))⟩ := by
  let L := a + 1 + o + a + a
  let x := blockBranch ca co p
  let t := L * r + i
  have ind := block_quotient_remainder (L := L) (r := r) (i := i) hi
  have past {k d : ℕ} (hk : k < r) (hd : d < L) : L * k + d < t := by
    have le := Nat.mul_le_mul_left L (show k + 1 ≤ r by omega)
    rw [Nat.mul_add, Nat.mul_one] at le
    dsimp [t]
    omega
  have present {offset j d : ℕ} (hj : j < min d (i - offset)) :
      L * r + offset + j < t := by
    have hle := Nat.min_le_right d (i - offset)
    dsimp [t]
    omega
  have pastSide (k : ℕ) (hk : k < r) :
      addressBits (branchPrefix x t) (L * k + (a + 1)) o = wordPrefix co (p k).side o :=
    addressBits_eq_wordPrefix co _ x t _ o le_rfl
      (fun j hj => by rw [Nat.add_assoc]; exact past hk (by dsimp [L]; omega))
      (blockBranch_side ca co p k)
  have pastEcho (k : ℕ) (hk : k < r) :
      addressBits (branchPrefix x t) (L * k + (a + 1 + o)) a = wordPrefix ca (p k).echo a :=
    addressBits_eq_wordPrefix ca _ x t _ a le_rfl
      (fun j hj => by rw [Nat.add_assoc]; exact past hk (by dsimp [L]; omega))
      (blockBranch_echo ca co p k)
  have pastChallenge (k : ℕ) (hk : k < r) :
      addressBits (branchPrefix x t) (L * k + (a + 1 + o + a)) a =
        wordPrefix ca (p k).challenge a :=
    addressBits_eq_wordPrefix ca _ x t _ a le_rfl
      (fun j hj => by rw [Nat.add_assoc]; exact past hk (by dsimp [L]; omega))
      (blockBranch_challenge ca co p k)
  have side : addressBits (branchPrefix x t) (L * r + (a + 1)) (min o (i - (a + 1))) =
      wordPrefix co (p r).side (min o (i - (a + 1))) :=
    addressBits_eq_wordPrefix co _ x t _ _ (Nat.min_le_left _ _) (fun _ h => present h)
      (blockBranch_side ca co p r)
  have echo : addressBits (branchPrefix x t) (L * r + (a + 1 + o)) (min a (i - (a + 1 + o))) =
      wordPrefix ca (p r).echo (min a (i - (a + 1 + o))) :=
    addressBits_eq_wordPrefix ca _ x t _ _ (Nat.min_le_left _ _) (fun _ h => present h)
      (blockBranch_echo ca co p r)
  have challenge : addressBits (branchPrefix x t) (L * r + (a + 1 + o + a))
      (min a (i - (a + 1 + o + a))) =
      wordPrefix ca (p r).challenge (min a (i - (a + 1 + o + a))) :=
    addressBits_eq_wordPrefix ca _ x t _ _ (Nat.min_le_left _ _) (fun _ h => present h)
      (blockBranch_challenge ca co p r)
  have history : (List.range r).map (fun k =>
      (⟨addressBits (branchPrefix x t) (L * k + (a + 1)) o,
        addressBits (branchPrefix x t) (L * k + (a + 1 + o)) a,
        addressBits (branchPrefix x t) (L * k + (a + 1 + o + a)) a⟩ :
          PublicRound (List Bool) (List Bool))) =
      (List.range r).map (fun k => ⟨wordPrefix co (p k).side o,
        wordPrefix ca (p k).echo a, wordPrefix ca (p k).challenge a⟩) := by
    apply List.map_congr_left
    intro k hk
    have lt := List.mem_range.mp hk
    rw [pastSide k lt, pastEcho k lt, pastChallenge k lt]
  change publicAddressReport a o (branchPrefix x t) = _
  unfold publicAddressReport
  simp only [branchPrefix_length]
  change PublicAddressReport.mk (t % L) _ _ _ _ = _
  rw [ind.1, ind.2, history, side, echo, challenge]

theorem markerAddressReport_on_blocks (ca : BinaryCode A a) (co : BinaryCode O o)
    (p : ℕ → Round A O) (r i : ℕ) (hi : i < a + 1 + o + a + a) :
    markerAddressReport a o (branchPrefix (blockBranch ca co p) ((a + 1 + o + a + a) * r + i)) =
      if i = a + 1 then some (wordPrefix ca (p r).hidden a) else none := by
  let L := a + 1 + o + a + a
  have ind := block_quotient_remainder (L := L) (r := r) (i := i) hi
  unfold markerAddressReport
  simp only [branchPrefix_length]
  change (if (L * r + i) % L = a + 1 then
    some (addressBits (branchPrefix (blockBranch ca co p) (L * r + i)) (L * ((L * r + i) / L)) a)
    else none) = _
  rw [ind.1, ind.2]
  by_cases hm : i = a + 1
  · have hread : addressBits (branchPrefix (blockBranch ca co p) (L * r + i)) (L * r) a =
        wordPrefix ca (p r).hidden a :=
      addressBits_eq_wordPrefix ca _ _ _ _ a le_rfl
        (fun j hj => by omega) (blockBranch_hidden ca co p r)
    rw [hread]
  · simp only [if_neg hm]

theorem measurable_restricted_report_stream (a o : ℕ)
    [MeasurableSpace (PublicAddressReport × Option (List Bool))] :
    Measurable (fun (x : ℕ → Bool) (n : ℕ) =>
      (publicAddressReport a o (branchPrefix x n), markerAddressReport a o (branchPrefix x n))) :=
  measurable_address_report_stream
    (fun _ v => (publicAddressReport a o v, markerAddressReport a o v))


/-- At every admissible echo prefix of a compatible transcript, legality of the
restricted strategy is exactly legality of its address child in the tree. -/
theorem BitController.legalOnItsPaths_iff_treeMoves (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) :
    B.legalOnItsPaths ca co R ↔
      ∀ (p : ℕ → Round A O), (∀ n, R (p n).hidden (p n).side) →
        ∀ (r : ℕ) (i : Fin a),
          (∀ k < r, ∀ j : Fin a, B.requestAt ca co p k j = ca.encode (p k).echo j) →
          (∀ j : Fin a, j.val < i.val → B.requestAt ca co p r j = ca.encode (p r).echo j) →
          let t := (a + 1 + o + a + a) * r + (a + 1 + o) + i.val
          let v := branchPrefix (blockBranch ca co p) t
          legalEdge R ca co v (v ++ [B.requestAt ca co p r i]) := by
  unfold BitController.legalOnItsPaths
  constructor
  · intro h p valid r i past prefixChoices
    exact (echoSuccessor_iff_legalEdge ca co p valid r i _).1 (h p valid r i past prefixChoices)
  · intro h p valid r i past prefixChoices
    exact (echoSuccessor_iff_legalEdge ca co p valid r i _).2 (h p valid r i past prefixChoices)

/-- Completing the arena adds a fixed zero child where no legal prefix edge is
available. The extra edges cannot occur on paths starting with a compatible block. -/
def completedEdge (R : A → O → Prop) (ca : BinaryCode A a) (co : BinaryCode O o)
    (v w : List Bool) : Prop :=
  legalEdge R ca co v w ∨ ((¬∃ child, legalEdge R ca co v child) ∧ w = v ++ [false])

/-- An added completion edge carries priority one. -/
def completedPriorityTwo (R : A → O → Prop) (ca : BinaryCode A a) (co : BinaryCode O o)
    (v w : List Bool) : Prop :=
  legalEdge R ca co v w ∧ priorityTwoAtChild a o w

private theorem legalEdge_child_has_next (ca : BinaryCode A a) (co : BinaryCode O o)
    {v w : List Bool} (h : legalEdge R ca co v w) : ∃ z, legalEdge R ca co w z := by
  obtain ⟨p, valid, n, _, rfl⟩ := h
  exact ⟨_, blockBranch_legal ca co p valid (n + 1)⟩

theorem completed_path_iff_legal (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A]
    (total : ∀ x, ∃ s, R x s) (x : ℕ → Bool) :
    (∀ n, completedEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1))) ↔
      ∀ n, legalEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1)) := by
  constructor
  · intro h n
    induction n with
    | zero =>
      obtain ⟨e⟩ := (inferInstance : Nonempty A)
      obtain ⟨s, compat⟩ := total e
      let p : ℕ → Round A O := fun _ => ⟨⟨s, e, e⟩, e⟩
      have legal := blockBranch_legal ca co p (fun _ => compat) 0
      exact (h 0).resolve_right (fun bad => bad.1 ⟨_, legal⟩)
    | succ n ih =>
      exact (h (n + 1)).resolve_right (fun bad => bad.1 (legalEdge_child_has_next ca co ih))
  · intro h n
    exact Or.inl (h n)

theorem fullAddressBit_wins_on_completed_tree (ca : BinaryCode A a) (co : BinaryCode O o)
    [Nonempty A] (total : ∀ x, ∃ s, R x s) (x : ℕ → Bool)
    (path : ∀ n, completedEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1)))
    (choices : ∀ r (i : Fin a), x ((a + 1 + o + a + a) * r + (a + 1 + o) + i.val) =
      fullAddressBit R ca co (branchPrefix x ((a + 1 + o + a + a) * r + (a + 1 + o) + i.val))) :
    ((infinitelyOften fun t =>
      completedPriorityTwo R ca co (branchPrefix x t) (branchPrefix x (t + 1))) ↔
      infinitelyOften (echoMatchesChallenge a o x)) := by
  have legal := (completed_path_iff_legal ca co total x).1 path
  have score : (infinitelyOften fun t =>
      completedPriorityTwo R ca co (branchPrefix x t) (branchPrefix x (t + 1))) ↔
        infinitelyOften (fun t => priorityTwoAtChild a o (branchPrefix x (t + 1))) := by
    unfold infinitelyOften completedPriorityTwo
    exact forall_congr' fun n => exists_congr fun t =>
      and_congr_right fun _ => ⟨And.right, fun pr => ⟨legal t, pr⟩⟩
  exact score.trans (fullAddressBit_wins ca co x legal choices)


/-- The full-address policy on the completed arena. At dead addresses it
selects the fixed zero child supplied by the completion. -/
noncomputable def completedFullAddressBit (R : A → O → Prop) (ca : BinaryCode A a)
    (co : BinaryCode O o) (v : List Bool) : Bool := by
  classical
  exact if ∃ w, legalEdge R ca co v w then fullAddressBit R ca co v else false

theorem completedFullAddressBit_eq (ca : BinaryCode A a) (co : BinaryCode O o)
    (v : List Bool) (live : ∃ w, legalEdge R ca co v w) :
    completedFullAddressBit R ca co v = fullAddressBit R ca co v := by
  classical
  simp only [completedFullAddressBit, if_pos live]

theorem completedFullAddressBit_legal (ca : BinaryCode A a) (co : BinaryCode O o)
    (v : List Bool) :
    completedEdge R ca co v (v ++ [completedFullAddressBit R ca co v]) := by
  classical
  unfold completedFullAddressBit
  split
  next live => exact Or.inl (fullAddressBit_legal ca co v live)
  next dead => exact Or.inr ⟨dead, rfl⟩

/-- The everywhere-legal positional policy wins from the root of the
completed arena. Every root path stays on addresses with legal children. -/
theorem completedFullAddressBit_wins (ca : BinaryCode A a) (co : BinaryCode O o)
    [Nonempty A] (total : ∀ x, ∃ s, R x s) (x : ℕ → Bool)
    (path : ∀ n, completedEdge R ca co (branchPrefix x n) (branchPrefix x (n + 1)))
    (choices : ∀ r (i : Fin a),
      let t := (a + 1 + o + a + a) * r + (a + 1 + o) + i.val
      x t = completedFullAddressBit R ca co (branchPrefix x t)) :
    ((infinitelyOften fun t =>
      completedPriorityTwo R ca co (branchPrefix x t) (branchPrefix x (t + 1))) ↔
      infinitelyOften (echoMatchesChallenge a o x)) := by
  have legal := (completed_path_iff_legal ca co total x).1 path
  apply fullAddressBit_wins_on_completed_tree ca co total x path
  intro r i
  let t := (a + 1 + o + a + a) * r + (a + 1 + o) + i.val
  have live : ∃ w, legalEdge R ca co (branchPrefix x t) w := ⟨_, legal t⟩
  exact (choices r i).trans (completedFullAddressBit_eq ca co _ live)

private noncomputable def decodeWord {X : Type*} [Nonempty X] {d : ℕ}
    (c : BinaryCode X d) (w : List Bool) : X := by
  classical
  exact if enc : ∃ x, wordPrefix c x d = w then enc.choose else Classical.choice inferInstance

private theorem decodeWord_encode {X : Type*} [Nonempty X] {d : ℕ}
    (c : BinaryCode X d) (x : X) : decodeWord c (wordPrefix c x d) = x := by
  classical
  unfold decodeWord
  split
  next enc => exact wordPrefix_injective c enc.choose_spec
  next bad => exact (bad ⟨x, rfl⟩).elim

private noncomputable def decodePublicRound (ca : BinaryCode A a) (co : BinaryCode O o)
    [Nonempty A] [Nonempty O] (u : PublicRound (List Bool) (List Bool)) : PublicRound A O :=
  ⟨decodeWord co u.side, decodeWord ca u.echo, decodeWord ca u.challenge⟩

theorem BitController.blockState_history (B : BitController A O M a) (ca : BinaryCode A a)
    (co : BinaryCode O o) (p : ℕ → Round A O) (r : ℕ) :
    (B.blockState ca co p r).history = (List.range r).map (fun k => (p k).toPublicRound) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (B.blockState ca co p r).history ++ [(p r).toPublicRound] = _
    rw [ih, List.range_succ, List.map_append]
    rfl

/-- The echo decision takes exactly the public address report and the current
mutable state. The separate marker report does not enter this function. -/
noncomputable def BitController.chooseFromReport (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] [Nonempty O] (m : M)
    (report : PublicAddressReport) : Bool :=
  B.echoBit (report.history.map (decodePublicRound ca co)) m (decodeWord co report.side) report.echo

theorem BitController.chooseFromReport_eq_requestAt (B : BitController A O M a)
    (ca : BinaryCode A a) (co : BinaryCode O o) [Nonempty A] [Nonempty O]
    (p : ℕ → Round A O) (r : ℕ) (i : Fin a) :
    let t := (a + 1 + o + a + a) * r + (a + 1 + o) + i.val
    let state := B.blockState ca co p r
    let u := p r
    let side := B.readSide co state.history (B.store state.history state.memory u.hidden) u.side
    let memory := B.readEcho ca state.history side u.side u.echo i.val
    B.chooseFromReport ca co memory
      (publicAddressReport a o (branchPrefix (blockBranch ca co p) t)) =
      B.requestAt ca co p r i := by
  dsimp only
  rw [Nat.add_assoc, publicAddressReport_on_blocks ca co p r (a + 1 + o + i.val) (by omega)]
  have fullSide : min o (a + 1 + o + i.val - (a + 1)) = o := by
    apply min_eq_left
    omega
  have partialEcho : min a (a + 1 + o + i.val - (a + 1 + o)) = i.val := by
    rw [Nat.add_sub_cancel_left, min_eq_right (Nat.le_of_lt i.isLt)]
  have history : ((List.range r).map (fun k => ⟨wordPrefix co (p k).side o,
      wordPrefix ca (p k).echo a, wordPrefix ca (p k).challenge a⟩)).map
        (decodePublicRound ca co) = (B.blockState ca co p r).history := by
    rw [B.blockState_history, List.map_map]
    apply List.map_congr_left
    intro k _
    simp [decodePublicRound, decodeWord_encode]
  unfold BitController.chooseFromReport
  change B.echoBit _ _ (decodeWord co (wordPrefix co (p r).side _))
    (wordPrefix ca (p r).echo _) = _
  rw [history, fullSide, partialEcho, decodeWord_encode]
  rfl

end BorelVisibility
