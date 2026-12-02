import PathCoverDetours.Lower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic

/-! # Exact accounting across the arm cuts -/

open scoped BigOperators

namespace PathCoverDetours

variable {L : Fin 4 → ℕ} {k : ℕ}

/-- The side beyond a given edge, indexed by its endpoint farther from the center.
The center index designates the empty set. -/
def FarSide : Vertex L → Vertex L → Prop
  | some a, some v => v.1 = a.1 ∧ a.2.val ≤ v.2.val
  | _, _ => False

instance decidableFarSide (e : Vertex L) : DecidablePred (FarSide e) := by
  intro v
  cases e <;> cases v <;> unfold FarSide <;> infer_instance

/-- The indicator of the cut side. -/
def indicator (e v : Vertex L) : ℤ := if FarSide e v then 1 else 0

/-- The signed number of occupied vertices on the cut side. -/
def cutCount (S : Finset (Vertex L)) (e : Vertex L) : ℤ :=
  ∑ v ∈ S, indicator e v

theorem cut_step_up {u v : Vertex L} (h : Adj L u v)
    (hdep : u = root ∨ (v ≠ root ∧ depth u ≤ depth v)) :
    ∀ e, indicator e v = indicator e u + if e = v then 1 else 0 := by
  intro e
  cases u with
  | none =>
    cases v with
    | none => exact h.elim
    | some v =>
      cases e with
      | none => simp [indicator, FarSide]
      | some e =>
        obtain ⟨a, ⟨i, hi⟩⟩ := v
        obtain ⟨b, ⟨j, hj⟩⟩ := e
        change i = 0 at h
        subst i
        have heq : (some ⟨b, ⟨j, hj⟩⟩ : Vertex L) = some ⟨a, ⟨0, hi⟩⟩ ↔
            a = b ∧ j = 0 := by
          constructor
          · intro he
            exact ⟨(tip_arm_eq he).symm, congrArg depth he⟩
          · rintro ⟨rfl, rfl⟩
            rfl
        simp [indicator, FarSide, heq]
  | some u =>
    cases v with
    | none => exact (hdep.elim (by simp) (fun hh => hh.1 rfl)).elim
    | some v =>
      obtain ⟨a, ⟨i, hi⟩⟩ := u
      obtain ⟨b, ⟨j, hjvBound⟩⟩ := v
      obtain ⟨hab, hstep⟩ := h
      change a = b at hab
      have hle : i ≤ j := hdep.resolve_left (by simp) |>.2
      change i + 1 = j ∨ j + 1 = i at hstep
      subst b
      have hjv : j = i + 1 := by omega
      subst j
      cases e with
      | none => simp [indicator, FarSide]
      | some e =>
        obtain ⟨b, ⟨j, hj⟩⟩ := e
        have heq : (some ⟨b, ⟨j, hj⟩⟩ : Vertex L) = some ⟨a, ⟨i + 1, hjvBound⟩⟩ ↔
            a = b ∧ j = i + 1 := by
          constructor
          · intro he
            exact ⟨(tip_arm_eq he).symm, congrArg depth he⟩
          · rintro ⟨rfl, rfl⟩
            rfl
        by_cases hb : a = b
        · subst b
          simp only [indicator, FarSide, heq, true_and]
          by_cases hsmall : j ≤ i
          · have hbig : j ≤ i + 1 := by omega
            have hne : j ≠ i + 1 := by omega
            simp [hsmall, hbig, hne]
          · by_cases he : j = i + 1
            · simp [he]
            · have hbig : ¬ j ≤ i + 1 := by omega
              simp [hsmall, hbig, he]
        · simp [indicator, FarSide, heq, hb]


theorem cut_step {u v : Vertex L} (h : Adj L u v) :
    ∃ t : Vertex L, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ e, indicator e v - indicator e u = if e = t then ε else 0 := by
  have hup {x y : Vertex L} (hxy : Adj L x y)
      (hdep : x = root ∨ (y ≠ root ∧ depth x ≤ depth y)) :
      ∀ e, indicator e y - indicator e x = if e = y then 1 else 0 := by
    intro e
    have hs := cut_step_up hxy hdep e
    by_cases he : e = y <;> simp [he] at hs ⊢ <;> omega
  by_cases hdir : u = root ∨ (v ≠ root ∧ depth u ≤ depth v)
  · exact ⟨v, 1, Or.inl rfl, hup h hdir⟩
  · have hr : v = root ∨ (u ≠ root ∧ depth v ≤ depth u) := by
      by_cases hv : v = root
      · exact Or.inl hv
      · have hu : u ≠ root := fun he => hdir (Or.inl he)
        rcases le_total (depth v) (depth u) with hle | hle
        · exact Or.inr ⟨hu, hle⟩
        · exact (hdir (Or.inr ⟨hv, hle⟩)).elim
    refine ⟨u, -1, Or.inr rfl, ?_⟩
    intro e
    have hs := hup ((graph L).symm.symm u v h) hr e
    by_cases he : e = u <;> simp [he] at hs ⊢ <;> omega

theorem slide_cut_step {S T : Finset (Vertex L)} (h : Slide k S T) :
    ∃ t : Vertex L, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ e, cutCount T e - cutCount S e = if e = t then ε else 0 := by
  obtain ⟨_, _, u, hu, v, hv, hadj, rfl⟩ := h
  obtain ⟨t, ε, hε, hs⟩ := cut_step hadj
  refine ⟨t, ε, hε, ?_⟩
  intro e
  unfold cutCount
  rw [Finset.sum_insert (fun hm => hv (Finset.mem_of_mem_erase hm))]
  have he := Finset.sum_erase_add S (indicator e) hu
  have hh := hs e
  omega

/-- Each slide increments one of the two oriented crossing counts on a single cut. -/
theorem Route.crossings {n : ℕ} {S T : Finset (Vertex L)} (h : Route k n S T) :
    ∃ P Q : Vertex L → ℕ,
      (∀ e, (P e : ℤ) - (Q e : ℤ) = cutCount T e - cutCount S e) ∧
      (∑ e, (P e + Q e)) = n := by
  classical
  induction h with
  | nil =>
    exact ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
  | @cons n S V T hs _ ih =>
    obtain ⟨P, Q, he, hn⟩ := ih
    obtain ⟨t, ε, hε, hstep⟩ := slide_cut_step hs
    have hsum : (∑ e : Vertex L, if e = t then (1 : ℕ) else 0) = 1 := by simp
    rcases hε with rfl | rfl
    · refine ⟨fun e => P e + if e = t then 1 else 0, Q, ?_, ?_⟩
      · intro e
        have hst := hstep e
        by_cases ht : e = t
        · subst e
          simp only [if_true, Nat.cast_add, Nat.cast_one] at hst ⊢
          have hh := he t
          omega
        · simp only [if_neg ht, Nat.add_zero] at hst ⊢
          have hh := he e
          omega
      · simp only [Nat.add_right_comm (P _), Finset.sum_add_distrib, hn, hsum]
    · refine ⟨P, fun e => Q e + if e = t then 1 else 0, ?_, ?_⟩
      · intro e
        have hst := hstep e
        by_cases ht : e = t
        · subst e
          simp only [if_true, Nat.cast_add, Nat.cast_one] at hst ⊢
          have hh := he t
          omega
        · simp only [if_neg ht, Nat.add_zero] at hst ⊢
          have hh := he e
          omega
      · simp only [← Nat.add_assoc, Finset.sum_add_distrib, hn, hsum]

/-- The transport lower bound, summed over the cuts indexed by the arm vertices. -/
def transport (S T : Finset (Vertex L)) : ℕ := ∑ e, (cutCount T e - cutCount S e).natAbs

/-- Route length is net transport plus twice the cancellation across cuts. -/
theorem Route.transport_identity {n : ℕ} {S T : Finset (Vertex L)}
    (h : Route k n S T) :
    ∃ P Q : Vertex L → ℕ,
      (∀ e, (P e : ℤ) - (Q e : ℤ) = cutCount T e - cutCount S e) ∧
      n = transport S T + 2 * ∑ e, min (P e) (Q e) := by
  obtain ⟨P, Q, hPQ, hn⟩ := h.crossings
  refine ⟨P, Q, hPQ, ?_⟩
  have hlocal (e : Vertex L) :
      P e + Q e = (cutCount T e - cutCount S e).natAbs + 2 * min (P e) (Q e) := by
    rw [← hPQ e]
    by_cases hle : P e ≤ Q e
    · rw [min_eq_left hle]
      omega
    · rw [min_eq_right (by omega)]
      omega
  rw [← hn, Finset.sum_congr rfl (fun e _ => hlocal e), Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rfl

theorem cutCount_configuration (hk : 3 ≤ k) {r : ℕ} (a : Fin 4) (ha : a ≠ 3)
    (f : Fin r → ℕ) (e : Vertex (lengths k r)) :
    cutCount (configuration hk a ha f) e =
      indicator e (shortTip hk a ha) + cutCount (longTokens hk f) e := by
  have hroot : root ∉ insert (shortTip hk a ha) (longTokens hk f) := by
    simp [shortTip]
  simp [cutCount, configuration, Finset.sum_insert hroot, Finset.sum_insert
    (shortTip_not_long hk ha f), indicator, FarSide]

theorem indicator_tip_zero {a : Fin 4} {h : 0 < L a} (e : Vertex L) :
    indicator e (tip a 0 h) = if e = tip a 0 h then 1 else 0 := by
  cases e with
  | none => simp [indicator, FarSide]
  | some e =>
    obtain ⟨b, ⟨j, hj⟩⟩ := e
    have he : (some ⟨b, ⟨j, hj⟩⟩ : Vertex L) = tip a 0 h ↔ a = b ∧ j = 0 := by
      constructor
      · intro ht
        exact ⟨(tip_arm_eq ht).symm, congrArg depth ht⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    simp [indicator, FarSide, he]

/-- Exactly two cuts have nonzero endpoint balance for the named endpoints. -/
theorem endpoint_transport (hk : 3 ≤ k) (r : ℕ) :
    transport (source hk r) (target hk r) = 2 := by
  let A := shortTip (r := r) hk 0 (by decide)
  let B := shortTip (r := r) hk 1 (by decide)
  have hAB : A ≠ B := fun h => (by decide : (0 : Fin 4) ≠ 1) (tip_arm_eq h)
  have hc (e : Vertex (lengths k r)) :
      (cutCount (target hk r) e - cutCount (source hk r) e).natAbs =
        (if e = A then 1 else 0) + (if e = B then 1 else 0) := by
    unfold source target
    rw [cutCount_configuration, cutCount_configuration]
    change ((indicator e B + _) - (indicator e A + _)).natAbs = _
    have hA := indicator_tip_zero (a := 0) (h := short_positive hk (by decide)) e
    have hB := indicator_tip_zero (a := 1) (h := short_positive hk (by decide)) e
    change indicator e A = if e = A then 1 else 0 at hA
    change indicator e B = if e = B then 1 else 0 at hB
    rw [hA, hB]
    by_cases heA : e = A
    · simp [heA, hAB]
    · by_cases heB : e = B
      · simp [heB, Ne.symm hAB]
      · simp [heA, heB]
  unfold transport
  rw [Finset.sum_congr rfl (fun e _ => hc e), Finset.sum_add_distrib]
  simp


/-- The minimum total cancellation on the cuts is the cost of one preparation sweep. -/
theorem minimum_cancellation (hk : 3 ≤ k) {r : ℕ} (hr : 0 < r) :
    (∃ P Q : Vertex (lengths k r) → ℕ,
      (∀ e, (P e : ℤ) - (Q e : ℤ) = cutCount (target hk r) e - cutCount (source hk r) e) ∧
      (∑ e, (P e + Q e)) = 2 * r * shift k + 2 ∧
      (∑ e, min (P e) (Q e)) = r * shift k) ∧
    ∀ n, Route k n (source hk r) (target hk r) →
      ∃ P Q : Vertex (lengths k r) → ℕ,
        (∀ e, (P e : ℤ) - (Q e : ℤ) = cutCount (target hk r) e - cutCount (source hk r) e) ∧
        n = 2 + 2 * ∑ e, min (P e) (Q e) ∧
        r * shift k ≤ ∑ e, min (P e) (Q e) := by
  constructor
  · obtain ⟨P, Q, hbalance, hlength⟩ := (attaining_route hk hr).transport_identity
    rw [endpoint_transport] at hlength
    have hcard : (∑ e, min (P e) (Q e)) = r * shift k := by
      rw [Nat.mul_assoc] at hlength
      omega
    have hsum : (∑ e, (P e + Q e)) = 2 * r * shift k + 2 := by
      calc
        _ = ∑ e, ((cutCount (target hk r) e - cutCount (source hk r) e).natAbs +
          2 * min (P e) (Q e)) := by
            apply Finset.sum_congr rfl
            intro e _
            rw [← hbalance]
            by_cases he : P e ≤ Q e
            · rw [min_eq_left he]; omega
            · rw [min_eq_right (by omega)]; omega
        _ = 2 * r * shift k + 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          change transport (source hk r) (target hk r) + 2 * ∑ e, min (P e) (Q e) = _
          rw [endpoint_transport]
          exact hlength.symm
    exact ⟨P, Q, hbalance, hsum, hcard⟩
  · intro n h
    obtain ⟨P, Q, hbalance, hlength⟩ := h.transport_identity
    rw [endpoint_transport] at hlength
    have hlow := distance_lower hk hr h
    rw [Nat.mul_assoc] at hlow
    exact ⟨P, Q, hbalance, hlength, by omega⟩

end PathCoverDetours
