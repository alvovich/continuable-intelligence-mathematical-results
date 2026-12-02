import TokenSlidingDistances.Shortest.UpBlockOptimal
import TokenSlidingDistances.Shortest.ReverseSplit
open scoped List

namespace TokenSlidingDistances

theorem timeReverseEvents_involutive :
    Function.Involutive timeReverseEvents := by
  intro trace
  rw [timeReverseEvents, timeReverseEvents, ← List.map_reverse, List.reverse_reverse, List.map_map]
  have h : reverseSplitTag ∘ reverseSplitTag = id := by
    funext e
    obtain ⟨d, i⟩ := e
    simp [reverseSplitTag]
  rw [h, List.map_id]

theorem downEdges_timeReverse (trace : List (Bool × ℕ)) :
    downEdges (timeReverseEvents trace) = (upEdges trace).reverse := by
  have h := upEdges_timeReverse (timeReverseEvents trace)
  rw [timeReverseEvents_involutive trace] at h
  simpa only [List.reverse_reverse] using (congrArg List.reverse h).symm

def servesDownBlock (demands : Finset (ℕ × ℕ)) (events : List (Bool × ℕ)) : Prop :=
  ∀ d ∈ demands, (upDemand d.1 d.2).reverse <+ downEdges events

theorem reversed_serves_up {demands : Finset (ℕ × ℕ)} {events : List (Bool × ℕ)} :
    servesUpBlock demands (timeReverseEvents events) ↔ servesDownBlock demands events := by
  constructor
  · intro h d hd
    have hw := (h d hd).reverse
    simpa only [upEdges_timeReverse, List.reverse_reverse] using hw
  · intro h d hd
    have hw := (h d hd).reverse
    simpa only [upEdges_timeReverse, List.reverse_reverse] using hw

def downBlock (a b sigma tau : ℕ) (demands : Finset (ℕ × ℕ)) : List (Bool × ℕ) :=
  timeReverseEvents (upBlock a b tau sigma (marksBounce demands tau sigma))

theorem downBlock_walk {a b sigma tau : ℕ} (demands : Finset (ℕ × ℕ))
    (hab : a ≤ b) (hs : a ≤ sigma) (ht : tau ≤ b) :
    Walk (LoggedEdge SplitEdge) (downBlock a b sigma tau demands).length
      (sigma, []) (tau, downBlock a b sigma tau demands) := by
  simpa only [downBlock, timeReverseEvents_length] using
    logged_reverse_split (upBlock_walk a b tau sigma (marksBounce demands tau sigma) hab ht hs)

theorem downBlock_all_demands {a b sigma tau : ℕ} (demands : Finset (ℕ × ℕ))
    (hrange : ∀ d ∈ demands, a < d.1 ∧ d.1 ≤ d.2 ∧ d.2 ≤ b)
    (hcover : ∀ i, a < i → i ≤ b → ∃ d ∈ demands, d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2) :
    servesDownBlock demands (downBlock a b sigma tau demands) := by
  apply reversed_serves_up.mp
  rw [downBlock, timeReverseEvents_involutive]
  exact upBlock_all_demands demands hrange hcover

theorem downBlock_cost_optimal {a b sigma tau : ℕ} (demands : Finset (ℕ × ℕ))
    (hsa : a ≤ sigma) (hsb : sigma ≤ b) (hta : a ≤ tau) (htb : tau ≤ b)
    (hcover : ∀ i, a < i → i ≤ b → ∃ d ∈ demands, d.1 < d.2 ∧ d.1 ≤ i ∧ i ≤ d.2)
    {cost : ℕ} {other : List (Bool × ℕ)}
    (hw : Walk (LoggedEdge SplitEdge) cost (sigma, []) (tau, other))
    (hserve : servesDownBlock demands other) :
    (downBlock a b sigma tau demands).length ≤ cost := by
  have h := upBlock_cost_optimal demands hta htb hsa hsb hcover (logged_reverse_split hw)
      (reversed_serves_up.mpr hserve)
  simpa only [downBlock, timeReverseEvents_length] using h

end TokenSlidingDistances
