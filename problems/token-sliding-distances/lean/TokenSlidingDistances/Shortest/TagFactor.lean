import TokenSlidingDistances.Shortest.LoggedSplit
open scoped List

namespace TokenSlidingDistances

universe u v

/-- A named event in an exact-cost logged walk has a literal prefix, step and suffix. -/
theorem factor_logged_event {σ : Type u} {Tag : Type v}
    {step : Tag → ℕ → σ → σ → Prop} {n : ℕ} {x y : σ × List Tag}
    (h : Walk (LoggedEdge step) n x y) (lead rest : List Tag) (tag : Tag)
    (hlog : y.2 = x.2 ++ (lead ++ tag :: rest)) :
    ∃ a b : σ, ∃ p q r : ℕ, n = p + q + r ∧
      Walk (LoggedEdge step) p x (a, x.2 ++ lead) ∧
      step tag q a b ∧
      Walk (LoggedEdge step) r (b, (x.2 ++ lead) ++ [tag]) y := by
  obtain ⟨a, p, qr, hcost, hp, hqr⟩ := split_logged_walk h lead (tag :: rest) hlog
  have hs : y.2 = (x.2 ++ lead) ++ ([tag] ++ rest) := by
    rw [hlog, List.append_assoc]
    rfl
  obtain ⟨b, q, r, hqrCost, hq, hr⟩ := split_logged_walk hqr [tag] rest hs
  exact ⟨a, b, p, q, r, by rw [hcost, hqrCost, Nat.add_assoc], hp,
    logged_single_edge hq rfl, hr⟩

/-- An ordered subsequence singles out the first requested occurrence with a realizing suffix. -/
theorem sublist_factor_first {Tag : Type v} {tag : Tag} {need word : List Tag}
    (h : tag :: need <+ word) :
    ∃ lead rest, word = lead ++ tag :: rest ∧ need <+ rest := by
  induction word with
  | nil => simp at h
  | cons hd tl ih =>
    obtain hs | ⟨rest, he, hs⟩ := List.sublist_cons_iff.mp h
    · obtain ⟨lead, rest, ht, hr⟩ := ih hs
      exact ⟨hd :: lead, rest, by rw [ht]; rfl, hr⟩
    · obtain ⟨htag, htail⟩ := List.cons.inj he
      subst hd
      subst rest
      exact ⟨[], tl, rfl, hs⟩

end TokenSlidingDistances
