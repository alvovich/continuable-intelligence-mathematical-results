import TokenSlidingDistances.Shortest.Gluing
namespace TokenSlidingDistances

universe u v

theorem logged_walk_postfix {σ : Type u} {Tag : Type v}
    {step : Tag → ℕ → σ → σ → Prop} {n : ℕ} {x y : σ × List Tag}
    (h : Walk (LoggedEdge step) n x y) : ∃ extra, y.2 = x.2 ++ extra := by
  induction h with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons he _ ih =>
    obtain ⟨tag, _, hlog⟩ := he
    obtain ⟨rest, hrest⟩ := ih
    exact ⟨tag :: rest, by rw [hrest, hlog, List.append_assoc]; rfl⟩

/-- Factor an exact-cost tagged walk at the boundary of two prescribed log pieces. -/
theorem split_logged_walk {σ : Type u} {Tag : Type v}
    {step : Tag → ℕ → σ → σ → Prop} {n : ℕ} {x y : σ × List Tag}
    (h : Walk (LoggedEdge step) n x y) (left right : List Tag)
    (hlog : y.2 = x.2 ++ (left ++ right)) :
    ∃ q : σ, ∃ a b : ℕ, n = a + b ∧
      Walk (LoggedEdge step) a x (q, x.2 ++ left) ∧
      Walk (LoggedEdge step) b (q, x.2 ++ left) y := by
  induction h generalizing left right with
  | nil s =>
    have hlen := congrArg List.length hlog
    simp only [List.length_append] at hlen
    have hleft : left = [] := List.length_eq_zero_iff.1 (by omega)
    rw [hleft]
    exact ⟨s.1, 0, 0, rfl, by simpa using (Walk.nil (edge := LoggedEdge step) s),
      by simpa using (Walk.nil (edge := LoggedEdge step) s)⟩
  | @cons ha ht x y z he rest ih =>
    cases left with
    | nil =>
      refine ⟨x.1, 0, ha + ht, by simp, ?_, ?_⟩
      · simpa using (Walk.nil (edge := LoggedEdge step) x)
      · simpa using Walk.cons he rest
    | cons lead left =>
      obtain ⟨tag, hstep, heq⟩ := he
      obtain ⟨extra, hextra⟩ := logged_walk_postfix rest
      have heq' : z.2 = x.2 ++ (tag :: extra) := by
        rw [hextra, heq, List.append_assoc]
        rfl
      have htail : tag :: extra = lead :: (left ++ right) :=
        (List.append_right_inj x.2).mp (heq'.symm.trans hlog)
      have htag := (List.cons.inj htail).1
      have hrest := (List.cons.inj htail).2
      subst lead
      rw [hrest] at hextra
      obtain ⟨q,a,b,hcost,hleft,hright⟩ := ih left right hextra
      have hlog' : y.2 ++ left = x.2 ++ (tag :: left) := by
        rw [heq, List.append_assoc]
        rfl
      rw [hlog'] at hleft hright
      exact ⟨q, ha + a, b, by rw [hcost, Nat.add_assoc], Walk.cons ⟨tag, hstep, heq⟩ hleft, hright⟩

theorem same_log_walk_eq {σ : Type u} {Tag : Type v}
    {step : Tag → ℕ → σ → σ → Prop} {n : ℕ} {x y : σ × List Tag}
    (h : Walk (LoggedEdge step) n x y) (he : y.2 = x.2) : n = 0 ∧ x = y := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hstep hrest =>
    obtain ⟨tag, _, ht⟩ := hstep
    obtain ⟨extra, hext⟩ := logged_walk_postfix hrest
    rw [hext, ht] at he
    have hlen := congrArg List.length he
    simp only [List.length_append, List.length_singleton] at hlen
    omega

/-- A walk with a single logged tag is exactly one corresponding edge. -/
theorem logged_single_edge {σ : Type u} {Tag : Type v}
    {step : Tag → ℕ → σ → σ → Prop} {n : ℕ} {x y : σ × List Tag} {tag : Tag}
    (h : Walk (LoggedEdge step) n x y) (he : y.2 = x.2 ++ [tag]) : step tag n x.1 y.1 := by
  cases h with
  | nil =>
    have hlen := congrArg List.length he
    simp at hlen
  | cons hstep hrest =>
    obtain ⟨actual, ha, hta⟩ := hstep
    obtain ⟨extra, hext⟩ := logged_walk_postfix hrest
    have hlog := hext
    rw [hta, List.append_assoc] at hlog
    have htail : actual :: extra = [tag] :=
      (List.append_right_inj _).mp (hlog.symm.trans he)
    obtain ⟨hact, hex⟩ := List.cons.inj htail
    subst actual
    rw [hex, List.append_nil] at hext
    obtain ⟨hb, hyz⟩ := same_log_walk_eq hrest hext
    rw [← hyz, hb, Nat.add_zero]
    exact ha

end TokenSlidingDistances
