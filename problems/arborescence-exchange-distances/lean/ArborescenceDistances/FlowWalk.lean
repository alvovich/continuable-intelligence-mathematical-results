import ArborescenceDistances.BreadthTrace

/-! # A shortest explicit path visits each vertex once -/

namespace ArborescenceDistances

variable {X : Type*} {edge : X → X → Bool}

theorem SearchTrace.walk {s t : X} {n : ℕ} {xs : List X}
    (trace : SearchTrace edge s t n xs) : Walk (fun u v => edge u v = true) n s t := by
  induction trace with
  | stop => exact Walk.refl _
  | extend h _ ih =>
    simpa only [Nat.add_comm] using TokenSlidingDistances.Walk.cons ⟨rfl, h⟩ ih

theorem SearchTrace.first {s t : X} {n : ℕ} {xs : List X}
    (trace : SearchTrace edge s t n xs) : ∃ ys, xs = s :: ys := by
  cases trace <;> exact ⟨_, rfl⟩

theorem SearchTrace.to_target {s t u : X} {n : ℕ} {xs : List X}
    (trace : SearchTrace edge s t n xs) (hu : u ∈ xs) :
    ∃ m ≤ n, Walk (fun p q => edge p q = true) m u t := by
  induction trace with
  | stop p =>
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨0, le_rfl, Walk.refl _⟩
  | @extend p q z n rest h tail ih =>
    rcases List.mem_cons.mp hu with rfl | hm
    · exact ⟨n + 1, le_rfl, (tail.extend h).walk⟩
    · obtain ⟨d, hd, hw⟩ := ih hm
      exact ⟨d, hd.trans (Nat.le_succ _), hw⟩

theorem SearchTrace.nodup_of_shortest {s t : X} {n : ℕ} {xs : List X}
    (trace : SearchTrace edge s t n xs)
    (shortest : Shortest (fun x y => edge x y = true) n s t) :
    xs.Nodup := by
  induction trace with
  | stop => simp
  | @extend a b t n rest h trace ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ⟨trace.walk, ?_⟩⟩
    · intro ha
      obtain ⟨d, hd, hw⟩ := trace.to_target ha
      have hb := shortest.2 d hw
      omega
    · intro d hp
      have path : Walk (fun u v => edge u v = true) (d + 1) a t := by
        simpa only [Nat.add_comm] using TokenSlidingDistances.Walk.cons ⟨rfl, h⟩ hp
      have hb := shortest.2 _ path
      omega

end ArborescenceDistances
