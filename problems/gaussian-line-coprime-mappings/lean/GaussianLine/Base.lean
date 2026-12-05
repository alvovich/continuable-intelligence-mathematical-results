import GaussianLine.Degrees
import GaussianLine.Descent
import GaussianLine.Hall

/-!
# Lengths for which Hall's condition holds
-/

set_option autoImplicit false

namespace GaussianLine

open Finset

/-- The progression `i₀, i₀ + 2, …` with `N` terms. -/
noncomputable def prog (i₀ : ℤ) (N : ℕ) : Finset ℤ := (Ico (0 : ℤ) N).image fun x => i₀ + 2 * x

theorem mem_prog {i₀ a : ℤ} {N : ℕ} :
    a ∈ prog i₀ N ↔ i₀ ≤ a ∧ a < i₀ + 2 * N ∧ (a - i₀) % 2 = 0 := by
  simp only [prog, mem_image, mem_Ico]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(a - i₀) / 2, by omega, by omega⟩

theorem card_prog (i₀ : ℤ) (N : ℕ) : #(prog i₀ N) = N := by
  rw [prog, card_image_of_injective _ (fun x y h => by simpa using h)]
  simp

open Classical in
/-- Few vertices of small degree on one side. -/
theorem one_side {α₀ δ : GaussianInt} (hδ : IsCoprime δ.re δ.im) (h : IsCoprime α₀ δ)
    {n N z : ℕ} {i₀ j₀ : ℤ} (hz : 2 ≤ z) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hd : ∀ a ∈ prog i₀ N, ∀ b ∈ prog j₀ N, (b - a) % 2 = 1 ∧ (b - a).natAbs < 2 * n)
    (hmin : ∀ a ∈ prog i₀ N,
      m₀ ≤ #{b ∈ prog j₀ N | IsCoprime (pt α₀ δ a) (pt α₀ δ b)})
    (C1 : 10000 * (20 * N / (z : ℝ) ^ 2 + 4 * harm (2 * n) ^ 2 + 2) ≤ m₀ / 100)
    (C2 : 10000 * (2 ^ z * (N + 2 * N * harm (2 * n) + 2 * (2 * n : ℕ))) ≤ m₀ ^ 2)
    (C3 : (4 : ℝ) ^ z ≤ N / 10) (t : ℕ) (ht : 2 * t < N) :
    #{a ∈ prog i₀ N | #{b ∈ prog j₀ N | IsCoprime (pt α₀ δ a) (pt α₀ δ b)} ≤ t} ≤ t := by
  obtain ⟨R, hR, hRm⟩ := exists_marked hδ h i₀
  have hmemA : ∀ x ∈ Ico (0 : ℤ) N, i₀ + 2 * x ∈ prog i₀ N := fun x hx =>
    mem_image_of_mem _ hx
  have hmemB : ∀ x ∈ Ico (0 : ℤ) N, j₀ + 2 * x ∈ prog j₀ N := fun x hx =>
    mem_image_of_mem _ hx
  have key := few_small_degrees hz R hR
    (fun x => #{b ∈ prog j₀ N | IsCoprime (pt α₀ δ (i₀ + 2 * x)) (pt α₀ δ b)})
    (fun x => j₀ - i₀ - 2 * x) hm₀ (fun x hx => hmin _ (hmemA x hx)) (by
      intro x hx
      refine card_le_card_of_injOn (fun y => j₀ + 2 * y) ?_ (fun y _ y' _ hyy => by
        simpa using hyy)
      intro y hy
      obtain ⟨hy0, hy1⟩ := mem_filter.1 (mem_coe.1 hy)
      refine mem_coe.2 (mem_filter.2 ⟨hmemB y hy0, coprime_of_diff h ?_⟩)
      obtain ⟨d1, d2⟩ := hd _ (hmemA x hx) _ (hmemB y hy0)
      rw [Int.isCoprime_iff_nat_coprime]
      refine Nat.coprime_of_dvd fun p hp hpd hpQ => ?_
      have hpd' : (p : ℤ) ∣ j₀ + 2 * y - (i₀ + 2 * x) := Int.natCast_dvd.2 hpd
      have hp2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨w, hw⟩ := hpd'
        push_cast at hw
        omega
      have hpos : 0 < (j₀ + 2 * y - (i₀ + 2 * x)).natAbs := by omega
      have hpL : p < 2 * n := lt_of_le_of_lt (Nat.le_of_dvd hpos hpd) d2
      refine hy1 p (mem_oddPrimes.2 ⟨hpL, hp, hp2⟩) (hRm p hp hp2 x (Int.natCast_dvd.2 hpQ)) ?_
      have e : j₀ - i₀ - 2 * x + 2 * y = j₀ + 2 * y - (i₀ + 2 * x) := by ring
      rw [e]
      exact hpd') C1 C2 C3 t ht
  refine le_trans ?_ key
  refine (card_le_card (t := ({x ∈ Ico (0 : ℤ) N | #{b ∈ prog j₀ N |
    IsCoprime (pt α₀ δ (i₀ + 2 * x)) (pt α₀ δ b)} ≤ t}).image fun x => i₀ + 2 * x) ?_).trans
    card_image_le
  intro a ha
  obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ha1
  exact mem_image_of_mem _ (mem_filter.2 ⟨hx, ha2⟩)

/-- A coprime matching of two progressions of opposite parity. -/
theorem match_prog {α₀ δ : GaussianInt} (hδ : IsCoprime δ.re δ.im) (h : IsCoprime α₀ δ)
    {n N z : ℕ} {i₀ j₀ : ℤ} (hz : 2 ≤ z) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hodd : (j₀ - i₀) % 2 = 1) (hlo : (n : ℤ) - 1 ≤ j₀ - i₀) (hhi : j₀ - i₀ ≤ n + 1)
    (hN1 : n ≤ 2 * N + 1) (hN2 : 2 * N ≤ n + 1)
    {T T' : Finset ℕ} (hT : ∀ s ∈ T, IsInert (lineDet α₀ δ) s ∧ n + 8 ≤ 2 * s ∧ s + 3 ≤ n)
    (hT' : ∀ s ∈ T', IsInert (lineDet α₀ δ) s ∧ n + 1 ≤ s ∧ 2 * s + 8 ≤ 3 * n)
    (hTm : m₀ ≤ #T) (hTm' : m₀ ≤ #T')
    (C1 : 10000 * (20 * N / (z : ℝ) ^ 2 + 4 * harm (2 * n) ^ 2 + 2) ≤ m₀ / 100)
    (C2 : 10000 * (2 ^ z * (N + 2 * N * harm (2 * n) + 2 * (2 * n : ℕ))) ≤ m₀ ^ 2)
    (C3 : (4 : ℝ) ^ z ≤ N / 10) :
    ∃ g : ℤ → ℤ, Set.BijOn g (prog i₀ N) (prog j₀ N) ∧
      ∀ a ∈ prog i₀ N, IsCoprime (pt α₀ δ a) (pt α₀ δ (g a)) := by
  classical
  refine hall_of_degrees _ _ (fun a b => IsCoprime (pt α₀ δ a) (pt α₀ δ b)) ?_ ?_ ?_
  · rw [card_prog, card_prog]
  · rw [card_prog]
    refine one_side hδ h hz hm₀ ?_ ?_ C1 C2 C3
    · intro a ha b hb
      rw [mem_prog] at ha hb
      omega
    · intro a ha
      have hinj : ∀ U : Finset ℕ, (∀ s ∈ U, IsInert (lineDet α₀ δ) s ∧ a + s ∈ prog j₀ N) →
          #U ≤ #{b ∈ prog j₀ N | IsCoprime (pt α₀ δ a) (pt α₀ δ b)} := by
        intro U hU
        refine card_le_card_of_injOn (fun s => a + (s : ℤ)) ?_ (fun s _ s' _ hss => by
          simpa using hss)
        intro s hs
        exact mem_coe.2 (mem_filter.2 ⟨(hU s hs).2, (hU s hs).1.shift h (by ring)⟩)
      rw [mem_prog] at ha
      by_cases hx : 2 * (a - i₀) ≤ n
      · refine hTm'.trans (Nat.cast_le.2 (hinj T' fun s hs => ⟨(hT' s hs).1, ?_⟩))
        have hs1 := hT' s hs
        have hs2 := hs1.1.odd
        rw [mem_prog]
        omega
      · refine hTm.trans (Nat.cast_le.2 (hinj T fun s hs => ⟨(hT s hs).1, ?_⟩))
        have hs1 := hT s hs
        have hs2 := hs1.1.odd
        rw [mem_prog]
        omega
  · rw [card_prog]
    simp only [isCoprime_comm (x := pt α₀ δ _) (y := pt α₀ δ _)]
    refine one_side hδ h hz hm₀ ?_ ?_ C1 C2 C3
    · intro a ha b hb
      rw [mem_prog] at ha hb
      omega
    · intro b hb
      have hinj : ∀ U : Finset ℕ, (∀ s ∈ U, IsInert (lineDet α₀ δ) s ∧ b - s ∈ prog i₀ N) →
          #U ≤ #{a ∈ prog i₀ N | IsCoprime (pt α₀ δ b) (pt α₀ δ a)} := by
        intro U hU
        refine card_le_card_of_injOn (fun s => b - (s : ℤ)) ?_ (fun s _ s' _ hss => by
          simpa using hss)
        intro s hs
        exact mem_coe.2 (mem_filter.2 ⟨(hU s hs).2, ((hU s hs).1.shift h (by ring)).symm⟩)
      rw [mem_prog] at hb
      by_cases hx : 2 * (b - j₀) ≤ n
      · refine hTm.trans (Nat.cast_le.2 (hinj T fun s hs => ⟨(hT s hs).1, ?_⟩))
        have hs1 := hT s hs
        have hs2 := hs1.1.odd
        rw [mem_prog]
        omega
      · refine hTm'.trans (Nat.cast_le.2 (hinj T' fun s hs => ⟨(hT' s hs).1, ?_⟩))
        have hs1 := hT' s hs
        have hs2 := hs1.1.odd
        rw [mem_prog]
        omega

/-- Gluing the matchings of the two parity classes. -/
theorem glue {E : ℤ → ℤ → Prop} {k : ℤ} {n N₁ N₂ : ℕ} {j₁ j₂ : ℤ} (hN₁ : N₁ = (n + 1) / 2)
    (hN₂ : N₂ = n / 2) (hj₁ : j₁ = k + n + (n + 1) % 2) (hj₂ : j₂ = k + n + n % 2)
    {g₁ g₂ : ℤ → ℤ} (h₁ : Set.BijOn g₁ (prog k N₁) (prog j₁ N₁))
    (h₂ : Set.BijOn g₂ (prog (k + 1) N₂) (prog j₂ N₂))
    (e₁ : ∀ a ∈ prog k N₁, E a (g₁ a)) (e₂ : ∀ a ∈ prog (k + 1) N₂, E a (g₂ a)) :
    ∃ g : ℤ → ℤ, Set.BijOn g (Set.Ico k (k + n)) (Set.Ico (k + n) (k + 2 * n)) ∧
      ∀ a ∈ Set.Ico k (k + n), E a (g a) := by
  have hA : ∀ a, k ≤ a → a < k + n →
      ((a - k) % 2 = 0 ∧ a ∈ prog k N₁) ∨ (¬ (a - k) % 2 = 0 ∧ a ∈ prog (k + 1) N₂) := by
    intro a h1 h2
    rw [mem_prog, mem_prog]
    omega
  have m₁ : ∀ a ∈ prog k N₁, g₁ a ∈ prog j₁ N₁ := fun a ha => h₁.mapsTo ha
  have m₂ : ∀ a ∈ prog (k + 1) N₂, g₂ a ∈ prog j₂ N₂ := fun a ha => h₂.mapsTo ha
  refine ⟨fun a => if (a - k) % 2 = 0 then g₁ a else g₂ a, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ⟨a1, a2⟩
    dsimp only
    rcases hA a a1 a2 with ⟨hp, ha⟩ | ⟨hp, ha⟩
    · rw [if_pos hp]
      have := mem_prog.1 (m₁ a ha)
      exact ⟨by omega, by omega⟩
    · rw [if_neg hp]
      have := mem_prog.1 (m₂ a ha)
      exact ⟨by omega, by omega⟩
  · intro a ⟨a1, a2⟩ b ⟨b1, b2⟩ hab
    dsimp only at hab
    rcases hA a a1 a2 with ⟨hp, ha⟩ | ⟨hp, ha⟩ <;> rcases hA b b1 b2 with ⟨hq, hb⟩ | ⟨hq, hb⟩
    · rw [if_pos hp, if_pos hq] at hab
      exact h₁.injOn ha hb hab
    · rw [if_pos hp, if_neg hq] at hab
      have u1 := mem_prog.1 (m₁ a ha)
      have u2 := mem_prog.1 (m₂ b hb)
      omega
    · rw [if_neg hp, if_pos hq] at hab
      have u1 := mem_prog.1 (m₂ a ha)
      have u2 := mem_prog.1 (m₁ b hb)
      omega
    · rw [if_neg hp, if_neg hq] at hab
      exact h₂.injOn ha hb hab
  · intro y ⟨y1, y2⟩
    have hy : y ∈ prog j₁ N₁ ∨ y ∈ prog j₂ N₂ := by
      rw [mem_prog, mem_prog]
      omega
    rcases hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := h₁.surjOn (mem_coe.2 hy)
      have ha' := mem_prog.1 (mem_coe.1 ha)
      refine ⟨a, ⟨by omega, by omega⟩, ?_⟩
      dsimp only
      rw [if_pos ha'.2.2]
    · obtain ⟨a, ha, rfl⟩ := h₂.surjOn (mem_coe.2 hy)
      have ha' := mem_prog.1 (mem_coe.1 ha)
      refine ⟨a, ⟨by omega, by omega⟩, ?_⟩
      dsimp only
      rw [if_neg (by omega)]
  · intro a ⟨a1, a2⟩
    dsimp only
    rcases hA a a1 a2 with ⟨hp, ha⟩ | ⟨hp, ha⟩
    · rw [if_pos hp]
      exact e₁ a ha
    · rw [if_neg hp]
      exact e₂ a ha

/-- A length with enough inert differences and the numerical conditions is good. -/
theorem good_of_windows {α₀ δ : GaussianInt} (hδ : IsCoprime δ.re δ.im) (h : IsCoprime α₀ δ)
    {n z : ℕ} (hn : 3 ≤ n) (hz : 2 ≤ z) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {T T' : Finset ℕ} (hT : ∀ s ∈ T, IsInert (lineDet α₀ δ) s ∧ n + 8 ≤ 2 * s ∧ s + 3 ≤ n)
    (hT' : ∀ s ∈ T', IsInert (lineDet α₀ δ) s ∧ n + 1 ≤ s ∧ 2 * s + 8 ≤ 3 * n)
    (hTm : m₀ ≤ #T) (hTm' : m₀ ≤ #T')
    (C1 : 10000 * (20 * n / (z : ℝ) ^ 2 + 4 * harm (2 * n) ^ 2 + 2) ≤ m₀ / 100)
    (C2 : 10000 * (2 ^ z * (n + 2 * n * harm (2 * n) + 4 * n)) ≤ m₀ ^ 2)
    (C3 : (4 : ℝ) ^ z ≤ n / 30) : Good α₀ δ n := by
  intro k
  have hH := harm_nonneg (2 * n)
  have conds : ∀ N : ℕ, n ≤ 2 * N + 1 → 2 * N ≤ n + 1 →
      10000 * (20 * N / (z : ℝ) ^ 2 + 4 * harm (2 * n) ^ 2 + 2) ≤ m₀ / 100 ∧
      10000 * (2 ^ z * (N + 2 * N * harm (2 * n) + 2 * (2 * n : ℕ))) ≤ m₀ ^ 2 ∧
      (4 : ℝ) ^ z ≤ N / 10 := by
    intro N h1 h2
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    have hnN : (n : ℝ) ≤ 3 * N := by exact_mod_cast (by omega : n ≤ 3 * N)
    refine ⟨le_trans ?_ C1, le_trans ?_ C2, by linarith⟩
    · gcongr
    · have e : (2 : ℝ) * ((2 * n : ℕ) : ℝ) = 4 * n := by
        push_cast
        ring
      rw [e]
      gcongr
  obtain ⟨a1, a2, a3⟩ := conds ((n + 1) / 2) (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := conds (n / 2) (by omega) (by omega)
  obtain ⟨g₁, h₁, e₁⟩ := match_prog hδ h (n := n) (N := (n + 1) / 2) (i₀ := k)
    (j₀ := k + n + (n + 1) % 2) hz hm₀ (by omega) (by omega) (by omega) (by omega) (by omega)
    hT hT' hTm hTm' a1 a2 a3
  obtain ⟨g₂, h₂, e₂⟩ := match_prog hδ h (n := n) (N := n / 2) (i₀ := k + 1)
    (j₀ := k + n + n % 2) hz hm₀ (by omega) (by omega) (by omega) (by omega) (by omega)
    hT hT' hTm hTm' b1 b2 b3
  exact glue (E := fun a b => IsCoprime (pt α₀ δ a) (pt α₀ δ b)) rfl rfl rfl rfl h₁ h₂ e₁ e₂

end GaussianLine
