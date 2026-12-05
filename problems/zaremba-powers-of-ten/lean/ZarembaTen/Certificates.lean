import ZarembaTen.Pairs

set_option autoImplicit false

namespace ZarembaTen

open Mat

/-! The seven pairs from which the recursion starts. -/

/-- A pair with the denominator `2 * 10 ^ 3`. -/
theorem pair_2000 : Pair 2000 := by
  refine ⟨[4, 1, 5, 2, 1, 4, 1],
    [1, 2, 2, 2, 5, 5],
    [4, 1, 5, 2, 1, 4, 1, 3],
    [1, 2, 2, 2, 5, 5, 3, 1],
    ⟨4, _, by omega, by omega, rfl⟩, ⟨2, _, by omega, by omega, rfl⟩,
    by simp [Letters], by simp [Letters], ?_, ?_, ?_, ?_, ?_,
    .inl ⟨⟨2, by omega, by omega, rfl⟩, ⟨3, by omega, by omega, rfl⟩, ?_⟩⟩ <;>
  norm_num [mat, det]

/-- A pair with the denominator `10 ^ 4`. -/
theorem pair_10000 : Pair 10000 := by
  refine ⟨[4, 3, 3, 1, 1, 3, 1, 4, 1],
    [1, 2, 1, 2, 1, 3, 1, 1, 3, 5],
    [4, 3, 3, 1, 1, 3, 1, 4, 1, 3],
    [1, 2, 1, 2, 1, 3, 1, 1, 3, 5, 3, 1],
    ⟨4, _, by omega, by omega, rfl⟩, ⟨2, _, by omega, by omega, rfl⟩,
    by simp [Letters], by simp [Letters], ?_, ?_, ?_, ?_, ?_,
    .inl ⟨⟨2, by omega, by omega, rfl⟩, ⟨3, by omega, by omega, rfl⟩, ?_⟩⟩ <;>
  norm_num [mat, det]

/-- A pair with the denominator `2 * 10 ^ 4`. -/
theorem pair_20000 : Pair 20000 := by
  refine ⟨[4, 1, 3, 4, 1, 1, 5, 3, 1],
    [1, 2, 2, 4, 3, 1, 1, 2, 4, 2],
    [4, 1, 3, 4, 1, 1, 5, 3, 1, 4],
    [1, 2, 2, 4, 3, 1, 1, 2, 4, 2, 2, 1],
    ⟨4, _, by omega, by omega, rfl⟩, ⟨2, _, by omega, by omega, rfl⟩,
    by simp [Letters], by simp [Letters], ?_, ?_, ?_, ?_, ?_,
    .inl ⟨⟨3, by omega, by omega, rfl⟩, ⟨2, by omega, by omega, rfl⟩, ?_⟩⟩ <;>
  norm_num [mat, det]

/-- A pair with the denominator `10 ^ 5`. -/
theorem pair_100000 : Pair 100000 := by
  refine ⟨[4, 1, 3, 5, 1, 4, 5, 4, 1, 1],
    [1, 2, 2, 4, 2, 2, 2, 1, 4, 1, 2, 1, 1],
    [4, 1, 3, 5, 1, 4, 5, 4, 1, 1, 2, 1],
    [1, 2, 2, 4, 2, 2, 2, 1, 4, 1, 2, 1, 1, 4],
    ⟨4, _, by omega, by omega, rfl⟩, ⟨2, _, by omega, by omega, rfl⟩,
    by simp [Letters], by simp [Letters], ?_, ?_, ?_, ?_, ?_,
    .inr ⟨⟨2, by omega, by omega, rfl⟩, ⟨3, by omega, by omega, rfl⟩, ?_⟩⟩ <;>
  norm_num [mat, det]

/-- A pair with the denominator `2 * 10 ^ 5`. -/
theorem pair_200000 : Pair 200000 := by
  refine ⟨[4, 1, 5, 3, 4, 1, 3, 4, 4, 1],
    [1, 2, 2, 2, 4, 1, 4, 3, 1, 3, 1, 2, 2],
    [4, 1, 5, 3, 4, 1, 3, 4, 4, 1, 3, 1],
    [1, 2, 2, 2, 4, 1, 4, 3, 1, 3, 1, 2, 2, 3],
    ⟨4, _, by omega, by omega, rfl⟩, ⟨2, _, by omega, by omega, rfl⟩,
    by simp [Letters], by simp [Letters], ?_, ?_, ?_, ?_, ?_,
    .inr ⟨⟨3, by omega, by omega, rfl⟩, ⟨2, by omega, by omega, rfl⟩, ?_⟩⟩ <;>
  norm_num [mat, det]

/-- A pair with the denominator `10 ^ 6`. -/
theorem pair_1000000 : Pair 1000000 := by
  refine ⟨[4, 2, 4, 1, 4, 5, 3, 1, 1, 3, 1, 5],
    [1, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1, 3, 1, 1, 3, 5, 1],
    [4, 2, 4, 1, 4, 5, 3, 1, 1, 3, 1, 5, 3, 1],
    [1, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1, 3, 1, 1, 3, 5, 1, 3],
    ⟨4, _, by omega, by omega, rfl⟩, ⟨2, _, by omega, by omega, rfl⟩,
    by simp [Letters], by simp [Letters], ?_, ?_, ?_, ?_, ?_,
    .inr ⟨⟨3, by omega, by omega, rfl⟩, ⟨2, by omega, by omega, rfl⟩, ?_⟩⟩ <;>
  norm_num [mat, det]

/-- A pair with the denominator `2 * 10 ^ 6`. -/
theorem pair_2000000 : Pair 2000000 := by
  refine ⟨[4, 1, 3, 1, 1, 1, 4, 3, 1, 1, 2, 4, 1, 1, 1, 3, 1],
    [1, 2, 2, 3, 2, 3, 4, 1, 1, 5, 3, 2, 3, 2],
    [4, 1, 3, 1, 1, 1, 4, 3, 1, 1, 2, 4, 1, 1, 1, 3, 1, 4],
    [1, 2, 2, 3, 2, 3, 4, 1, 1, 5, 3, 2, 3, 2, 2, 1],
    ⟨4, _, by omega, by omega, rfl⟩, ⟨2, _, by omega, by omega, rfl⟩,
    by simp [Letters], by simp [Letters], ?_, ?_, ?_, ?_, ?_,
    .inl ⟨⟨3, by omega, by omega, rfl⟩, ⟨2, by omega, by omega, rfl⟩, ?_⟩⟩ <;>
  norm_num [mat, det]

end ZarembaTen
