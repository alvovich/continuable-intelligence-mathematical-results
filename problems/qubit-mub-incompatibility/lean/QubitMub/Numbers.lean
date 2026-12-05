import Mathlib

/-!
# Two polynomial inequalities

`sqrt_bound` is used for the cell of the large overlap, `cell_bound` for the cells in its row and
column. The second one is proved by Bernstein coefficients on six rectangles.
-/

set_option autoImplicit false

namespace QubitMub

/-- One minus the bound of the cells in the row of the large overlap, with `√2` replaced by `1.4143`
and the weight `(3 / 8) (2 - u)`. -/
noncomputable def certPoly (u y : ℝ) : ℝ :=
  1 - 3 / 8 * (2 - u) * ((1 - u) * (1 + 14143 / 10000 * u) +
    (1 + 14143 / 10000 * ((1 - u) + u * y)) * (u - u ^ 2 + u ^ 2 * (4 * y * (1 - y))) -
    2 * (14143 / 10000) * (1 - u) ^ 2 * u * (1 - y))

private theorem box0 {u y : ℝ} (h1 : 0 ≤ u) (h2 : u ≤ 1 / 4) (h3 : 0 ≤ y)
    (h4 : y ≤ 1) : 0 ≤ certPoly u y := by
  obtain ⟨p, hp⟩ : ∃ p, p = u - 0 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = 1 / 4 - u := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = y - 0 := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = 1 - y := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by linarith
  have hp0' : 0 ≤ p' := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr0' : 0 ≤ r' := by linarith
  have key : certPoly u y * 20000 =
      5120000 * (p' ^ 5 * r' ^ 3) +
      15360000 * (p' ^ 5 * r * r' ^ 2) +
      15360000 * (p' ^ 5 * r ^ 2 * r') +
      5120000 * (p' ^ 5 * r ^ 3) +
      27520000 * (p * p' ^ 4 * r' ^ 3) +
      71698176 * (p * p' ^ 4 * r * r' ^ 2) +
      60836352 * (p * p' ^ 4 * r ^ 2 * r') +
      16658176 * (p * p' ^ 4 * r ^ 3) +
      58482272 * (p ^ 2 * p' ^ 3 * r' ^ 3) +
      128159520 * (p ^ 2 * p' ^ 3 * r * r' ^ 2) +
      90143136 * (p ^ 2 * p' ^ 3 * r ^ 2 * r') +
      20465888 * (p ^ 2 * p' ^ 3 * r ^ 3) +
      61915964 * (p ^ 3 * p' ^ 2 * r' ^ 3) +
      110724960 * (p ^ 3 * p' ^ 2 * r * r' ^ 2) +
      59640444 * (p ^ 3 * p' ^ 2 * r ^ 2 * r') +
      12189176 * (p ^ 3 * p' ^ 2 * r ^ 3) +
      32822683 * (p ^ 4 * p' * r' ^ 3) +
      46709490 * (p ^ 4 * p' * r * r' ^ 2) +
      15354459 * (p ^ 4 * p' * r ^ 2 * r') +
      4013392 * (p ^ 4 * p' * r ^ 3) +
      6988991 * (p ^ 5 * r' ^ 3) +
      7805874 * (p ^ 5 * r * r' ^ 2) +
      380799 * (p ^ 5 * r ^ 2 * r') +
      751928 * (p ^ 5 * r ^ 3) := by
    subst hp hp' hr hr'
    unfold certPoly
    ring
  have : 0 ≤ certPoly u y * 20000 := by rw [key]; positivity
  linarith

private theorem box1 {u y : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 1 / 2) (h3 : 0 ≤ y)
    (h4 : y ≤ 1 / 2) : 0 ≤ certPoly u y := by
  obtain ⟨p, hp⟩ : ∃ p, p = u - 1 / 4 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = 1 / 2 - u := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = y - 0 := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = 1 / 2 - y := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by linarith
  have hp0' : 0 ≤ p' := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr0' : 0 ≤ r' := by linarith
  have key : certPoly u y * 5000 =
      13977982 * (p' ^ 5 * r' ^ 3) +
      28772847 * (p' ^ 5 * r * r' ^ 2) +
      18479760 * (p' ^ 5 * r ^ 2 * r') +
      3981898 * (p' ^ 5 * r ^ 3) +
      74134454 * (p * p' ^ 4 * r' ^ 3) +
      142550931 * (p * p' ^ 4 * r * r' ^ 2) +
      81176856 * (p * p' ^ 4 * r ^ 2 * r') +
      15093974 * (p * p' ^ 4 * r ^ 3) +
      157788280 * (p ^ 2 * p' ^ 3 * r' ^ 3) +
      285966420 * (p ^ 2 * p' ^ 3 * r * r' ^ 2) +
      143643576 * (p ^ 2 * p' ^ 3 * r ^ 2 * r') +
      22593508 * (p ^ 2 * p' ^ 3 * r ^ 3) +
      168776800 * (p ^ 3 * p' ^ 2 * r' ^ 3) +
      292797600 * (p ^ 3 * p' ^ 2 * r * r' ^ 2) +
      131043216 * (p ^ 3 * p' ^ 2 * r ^ 2 * r') +
      17544808 * (p ^ 3 * p' ^ 2 * r ^ 3) +
      90751808 * (p ^ 4 * p' * r' ^ 3) +
      153653568 * (p ^ 4 * p' * r * r' ^ 2) +
      63124896 * (p ^ 4 * p' * r ^ 2 * r') +
      7690640 * (p ^ 4 * p' * r ^ 3) +
      19606816 * (p ^ 5 * r' ^ 3) +
      33044304 * (p ^ 5 * r * r' ^ 2) +
      13028160 * (p ^ 5 * r ^ 2 * r') +
      1627264 * (p ^ 5 * r ^ 3) := by
    subst hp hp' hr hr'
    unfold certPoly
    ring
  have : 0 ≤ certPoly u y * 5000 := by rw [key]; positivity
  linarith

private theorem box2 {u y : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 3 / 8) (h3 : 1 / 2 ≤ y)
    (h4 : y ≤ 3 / 4) : 0 ≤ certPoly u y := by
  obtain ⟨p, hp⟩ : ∃ p, p = u - 1 / 4 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = 3 / 8 - u := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = y - 1 / 2 := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = 3 / 4 - y := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by linarith
  have hp0' : 0 ≤ p' := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr0' : 0 ≤ r' := by linarith
  have key : certPoly u y * 2500 =
      509682944 * (p' ^ 5 * r' ^ 3) +
      1110868608 * (p' ^ 5 * r * r' ^ 2) +
      812977056 * (p' ^ 5 * r ^ 2 * r') +
      216543440 * (p' ^ 5 * r ^ 3) +
      2240221696 * (p * p' ^ 4 * r' ^ 3) +
      4526576640 * (p * p' ^ 4 * r * r' ^ 2) +
      3040876128 * (p * p' ^ 4 * r ^ 2 * r') +
      785070064 * (p * p' ^ 4 * r ^ 3) +
      3929228288 * (p ^ 2 * p' ^ 3 * r' ^ 3) +
      7231149696 * (p ^ 2 * p' ^ 3 * r * r' ^ 2) +
      4322347056 * (p ^ 2 * p' ^ 3 * r ^ 2 * r') +
      1098155576 * (p ^ 2 * p' ^ 3 * r ^ 3) +
      3451330496 * (p ^ 3 * p' ^ 2 * r' ^ 3) +
      5660325792 * (p ^ 3 * p' ^ 2 * r * r' ^ 2) +
      2859420192 * (p ^ 3 * p' ^ 2 * r ^ 2 * r') +
      748181312 * (p ^ 3 * p' ^ 2 * r ^ 3) +
      1526769328 * (p ^ 4 * p' * r' ^ 3) +
      2177468856 * (p ^ 4 * p' * r * r' ^ 2) +
      849145578 * (p ^ 4 * p' * r ^ 2 * r') +
      259161949 * (p ^ 4 * p' * r ^ 3) +
      274128368 * (p ^ 5 * r' ^ 3) +
      332584728 * (p ^ 5 * r * r' ^ 2) +
      84173370 * (p ^ 5 * r ^ 2 * r') +
      40609589 * (p ^ 5 * r ^ 3) := by
    subst hp hp' hr hr'
    unfold certPoly
    ring
  have : 0 ≤ certPoly u y * 2500 := by rw [key]; positivity
  linarith

private theorem box3 {u y : ℝ} (h1 : 3 / 8 ≤ u) (h2 : u ≤ 1 / 2) (h3 : 1 / 2 ≤ y)
    (h4 : y ≤ 5 / 8) : 0 ≤ certPoly u y := by
  obtain ⟨p, hp⟩ : ∃ p, p = u - 3 / 8 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = 1 / 2 - u := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = y - 1 / 2 := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = 5 / 8 - y := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by linarith
  have hp0' : 0 ≤ p' := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr0' : 0 ≤ r' := by linarith
  have key : certPoly u y * 2500 =
      2193026944 * (p' ^ 5 * r' ^ 3) +
      4619879328 * (p' ^ 5 * r * r' ^ 2) +
      3143455860 * (p' ^ 5 * r ^ 2 * r') +
      731496055 * (p' ^ 5 * r ^ 3) +
      9716114816 * (p * p' ^ 4 * r' ^ 3) +
      19167685920 * (p * p' ^ 4 * r * r' ^ 2) +
      11865776052 * (p * p' ^ 4 * r ^ 2 * r') +
      2502414839 * (p * p' ^ 4 * r ^ 3) +
      17618484736 * (p ^ 2 * p' ^ 3 * r' ^ 3) +
      32603583360 * (p ^ 2 * p' ^ 3 * r * r' ^ 2) +
      18256100544 * (p ^ 2 * p' ^ 3 * r ^ 2 * r') +
      3478734304 * (p ^ 2 * p' ^ 3 * r ^ 3) +
      16532482048 * (p ^ 3 * p' ^ 2 * r' ^ 3) +
      29112046080 * (p ^ 3 * p' ^ 2 * r * r' ^ 2) +
      15089784192 * (p ^ 3 * p' ^ 2 * r ^ 2 * r') +
      2753253472 * (p ^ 3 * p' ^ 2 * r ^ 3) +
      8103403520 * (p ^ 4 * p' * r' ^ 3) +
      13969754112 * (p ^ 4 * p' * r * r' ^ 2) +
      7143684096 * (p ^ 4 * p' * r ^ 2 * r') +
      1418537216 * (p ^ 4 * p' * r ^ 3) +
      1666318336 * (p ^ 5 * r' ^ 3) +
      2913484800 * (p ^ 5 * r * r' ^ 2) +
      1587680256 * (p ^ 5 * r ^ 2 * r') +
      373099264 * (p ^ 5 * r ^ 3) := by
    subst hp hp' hr hr'
    unfold certPoly
    ring
  have : 0 ≤ certPoly u y * 2500 := by rw [key]; positivity
  linarith

private theorem box4 {u y : ℝ} (h1 : 3 / 8 ≤ u) (h2 : u ≤ 1 / 2) (h3 : 5 / 8 ≤ y)
    (h4 : y ≤ 3 / 4) : 0 ≤ certPoly u y := by
  obtain ⟨p, hp⟩ : ∃ p, p = u - 3 / 8 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = 1 / 2 - u := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = y - 5 / 8 := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = 3 / 4 - y := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by linarith
  have hp0' : 0 ≤ p' := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr0' : 0 ≤ r' := by linarith
  have key : certPoly u y * 2500 =
      731496055 * (p' ^ 5 * r' ^ 3) +
      1245520470 * (p' ^ 5 * r * r' ^ 2) +
      824008548 * (p' ^ 5 * r ^ 2 * r') +
      324876712 * (p' ^ 5 * r ^ 3) +
      2502414839 * (p * p' ^ 4 * r' ^ 3) +
      3148712982 * (p * p' ^ 4 * r * r' ^ 2) +
      1733559780 * (p * p' ^ 4 * r ^ 2 * r') +
      1175471528 * (p * p' ^ 4 * r ^ 3) +
      3478734304 * (p ^ 2 * p' ^ 3 * r' ^ 3) +
      2616305280 * (p ^ 2 * p' ^ 3 * r * r' ^ 2) +
      1323992832 * (p ^ 2 * p' ^ 3 * r ^ 2 * r') +
      2394154240 * (p ^ 2 * p' ^ 3 * r ^ 3) +
      2753253472 * (p ^ 3 * p' ^ 2 * r' ^ 3) +
      1429736640 * (p ^ 3 * p' ^ 2 * r * r' ^ 2) +
      1791950976 * (p ^ 3 * p' ^ 2 * r ^ 2 * r') +
      3358501120 * (p ^ 3 * p' ^ 2 * r ^ 3) +
      1418537216 * (p ^ 4 * p' * r' ^ 3) +
      1367539200 * (p ^ 4 * p' * r * r' ^ 2) +
      2417464320 * (p ^ 4 * p' * r ^ 2 * r') +
      2609666048 * (p ^ 4 * p' * r ^ 3) +
      373099264 * (p ^ 5 * r' ^ 3) +
      650915328 * (p ^ 5 * r * r' ^ 2) +
      1039954944 * (p ^ 5 * r ^ 2 * r') +
      794724352 * (p ^ 5 * r ^ 3) := by
    subst hp hp' hr hr'
    unfold certPoly
    ring
  have : 0 ≤ certPoly u y * 2500 := by rw [key]; positivity
  linarith

private theorem box5 {u y : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 1 / 2) (h3 : 3 / 4 ≤ y)
    (h4 : y ≤ 1) : 0 ≤ certPoly u y := by
  obtain ⟨p, hp⟩ : ∃ p, p = u - 1 / 4 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = 1 / 2 - u := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = y - 3 / 4 := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = 1 - y := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by linarith
  have hp0' : 0 ≤ p' := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr0' : 0 ≤ r' := by linarith
  have key : certPoly u y * 5000 =
      13533965 * (p' ^ 5 * r' ^ 3) +
      30392724 * (p' ^ 5 * r * r' ^ 2) +
      28592604 * (p' ^ 5 * r ^ 2 * r') +
      12030848 * (p' ^ 5 * r ^ 3) +
      30463933 * (p * p' ^ 4 * r' ^ 3) +
      56729412 * (p * p' ^ 4 * r * r' ^ 2) +
      80026092 * (p * p' ^ 4 * r ^ 2 * r') +
      56094208 * (p * p' ^ 4 * r ^ 3) +
      17343512 * (p ^ 2 * p' ^ 3 * r' ^ 3) +
      35801712 * (p ^ 2 * p' ^ 3 * r * r' ^ 2) +
      173876688 * (p ^ 2 * p' ^ 3 * r ^ 2 * r') +
      162546560 * (p ^ 2 * p' ^ 3 * r ^ 3) +
      3936872 * (p ^ 3 * p' ^ 2 * r' ^ 3) +
      63124992 * (p ^ 3 * p' ^ 2 * r * r' ^ 2) +
      312697728 * (p ^ 3 * p' ^ 2 * r ^ 2 * r') +
      264032000 * (p ^ 3 * p' ^ 2 * r ^ 3) +
      9732112 * (p ^ 4 * p' * r' ^ 3) +
      93289728 * (p ^ 4 * p' * r * r' ^ 2) +
      280737024 * (p ^ 4 * p' * r ^ 2 * r') +
      204646912 * (p ^ 4 * p' * r ^ 3) +
      6208784 * (p ^ 5 * r' ^ 3) +
      39629760 * (p ^ 5 * r * r' ^ 2) +
      90482496 * (p ^ 5 * r ^ 2 * r') +
      59098112 * (p ^ 5 * r ^ 3) := by
    subst hp hp' hr hr'
    unfold certPoly
    ring
  have : 0 ≤ certPoly u y * 5000 := by rw [key]; positivity
  linarith

/-- The polynomial of the row cells is nonnegative. -/
theorem certPoly_nonneg {u y : ℝ} (h1 : 0 ≤ u) (h2 : u ≤ 1 / 2) (h3 : 0 ≤ y) (h4 : y ≤ 1) :
    0 ≤ certPoly u y := by
  rcases le_total u (1 / 4) with hu | hu
  · exact box0 h1 hu h3 h4
  rcases le_total y (1 / 2) with hy | hy
  · exact box1 hu h2 h3 hy
  rcases le_total y (3 / 4) with hy' | hy'
  · rcases le_total u (3 / 8) with hu' | hu'
    · exact box2 hu hu' hy hy'
    rcases le_total y (5 / 8) with hy'' | hy''
    · exact box3 hu' h2 hy hy''
    · exact box4 hu' h2 hy'' hy'
  · exact box5 hu h2 hy' h4

/-- The bound of the cells in the row of the large overlap. -/
theorem cell_bound {u r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hu : r₁ + r₂ = u)
    (h2 : u ≤ 1 / 2) :
    3 / 8 * (2 - u) * ((1 - u) * (1 + √2 * u) +
      (1 + √2 * ((1 - u) + r₁)) * (u - u ^ 2 + 4 * r₁ * r₂) - 2 * √2 * (1 - u) ^ 2 * r₂) ≤ 1 := by
  obtain ⟨y, hy0, hy1, rfl⟩ : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ r₁ = u * y := by
    rcases eq_or_lt_of_le (show 0 ≤ u by linarith) with h | h
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · refine ⟨r₁ / u, by positivity, (div_le_one h).2 (by linarith), ?_⟩
      field_simp
  obtain rfl : r₂ = u * (1 - y) := by linarith
  have h0 : 0 ≤ u := by linarith
  have hs : √2 ≤ 14143 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h := certPoly_nonneg h0 h2 hy0 hy1
  have hF : 0 ≤ 3 / 8 * (2 - u) * (u * ((1 - u) + ((1 - u) + u * y) *
      ((1 - u) + u * (4 * y * (1 - y))) - 2 * (1 - u) ^ 2 * (1 - y))) := by
    have e1 : 0 ≤ 1 - u := by linarith
    have e2 : 0 ≤ 1 - y := by linarith
    have e3 : 0 ≤ 2 - u := by linarith
    have e4 : (1 - u) + ((1 - u) + u * y) * ((1 - u) + u * (4 * y * (1 - y))) -
        2 * (1 - u) ^ 2 * (1 - y) = (1 - u) * u + 2 * (1 - u) ^ 2 * y +
        u * y * (1 - u) + (1 - u + u * y) * (u * (4 * y * (1 - y))) := by ring
    rw [e4]
    positivity
  have := mul_nonneg (sub_nonneg.2 hs) hF
  unfold certPoly at h
  linarith

/-- The inequality for the cell of the large overlap. -/
theorem sqrt_bound {v : ℝ} (hv : 1 ≤ v) :
    4096 * (v - 1) ≤ 9 * (2 + v ^ 2) ^ 2 * v ^ 8 * (v + 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, v = 1 + x := ⟨v - 1, by ring⟩
  have hx : 0 ≤ x := by linarith
  have h1 : 0 ≤ 162 - 2503 * x + 7200 * x ^ 2 + 19854 * x ^ 3 + 37386 * x ^ 4 + 50967 * x ^ 5 := by
    nlinarith [sq_nonneg (x - 117 / 1000), sq_nonneg (x ^ 2 - 137 / 10000),
      mul_nonneg hx (sq_nonneg (x - 117 / 1000)), mul_nonneg hx (sq_nonneg (x ^ 2 - 137 / 10000)),
      sq_nonneg (x * (x - 117 / 1000)), mul_nonneg hx (sq_nonneg (x * (x - 117 / 1000)))]
  have h2 : 0 ≤ 51984 * x ^ 6 + 40356 * x ^ 7 + 23958 * x ^ 8 + 10791 * x ^ 9 + 3600 * x ^ 10 +
      846 * x ^ 11 + 126 * x ^ 12 + 9 * x ^ 13 := by positivity
  linarith [show 9 * (2 + (1 + x) ^ 2) ^ 2 * (1 + x) ^ 8 * (1 + x + 1) - 4096 * (1 + x - 1) =
    (162 - 2503 * x + 7200 * x ^ 2 + 19854 * x ^ 3 + 37386 * x ^ 4 + 50967 * x ^ 5) +
    (51984 * x ^ 6 + 40356 * x ^ 7 + 23958 * x ^ 8 + 10791 * x ^ 9 + 3600 * x ^ 10 +
      846 * x ^ 11 + 126 * x ^ 12 + 9 * x ^ 13) by ring]

end QubitMub
