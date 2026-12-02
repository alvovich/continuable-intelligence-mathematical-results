import DominatedMatrixGames.LimitNeighborhood

namespace DominatedMatrixGames

open Set ContinuousLinearMap NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

private abbrev E (d : Type*) [Fintype d] := EuclideanSpace ℝ d

private abbrev op (A : RealMatrix d) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := d) (𝕜 := ℝ) A

private def wordProducts (K : Set (RealMatrix d)) (n : ℕ) : Set (RealMatrix d) :=
  {A | ∃ w : List (RealMatrix d), w.length = n ∧ (∀ M ∈ w, M ∈ K) ∧ w.prod = A}

omit [Nonempty d] in
private theorem wordProducts_zero (K : Set (RealMatrix d)) :
    wordProducts K 0 = {1} := by
  ext M
  constructor
  · rintro ⟨w, hlen, _, rfl⟩
    have hw : w = [] := List.length_eq_zero_iff.mp hlen
    simp [hw]
  · intro h
    have hm : M = 1 := h
    subst M
    exact ⟨[], rfl, by simp, rfl⟩

omit [Nonempty d] in
private theorem wordProducts_succ (K : Set (RealMatrix d)) (n : ℕ) :
    wordProducts K (n + 1) = (fun p : RealMatrix d × RealMatrix d ↦ p.1 * p.2) ''
      (K ×ˢ wordProducts K n) := by
  ext M
  constructor
  · rintro ⟨w, hlen, hw, rfl⟩
    cases w with
    | nil => simp at hlen
    | cons A w =>
      refine ⟨(A, w.prod), ⟨hw A (by simp), ?_⟩, rfl⟩
      exact ⟨w, Nat.succ_inj.mp hlen, fun B hB ↦ hw B (List.mem_cons_of_mem _ hB), rfl⟩
  · rintro ⟨⟨A, P⟩, ⟨hA, w, hn, hw, rfl⟩, rfl⟩
    refine ⟨A :: w, by simp [hn], fun B hB ↦ ?_, rfl⟩
    rcases List.mem_cons.mp hB with rfl | hb
    · exact hA
    · exact hw B hb

omit [Nonempty d] in
private theorem wordProducts_compact {K : Set (RealMatrix d)} (hK : IsCompact K) (n : ℕ) :
    IsCompact (wordProducts K n) := by
  induction n with
  | zero => rw [wordProducts_zero]; exact isCompact_singleton
  | succ n ih =>
    rw [wordProducts_succ]
    exact (hK.prod ih).image (continuous_fst.mul continuous_snd)

omit [Nonempty d] in
private theorem wordProducts_isUnit {K : Set (RealMatrix d)}
    (hunit : ∀ M ∈ K, IsUnit M) {n : ℕ} {P : RealMatrix d} (hp : P ∈ wordProducts K n) :
    IsUnit P := by
  obtain ⟨w, _, hw, rfl⟩ := hp
  exact List.prod_isUnit fun A hA ↦ hunit A (hw A hA)

omit [Nonempty d] in
private theorem wordProducts_mul_left {K : Set (RealMatrix d)} {A P : RealMatrix d}
    (hA : A ∈ K) {n : ℕ} (hP : P ∈ wordProducts K n) : A * P ∈ wordProducts K (n + 1) := by
  rw [wordProducts_succ]
  exact ⟨(A, P), ⟨hA, hP⟩, rfl⟩

omit [Nonempty d] in
private theorem act_isOpenMap {P : RealMatrix d} (hP : IsUnit P) : IsOpenMap (act P) := by
  obtain ⟨U, rfl⟩ := hP
  let f : E d ≃ₜ E d := {
    toFun := act (U : RealMatrix d)
    invFun := act (↑U⁻¹ : RealMatrix d)
    left_inv := fun x ↦ by rw [← act_mul, Units.inv_mul]; simp [act]
    right_inv := fun x ↦ by rw [← act_mul, Units.mul_inv]; simp [act]
    continuous_toFun := (op (U : RealMatrix d)).continuous
    continuous_invFun := (op (↑U⁻¹ : RealMatrix d)).continuous }
  exact f.isOpenMap

omit [DecidableEq d] [Nonempty d] in
private theorem continuousOn_normalize :
    ContinuousOn (normalize : E d → E d) {x | x ≠ 0} :=
  (continuous_norm.continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.mpr hx).smul
    continuous_id.continuousOn

private def openCone (U : Set (E d)) (r : ℝ) : Set (E d) :=
  {x | x ≠ 0} ∩ normalize ⁻¹' Metric.thickening r U

private def closedCone (U : Set (E d)) (r : ℝ) : Set (E d) :=
  {x | x ≠ 0} ∩ normalize ⁻¹' Metric.cthickening r U

omit [DecidableEq d] [Nonempty d] in
private theorem openCone_open (U : Set (E d)) (r : ℝ) : IsOpen (openCone U r) :=
  continuousOn_normalize.isOpen_inter_preimage isClosed_singleton.isOpen_compl
    Metric.isOpen_thickening

omit [DecidableEq d] [Nonempty d] in
private theorem closedCone_to_openCone {U : Set (E d)} {r s : ℝ}
    (hs : 0 < s) (hrs : r < s) : closedCone U r ⊆ openCone U s :=
  fun _ hx ↦ ⟨hx.1, Metric.cthickening_subset_thickening' hs hrs U hx.2⟩

omit [DecidableEq d] [Nonempty d] in
private theorem openCone_to_closedCone {U : Set (E d)} {r s : ℝ}
    (hrs : r ≤ s) : openCone U r ⊆ closedCone U s :=
  fun _ hx ↦ ⟨hx.1, Metric.thickening_subset_cthickening_of_le hrs U hx.2⟩

omit [DecidableEq d] [Nonempty d] in
private theorem closedCone_smul {U : Set (E d)} {r a : ℝ} (ha : 0 < a)
    {x : E d} (hx : x ∈ closedCone U r) : a • x ∈ closedCone U r := by
  refine ⟨smul_ne_zero ha.ne' hx.1, ?_⟩
  simpa only [Set.mem_preimage, normalize_smul_of_pos ha] using hx.2

omit [Nonempty d] in
private theorem normalize_act_ne_zero {P : RealMatrix d} (hP : IsUnit P)
    {x : E d} (hx : x ≠ 0) : act P x ≠ 0 :=
  fun h ↦ hx (act_injective_of_isUnit hP (h.trans (map_zero (op P)).symm))

omit [Nonempty d] in
private theorem cone_image_unit_cut {U : Set (E d)} {r : ℝ} {W : Set (RealMatrix d)}
    (hunit : ∀ P ∈ W, IsUnit P) :
    {v | (∃ P ∈ W, v ∈ act P '' closedCone U r) ∧ ‖v‖ = 1} =
      (fun p : RealMatrix d × E d ↦ normalize (act p.1 p.2)) ''
        (W ×ˢ (Metric.sphere (0 : E d) 1 ∩ Metric.cthickening r U)) := by
  ext v
  constructor
  · rintro ⟨⟨P, hp, x, hx, rfl⟩, hnorm⟩
    have hxnorm : ‖normalize x‖ = 1 := norm_normalize hx.1
    refine ⟨(P, normalize x), ⟨hp, ?_, hx.2⟩, ?_⟩
    · simpa [Metric.mem_sphere, dist_zero_right] using hxnorm
    · have hpos := norm_pos_iff.mpr hx.1
      change normalize (act P (normalize x)) = act P x
      rw [show normalize x = ‖x‖⁻¹ • x by rfl, act_smul,
        normalize_smul_of_pos (inv_pos.mpr hpos), normalize_eq_self_of_norm_eq_one hnorm]
  · rintro ⟨⟨P, x⟩, ⟨hp, hx, hxU⟩, rfl⟩
    have hnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx₀ : x ≠ 0 := by intro hz; simp [hz] at hnorm
    have hPx := normalize_act_ne_zero (hunit P hp) hx₀
    have hpos := norm_pos_iff.mpr hPx
    have hx' : x ∈ closedCone U r := by
      refine ⟨hx₀, ?_⟩
      simpa only [Set.mem_preimage, normalize_eq_self_of_norm_eq_one hnorm] using hxU
    refine ⟨⟨P, hp, ‖act P x‖⁻¹ • x, closedCone_smul (inv_pos.mpr hpos) hx', ?_⟩,
      norm_normalize hPx⟩
    rw [act_smul]
    rfl

omit [Nonempty d] in
private theorem compact_cone_image_unit_cut {U : Set (E d)}
    {r : ℝ} {W : Set (RealMatrix d)} (hW : IsCompact W) (hunit : ∀ P ∈ W, IsUnit P) :
    IsCompact {v | (∃ P ∈ W, v ∈ act P '' closedCone U r) ∧ ‖v‖ = 1} := by
  rw [cone_image_unit_cut hunit]
  have hS := (isCompact_sphere (0 : E d) 1).inter_right
    (Metric.isClosed_cthickening (δ := r) (E := U))
  apply (hW.prod hS).image_of_continuousOn
  apply continuousOn_normalize.comp continuous_act.continuousOn
  intro p hp
  have hn : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.2.1
  have hx : p.2 ≠ 0 := by intro hz; simp [hz] at hn
  exact normalize_act_ne_zero (hunit p.1 hp.1) hx

set_option maxHeartbeats 1500000 in
-- The finite union keeps the exact matrix-product and Euclidean normalization types.
/-- The uniformly attracting output directions produce two strictly nested cone domains.
Finite interlaced radii turn trapping by long words into strict trapping by each generator. -/
theorem exists_strict_cone_of_attraction {K : Set (RealMatrix d)} (hK : IsCompact K)
    (hunit : ∀ M ∈ K, IsUnit M)
    {U : Set (E d)} (hU : IsCompact U) (hUne : U.Nonempty)
    (hunorm : ∀ x ∈ U, ‖x‖ = 1) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (l : E d →L[ℝ] ℝ) (hl : ‖l‖ = 1) (hsep : ∀ x ∈ U, α / 2 ≤ |l x|)
    (hg : ∀ w : List (RealMatrix d), (∀ M ∈ w, M ∈ K) →
      ∀ x ∈ U, α * ‖w.prod‖ ≤ ‖act w.prod x‖)
    (hgen : ∀ M ∈ K, MapsTo (fun x ↦ normalize (act M x)) U U)
    (hLong : ∀ r : ℝ, 0 ≤ r → r < α → ∀ τ : ℝ, 0 < τ →
      ∃ N > 0, ∀ w : List (RealMatrix d), N ≤ w.length → (∀ M ∈ w, M ∈ K) →
      ∀ x : E d, ‖x‖ = 1 → x ∈ Metric.cthickening r U →
        normalize (act w.prod x) ∈ Metric.thickening τ U) :
    ∃ C C₀ : Set (E d), IsOpen C ∧ C₀ ⊆ C ∧ C₀.Nonempty ∧
      (∀ x ∈ C₀, x ≠ 0) ∧ (∀ a : ℝ, 0 < a → ∀ x ∈ C₀, a • x ∈ C₀) ∧
      IsCompact {x ∈ C₀ | ‖x‖ = 1} ∧
      (∀ M ∈ K, ∀ x ∈ C, act M x ∈ interior C₀) ∧ (∀ x ∈ C₀, l x ≠ 0) := by
  let r := α ^ 2 / 16
  have hr : 0 < r := by dsimp [r]; positivity
  have hrhalf : r ≤ α / 2 := by
    dsimp [r]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ hα.le]
  have hrα : r < α := hrhalf.trans_lt (half_lt_self hα)
  have hrad : 2 * r / (α - r) ≤ α / 4 := by
    apply (div_le_iff₀ (sub_pos.mpr hrα)).mpr
    have hmul := mul_le_mul_of_nonneg_left hrhalf hα.le
    dsimp [r] at *
    nlinarith only [hmul]
  obtain ⟨N, hN, hCapture⟩ := hLong r hr.le hrα (r / 4) (by positivity)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let step := r / (8 * (N : ℝ))
  have hstep : 0 < step := by dsimp [step]; positivity
  have hstepN : (N : ℝ) * step = r / 8 := by dsimp [step]; field_simp
  let cRadius (i : ℕ) : ℝ := r / 4 + 2 * (i : ℝ) * step
  let oRadius (i : ℕ) : ℝ := cRadius i + step
  have hcpos (i : ℕ) : 0 < cRadius i := by dsimp [cRadius]; positivity
  have hco (i : ℕ) : cRadius i < oRadius i := by dsimp [oRadius]; linarith
  have hoc (i : ℕ) : oRadius i < cRadius (i + 1) := by
    dsimp [oRadius, cRadius]
    push_cast
    linarith
  have hor (i : Fin N) : oRadius i ≤ r := by
    have hi : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
    have h := mul_le_mul_of_nonneg_right hi hstep.le
    dsimp [oRadius, cRadius]
    linarith only [h, hstepN, hstep.le, hr.le]
  have hcr (i : Fin N) : cRadius i ≤ r := (hco i).le.trans (hor i)
  let C := ⋃ i : Fin N, ⋃ P ∈ wordProducts K i, act P '' openCone U (oRadius i)
  let C₀ := ⋃ i : Fin N, ⋃ P ∈ wordProducts K i, act P '' closedCone U (cRadius i)
  have hC : IsOpen C := by
    apply isOpen_iUnion
    intro i
    apply isOpen_iUnion
    intro P
    apply isOpen_iUnion
    intro hP
    exact act_isOpenMap (wordProducts_isUnit hunit hP) _ (openCone_open _ _)
  have hsub : C₀ ⊆ C := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨P, hP, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hi
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨P, hP, y,
      closedCone_to_openCone ((hcpos i).trans (hco i)) (hco i) hy, rfl⟩⟩
  let zeroIndex : Fin N := ⟨0, hN⟩
  have hOne : (1 : RealMatrix d) ∈ wordProducts K (zeroIndex : ℕ) := by
    change (1 : RealMatrix d) ∈ wordProducts K 0
    rw [wordProducts_zero]
    exact rfl
  have hC₀ne : C₀.Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    have hun := hunorm u hu
    have hu₀ : u ≠ 0 := by intro hz; simp [hz] at hun
    have huc : u ∈ closedCone U (cRadius zeroIndex) := by
      refine ⟨hu₀, ?_⟩
      rw [mem_preimage, normalize_eq_self_of_norm_eq_one hun]
      exact Metric.self_subset_cthickening U hu
    exact ⟨act 1 u, Set.mem_iUnion.mpr ⟨zeroIndex,
      Set.mem_iUnion₂.mpr ⟨1, hOne, u, huc, rfl⟩⟩⟩
  have hnonzero (x : E d) (hx : x ∈ C₀) : x ≠ 0 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨P, hP, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hi
    exact normalize_act_ne_zero (wordProducts_isUnit hunit hP) hy.1
  have hhom (a : ℝ) (ha : 0 < a) (x : E d) (hx : x ∈ C₀) : a • x ∈ C₀ := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨P, hP, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hi
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨P, hP, a • y, closedCone_smul ha hy,
      act_smul P a y⟩⟩
  have hcompact : IsCompact {x ∈ C₀ | ‖x‖ = 1} := by
    let V (i : Fin N) := {x | (∃ P ∈ wordProducts K i, x ∈ act P '' closedCone U (cRadius i)) ∧
      ‖x‖ = 1}
    have heq : {x ∈ C₀ | ‖x‖ = 1} = ⋃ i : Fin N, V i := by
      ext x
      constructor
      · rintro ⟨hx, hnorm⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨P, hP, hPx⟩ := Set.mem_iUnion₂.mp hi
        exact Set.mem_iUnion.mpr ⟨i, ⟨P, hP, hPx⟩, hnorm⟩
      · intro hx
        obtain ⟨i, ⟨P, hP, hPx⟩, hnorm⟩ := Set.mem_iUnion.mp hx
        exact ⟨Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨P, hP, hPx⟩⟩, hnorm⟩
    rw [heq]
    exact isCompact_iUnion fun i ↦ compact_cone_image_unit_cut (wordProducts_compact hK i)
      (fun P hP ↦ wordProducts_isUnit hunit hP)
  have hin (i : Fin N) (P : RealMatrix d) (hP : P ∈ wordProducts K i) :
      act P '' openCone U (cRadius i) ⊆ interior C₀ := by
    apply interior_maximal _
      (act_isOpenMap (wordProducts_isUnit hunit hP) _ (openCone_open _ _))
    rintro x ⟨y, hy, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨P, hP, y,
      openCone_to_closedCone le_rfl hy, rfl⟩⟩
  have htrap (A : RealMatrix d) (hA : A ∈ K) (x : E d) (hx : x ∈ C) :
      act A x ∈ interior C₀ := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨P, hP, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hi
    have hAP := wordProducts_mul_left hA hP
    rw [← act_mul]
    by_cases h : (i : ℕ) + 1 < N
    · let j : Fin N := ⟨(i : ℕ) + 1, h⟩
      have hy' : y ∈ openCone U (cRadius j) := by
        refine ⟨hy.1, ?_⟩
        exact Metric.thickening_mono (hoc i).le U hy.2
      exact hin j (A * P) hAP ⟨y, hy', rfl⟩
    · have hj : (i : ℕ) + 1 = N := by omega
      obtain ⟨w, hwlen, hw, he⟩ := hAP
      have hyo : normalize y ∈ Metric.cthickening r U :=
        Metric.thickening_subset_cthickening_of_le (hor i) U hy.2
      have hcap := hCapture w (hwlen.trans hj).ge hw (normalize y) (norm_normalize hy.1) hyo
      have hcap' : normalize (act (A * P) y) ∈ Metric.thickening (cRadius zeroIndex) U := by
        rw [he] at hcap
        rw [show normalize y = ‖y‖⁻¹ • y by rfl, act_smul,
          normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy.1))] at hcap
        simpa [cRadius, zeroIndex] using hcap
      have hy₀ : act (A * P) y ≠ 0 := normalize_act_ne_zero
        ((hunit A hA).mul (wordProducts_isUnit hunit hP)) hy.1
      exact hin zeroIndex 1 hOne ⟨act (A * P) y, ⟨hy₀, hcap'⟩, by simp [act]⟩
  have hseparates (x : E d) (hx : x ∈ C₀) : l x ≠ 0 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨P, hP, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hi
    have hPunit := wordProducts_isUnit hunit hP
    have hy' : normalize y ∈ Metric.cthickening r U :=
      Metric.cthickening_mono (hcr i) U hy.2
    obtain ⟨w, _, hw, rfl⟩ := hP
    have hClose := normalized_image_near_compact_set hU hPunit.ne_zero hr.le hrα
      (hg w hw) (normalize_prod_mapsTo hunit hunorm hgen w hw) hy'
    rw [show normalize y = ‖y‖⁻¹ • y by rfl, act_smul,
      normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy.1))] at hClose
    rw [hU.cthickening_eq_biUnion_closedBall (by positivity)] at hClose
    obtain ⟨u, hu, hdist⟩ := Set.mem_iUnion₂.mp hClose
    have hdiff := l.le_opNorm (normalize (act w.prod y) - u)
    rw [hl, one_mul, map_sub, Real.norm_eq_abs] at hdiff
    have hdist' : ‖normalize (act w.prod y) - u‖ ≤ 2 * r / (α - r) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hdist
    intro hzero
    have hzero' : l (normalize (act w.prod y)) = 0 := by simp [NormedSpace.normalize, hzero]
    rw [hzero', zero_sub, abs_neg] at hdiff
    linarith [hsep u hu]
  exact ⟨C, C₀, hC, hsub, hC₀ne, hnonzero, hhom, hcompact, htrap, hseparates⟩


end

end DominatedMatrixGames
