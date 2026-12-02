import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Sharp incidence bound for consecutive residue blocks -/

namespace FranklCoatom

open Finset
open scoped BigOperators

/-- Number of chosen blocks which contain a core point. -/
def degree {n m : ℕ} (blocks : Fin m → Finset (Fin n)) (point : Fin n) : ℕ :=
  (univ.filter fun j ↦ point ∈ blocks j).card

/-- Count the same incidences by blocks and by core points. -/
theorem sum_degree_eq_sum_card {n m : ℕ} (blocks : Fin m → Finset (Fin n)) :
    ∑ point, degree blocks point = ∑ j, (blocks j).card := by
  calc
    ∑ x, degree blocks x = ∑ x : Fin n, ∑ j : Fin m, if x ∈ blocks j then 1 else 0 := by
      simp only [degree, card_filter]
    _ = ∑ j : Fin m, ∑ x : Fin n, if x ∈ blocks j then 1 else 0 := sum_comm
    _ = ∑ j, (blocks j).card := by
      simp only [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]

/-- A family of blocks of size at least `d` with a cap `q` on each degree needs
at least `m * d` incidence slots. -/
theorem incidence_necessary {n m d q : ℕ} (blocks : Fin m → Finset (Fin n))
    (size_bound : ∀ j, d ≤ (blocks j).card) (degree_bound : ∀ x, degree blocks x ≤ q) :
    m * d ≤ n * q := by
  calc
    m * d = ∑ _j : Fin m, d := by simp
    _ ≤ ∑ j, (blocks j).card := sum_le_sum fun j _ ↦ size_bound j
    _ = ∑ x, degree blocks x := (sum_degree_eq_sum_card blocks).symm
    _ ≤ ∑ _x : Fin n, q := sum_le_sum fun x _ ↦ degree_bound x
    _ = n * q := by simp

/-- Adding a fixed offset is injective on one period of residues. -/
theorem residue_injective {n offset a b : ℕ} (positive : 0 < n) (alt : a < n) (blt : b < n)
    (equal_mod : (offset + a) % n = (offset + b) % n) : a = b := by
  let r := offset % n
  have rlt : r < n := Nat.mod_lt _ positive
  have shift (k : ℕ) (klt : k < n) : (offset + k) % n = (r + k) % n := by
    nth_rw 1 [Nat.add_mod]
    rw [Nat.mod_eq_of_lt klt]
  have eq := equal_mod
  rw [shift a alt, shift b blt] at eq
  have normalize (k : ℕ) (klt : k < n) :
      (r + k) % n = if r + k < n then r + k else r + k - n := by
    split_ifs with lt
    · exact Nat.mod_eq_of_lt lt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [normalize a alt, normalize b blt] at eq
  split_ifs at eq <;> omega

/-- Start of the block indexed by `j` in the concatenated list of positions. -/
def blockStart {m : ℕ} (size : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ i ∈ univ.filter (· < j), size i

/-- The interval of one block ends no later than a later block starts. -/
theorem block_end_le_start {m : ℕ} (size : Fin m → ℕ) {j k : Fin m} (order : j < k) :
    blockStart size j + size j ≤ blockStart size k := by
  have not_mem : j ∉ (univ : Finset (Fin m)).filter (· < j) := by simp
  unfold blockStart
  rw [add_comm, ← sum_insert not_mem]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp [order]
    · exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hi).2.trans order)⟩
  · exact fun _ _ _ ↦ Nat.zero_le _

/-- A block of the given size fits in the concatenation. -/
theorem block_end_le_total {m : ℕ} (size : Fin m → ℕ) (j : Fin m) :
    blockStart size j + size j ≤ ∑ i, size i := by
  have not_mem : j ∉ (univ : Finset (Fin m)).filter (· < j) := by simp
  unfold blockStart
  rw [add_comm, ← sum_insert not_mem]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

/-- Residues of a block of prescribed length at its cumulative starting position. -/
def variableBlock {n m : ℕ} (positive : 0 < n) (size : Fin m → ℕ) (j : Fin m) : Finset (Fin n) :=
  univ.image fun k : Fin (size j) ↦ ⟨(blockStart size j + k.val) % n, Nat.mod_lt _ positive⟩

/-- Each prescribed block retains its entire size after reduction modulo `n`. -/
theorem variableBlock_card {n m : ℕ} (positive : 0 < n) (size : Fin m → ℕ)
    (bound : ∀ j, size j ≤ n) (j : Fin m) : (variableBlock positive size j).card = size j := by
  unfold variableBlock
  rw [card_image_of_injective]
  · simp
  · intro a b equal
    have hmod := congrArg Fin.val equal
    change (blockStart size j + a.val) % n = (blockStart size j + b.val) % n at hmod
    exact Fin.ext (residue_injective positive (a.isLt.trans_le (bound j))
      (b.isLt.trans_le (bound j)) hmod)

/-- The quotient by `n` injects the blocks containing a fixed residue into the available periods. -/
theorem variableBlock_degree_le {n m q : ℕ} (positive : 0 < n) (size : Fin m → ℕ)
    (capacity : (∑ i, size i) ≤ n * q) (x : Fin n) :
    degree (variableBlock positive size) x ≤ q := by
  classical
  let source := univ.filter (fun j : Fin m ↦ x ∈ variableBlock positive size j)
  have exists_position (j : source) :
      ∃ k : Fin (size j.val), (blockStart size j.val + k.val) % n = x.val := by
    rcases mem_image.mp ((mem_filter.mp j.property).2) with ⟨k, _, hk⟩
    exact ⟨k, congrArg Fin.val hk⟩
  choose position hposition using exists_position
  let number (j : source) := blockStart size j.val + (position j).val
  have in_range (j : source) : number j < n * q :=
    ((Nat.add_lt_add_left (position j).isLt _).trans_le (block_end_le_total size j.val)).trans_le
      capacity
  let toQuotient (j : source) : Fin q :=
    ⟨number j / n, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using in_range j)⟩
  have injective : Function.Injective toQuotient := by
    intro j k equal_quotient
    have hq : number j / n = number k / n := congrArg Fin.val equal_quotient
    have hr : number j % n = number k % n := (hposition j).trans (hposition k).symm
    have eq : number j = number k := calc
      number j = number j % n + n * (number j / n) := (Nat.mod_add_div _ _).symm
      _ = number k % n + n * (number k / n) := by rw [hq, hr]
      _ = number k := Nat.mod_add_div _ _
    have separation (a b : source) (lt : a.val < b.val) : number a < number b :=
      ((Nat.add_lt_add_left (position a).isLt _).trans_le (block_end_le_start size lt)).trans_le
        (Nat.le_add_right _ _)
    apply Subtype.ext
    rcases lt_trichotomy j.val k.val with h | h | h
    · exact ((separation j k h).ne eq).elim
    · exact h
    · exact ((separation k j h).ne eq.symm).elim
  simpa only [degree, source, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective toQuotient injective


/-- For uniform block lengths the cumulative start is the block index times its length. -/
theorem blockStart_const {m : ℕ} (d : ℕ) (j : Fin m) :
    blockStart (fun _ : Fin m ↦ d) j = j.val * d := by
  rw [blockStart, sum_const, smul_eq_mul]
  change ((univ : Finset (Fin m)).filter (fun i ↦ i.val < j.val)).card * d = j.val * d
  rw [Fin.card_filter_val_lt, min_eq_right j.isLt.le]

/-- The `j`-th block consists of the residues of its `d` consecutive positions. -/
def residueBlock {n m d : ℕ} (positive : 0 < n) (j : Fin m) : Finset (Fin n) :=
  variableBlock positive (fun _ : Fin m ↦ d) j

/-- The positions of a uniform block have the explicit index `j*d+k`. -/
theorem mem_residueBlock_iff {n m d : ℕ} (positive : 0 < n) (j : Fin m) (x : Fin n) :
    x ∈ residueBlock (d := d) positive j ↔
      ∃ k : Fin d, (j.val * d + k.val) % n = x.val := by
  simp only [residueBlock, variableBlock, blockStart_const, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, eq⟩
    exact ⟨k, congrArg Fin.val eq⟩
  · rintro ⟨k, eq⟩
    exact ⟨k, Fin.ext eq⟩

/-- A block of length at most the modulus has no repeated residue. -/
theorem residueBlock_card {n m d : ℕ} (positive : 0 < n) (size_bound : d ≤ n)
    (j : Fin m) : (residueBlock (d := d) positive j).card = d :=
  variableBlock_card positive (fun _ : Fin m ↦ d) (fun _ ↦ size_bound) j

/-- If the `m*d` positions fit in `q` full periods, each residue occurs in at most `q` blocks. -/
theorem residueBlock_degree_le {n m d q : ℕ} (positive : 0 < n)
    (capacity : m * d ≤ n * q) (x : Fin n) :
    degree (residueBlock (m := m) (d := d) positive) x ≤ q :=
  variableBlock_degree_le positive (fun _ : Fin m ↦ d) (by simpa using capacity) x

/-- Smallest possible number of blocks with strict minority at every point. -/
def minimumTags (n d : ℕ) : ℕ := 2 * ((d - 1) / (n - 2 * d) + 1) + 1

/-- The closed form reaches the strict-minority incidence bound. -/
theorem minimumTags_capacity {n d : ℕ} (positive : 0 < d) (subhalf : 2 * d < n) :
    minimumTags n d * d ≤ n * ((minimumTags n d - 1) / 2) := by
  let g := n - 2 * d
  let q := (d - 1) / g + 1
  have gpos : 0 < g := by dsimp [g]; omega
  have hn : n = 2 * d + g := by dsimp [g]; omega
  have hq : d ≤ g * q := by
    have h : d - 1 < q * g := (Nat.div_lt_iff_lt_mul gpos).mp (Nat.lt_succ_self _)
    rw [Nat.mul_comm q g] at h
    omega
  change (2 * q + 1) * d ≤ n * ((2 * q + 1 - 1) / 2)
  have hdiv : (2 * q + 1 - 1) / 2 = q := by omega
  rw [hdiv, hn]
  nlinarith only [hq]

/-- Every feasible number of blocks is at least the odd closed form. -/
theorem minimumTags_le {n d m : ℕ} (positive : 0 < d) (subhalf : 2 * d < n)
    (tag_pos : 0 < m) (capacity : m * d ≤ n * ((m - 1) / 2)) : minimumTags n d ≤ m := by
  let g := n - 2 * d
  let q := (m - 1) / 2
  have gpos : 0 < g := by dsimp [g]; omega
  have hn : n = 2 * d + g := by dsimp [g]; omega
  have hmq : 2 * q + 1 ≤ m := by dsimp [q]; omega
  have hprod := (Nat.mul_le_mul_right d hmq).trans capacity
  change (2 * q + 1) * d ≤ n * q at hprod
  rw [hn] at hprod
  have hq : d ≤ q * g := by nlinarith only [hprod]
  have hlt : d - 1 < q * g := by omega
  have hdiv := (Nat.div_lt_iff_lt_mul gpos).mpr hlt
  exact (show 2 * ((d - 1) / g + 1) + 1 ≤ 2 * q + 1 by omega).trans hmq

/-- The minimizing number has at least three tags. -/
theorem minimumTags_three_le (n d : ℕ) : 3 ≤ minimumTags n d := by
  unfold minimumTags
  have h : 0 ≤ (d - 1) / (n - 2 * d) := Nat.zero_le _
  omega

end FranklCoatom
