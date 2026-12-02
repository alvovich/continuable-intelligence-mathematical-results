import WignerDilation.OperatorProofs.MatrixWordSum

namespace WignerDilation.OperatorProofs

/-- Duplicate every color of a word in adjacent positions. -/
def doubledColor {ι : Type*} {p : ℕ} (w : Fin p → ι) (e : Fin (2 * p)) : ι :=
  w ⟨e.val / 2, by have := e.isLt; omega⟩

theorem doubledColor_injective {ι : Type*} {p : ℕ} :
    Function.Injective (doubledColor (ι := ι) (p := p)) := by
  intro c d h
  funext i
  let j : Fin (2 * p) := ⟨2 * i.val, by have := i.isLt; omega⟩
  have hidx : (⟨j.val / 2, by have := j.isLt; omega⟩ : Fin p) = i := by
    apply Fin.ext
    dsimp [j]
    omega
  have hj := congrFun h j
  exact (congrArg c hidx).symm.trans (hj.trans (congrArg d hidx))

private theorem doubledColor_cons_first {ι : Type*} {p : ℕ} (i : ι) (w : Fin p → ι) :
    doubledColor (@Fin.cons p (fun _ ↦ ι) i w) (0 : Fin (2 * (p + 1))) = i := by
  simp [doubledColor]

private theorem doubledColor_cons_second {ι : Type*} {p : ℕ} (i : ι) (w : Fin p → ι) :
    doubledColor (@Fin.cons p (fun _ ↦ ι) i w) (Fin.succ (0 : Fin (2 * p + 1))) = i := by
  unfold doubledColor
  have hidx : (⟨(Fin.succ (0 : Fin (2 * p + 1))).val / 2,
      by have := (Fin.succ (0 : Fin (2 * p + 1))).isLt; omega⟩ : Fin (p + 1)) = 0 := by
    apply Fin.ext
    change 1 / 2 = 0
    decide
  rw [hidx, Fin.cons_zero]

private theorem doubledColor_cons_succ_succ {ι : Type*} {p : ℕ} (i : ι) (w : Fin p → ι)
    (e : Fin (2 * p)) :
    doubledColor (@Fin.cons p (fun _ ↦ ι) i w) e.succ.succ = doubledColor w e := by
  unfold doubledColor
  have he : e.val / 2 < p := by have := e.isLt; omega
  have he' : (⟨e.succ.succ.val / 2, by have := e.isLt; omega⟩ : Fin (p + 1)) =
      (⟨e.val / 2, he⟩ : Fin p).succ := by
    apply Fin.ext
    simp only [Fin.val_succ]
    omega
  rw [he', Fin.cons_succ]

theorem ofFn_doubledColor {ι : Type*} {p : ℕ} (w : Fin p → ι) :
    List.ofFn (doubledColor w) = (List.ofFn w).flatMap (fun i ↦ [i,i]) := by
  induction p with
  | zero => simp
  | succ p ih =>
    let i := w 0
    let v := Fin.tail w
    have hw : w = Fin.cons i v := (Fin.cons_self_tail w).symm
    rw [hw]
    change List.ofFn (fun e : Fin (2 * p + 2) ↦ doubledColor (Fin.cons i v) e) =
      (List.ofFn (Fin.cons i v)).flatMap (fun i ↦ [i,i])
    rw [List.ofFn_succ (f := fun e : Fin (2 * p + 2) ↦ doubledColor (Fin.cons i v) e),
      List.ofFn_succ]
    rw [doubledColor_cons_first, doubledColor_cons_second]
    simp_rw [doubledColor_cons_succ_succ]
    rw [List.ofFn_succ, List.flatMap_cons, Fin.cons_zero]
    simp only [Fin.cons_succ, ih]
    rfl

/-- Exact powers of the original matrix square-sum, expanded as doubled-color words. -/
theorem squareSum_pow_eq_sum_doubled_words {R ι : Type*} [Semiring R] [Fintype ι]
    (A : ι → R) (p : ℕ) :
    (∑ i, A i * A i) ^ p =
      ∑ w : Fin p → ι, (List.ofFn fun e : Fin (2 * p) ↦ A (doubledColor w e)).prod := by
  rw [squareSum_pow_eq_sum_ofFn_doubled_prod]
  apply Finset.sum_congr rfl
  intro w _
  have h := congrArg (List.map A) (ofFn_doubledColor w)
  rw [List.map_ofFn, List.map_flatMap] at h
  change _ = (List.ofFn (A ∘ doubledColor w)).prod
  rw [h]
  rfl

end WignerDilation.OperatorProofs
