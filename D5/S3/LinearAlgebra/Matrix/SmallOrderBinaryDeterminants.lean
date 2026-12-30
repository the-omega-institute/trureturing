/- GID: D5/S3/LinearAlgebra/Matrix/SmallOrderBinaryDeterminants
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Binary matrices of order at most six have determinant magnitude at most nine. -/
import D5.S3.Arith.AbsoluteValues.Heights.Hadamard
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Int.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.Tactic
import Mathlib.Tactic.NormDet

/-! A finite Gram-matrix proof of the small-order binary determinant bound.
The signed-matrix problem of order seven is classical. The proof below uses Fischer's inequality
and kernel-checked determinants for the consecutive block patterns.
-/

namespace D5.S3.LinearAlgebra.Matrix.SmallOrderBinaryDeterminants

namespace IntervalBlockGram

open _root_.Matrix Finset

/-- The cuts between the seven ordered rows determine the contiguous blocks. -/
private def sameBlock (cuts : Fin 6 → Bool) (i j : Fin 7) : Prop :=
  ∀ k : Fin 6, min i.val j.val ≤ k.val → k.val < max i.val j.val → cuts k = false

private instance (cuts : Fin 6 → Bool) (i j : Fin 7) : Decidable (sameBlock cuts i j) := by
  unfold sameBlock
  infer_instance

private def gram (cuts : Fin 6 → Bool) : Matrix (Fin 7) (Fin 7) ℤ :=
  fun i j => if i = j then 7 else if sameBlock cuts i j then 3 else -1

private def entries (cuts : Fin 6 → Bool) : Array ℤ :=
  (List.ofFn fun k : Fin (7 * 7) => gram cuts k.divNat k.modNat).toArray

private theorem det_eq_list {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.det = BirdDet.birdDet n
      (List.ofFn fun k : Fin (n * n) => A k.divNat k.modNat).toArray := by
  calc
    A.det = BirdDet.birdDet n (Array.ofFn fun k : Fin (n * n) => A k.divNat k.modNat) := by
      have h := BirdDet.det_eq_birdDet
        (Array.ofFn fun k : Fin (n * n) => A k.divNat k.modNat)
        (Array.size_ofFn (f := fun k : Fin (n * n) => A k.divNat k.modNat))
      rwa [Matrix.ofArray_ofFn] at h
    _ = _ := congrArg (BirdDet.birdDet n) List.toArray_ofFn.symm

private theorem det_eq_computed (cuts : Fin 6 → Bool) :
    (gram cuts).det = BirdDet.birdDet 7 (entries cuts) :=
  det_eq_list (gram cuts)

set_option maxHeartbeats 5000000 in
private theorem every_block_bound : ∀ cuts : Fin 6 → Bool, BirdDet.birdDet 7 (entries cuts) < 409600 := by
  decide +kernel

private theorem det_lt (cuts : Fin 6 → Bool) : (gram cuts).det < 409600 := by
  rw [det_eq_computed]
  exact every_block_bound cuts

end IntervalBlockGram

namespace SortedRowBlocks

private def cuts (label : Fin 7 → ℕ) (k : Fin 6) : Bool :=
  decide (label k.castSucc ≠ label k.succ)

private def sameBlock (cuts : Fin 6 → Bool) (i j : Fin 7) : Prop :=
  ∀ k : Fin 6, min i.val j.val ≤ k.val → k.val < max i.val j.val → cuts k = false

private theorem sameBlock_iff {label : Fin 7 → ℕ} (sorted : Monotone label) (i j : Fin 7) :
    sameBlock (cuts label) i j ↔ label i = label j := by
  wlog ordered : i ≤ j generalizing i j
  · have flipped := this j i (le_of_not_ge ordered)
    simpa only [sameBlock, min_comm j.val i.val, max_comm j.val i.val, eq_comm (a := label j)] using flipped
  have i_le_j : i.val ≤ j.val := ordered
  simp only [sameBlock, min_eq_left i_le_j, max_eq_right i_le_j]
  constructor
  · intro noCut
    have along (d : ℕ) (inRange : i.val + d ≤ j.val) :
        label ⟨i.val + d, by omega⟩ = label i := by
      induction d with
      | zero => rfl
      | succ d ih =>
        let k : Fin 6 := ⟨i.val + d, by omega⟩
        have joined : cuts label k = false := noCut k (by dsimp [k]; omega)
          (by dsimp [k]; omega)
        have localEq : label k.castSucc = label k.succ := by
          simpa [cuts] using joined
        exact localEq.symm.trans (ih (by omega))
    have atJ := along (j.val - i.val) (by omega)
    have point : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 7) = j := by
      apply Fin.ext
      dsimp
      omega
    rw [point] at atJ
    exact atJ.symm
  · intro eq k low high
    have start : i ≤ k.castSucc := low
    have finish : k.succ ≤ j := by
      change k.val + 1 ≤ j.val
      omega
    have localEq : label k.castSucc = label k.succ :=
      le_antisymm (sorted (by exact Nat.le_succ k.val))
        ((sorted finish).trans (eq ▸ sorted start))
    simp [cuts, localEq]

end SortedRowBlocks

namespace ClusterGram

open _root_.Matrix

private theorem bound (G : Matrix (Fin 7) (Fin 7) ℤ)
    (diagonal : ∀ i, G i i = 7)
    (symmetric : ∀ i j, G i j = G j i)
    (off : ∀ i j, i ≠ j → G i j = -1 ∨ G i j = 3)
    (closed : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → G i j = 3 → G j k = 3 → G i k = 3) :
    G.det < 409600 := by
  classical
  let r (i j : Fin 7) := i = j ∨ G i j = 3
  have equiv : Equivalence r := by
    constructor
    · exact fun i => Or.inl rfl
    · intro i j h
      rcases h with eq | eq
      · exact Or.inl eq.symm
      · exact Or.inr ((symmetric j i).trans eq)
    · intro i j k hij hjk
      rcases hij with eq | edge <;> rcases hjk with eq2 | edge2
      · exact Or.inl (eq.trans eq2)
      · subst j
        exact Or.inr edge2
      · subst k
        exact Or.inr edge
      · by_cases ik : i = k
        · exact Or.inl ik
        · by_cases ij : i = j
          · subst j
            exact Or.inr edge2
          · by_cases jk : j = k
            · subst k
              exact Or.inr edge
            · exact Or.inr (closed i j k ij jk ik edge edge2)
  let classes : Setoid (Fin 7) := ⟨r, equiv⟩
  let number := Fintype.equivFin (Quotient classes)
  let label (i : Fin 7) : ℕ := (number (Quotient.mk classes i)).val
  have labels (i j : Fin 7) : label i = label j ↔ r i j := by
    constructor
    · intro same
      exact Quotient.exact (number.injective (Fin.ext same))
    · intro same
      exact congrArg (fun x => (number x).val) (Quotient.sound same)
  let e := Tuple.sort label
  let cut := SortedRowBlocks.cuts (label ∘ e)
  have sameBlock (i j : Fin 7) :
      IntervalBlockGram.sameBlock cut i j ↔ r (e i) (e j) :=
    (SortedRowBlocks.sameBlock_iff (Tuple.monotone_sort label) i j).trans (labels (e i) (e j))
  have reindexed : G.submatrix e e = IntervalBlockGram.gram cut := by
    ext i j
    by_cases equal : i = j
    · subst j
      simpa [IntervalBlockGram.gram] using diagonal (e i)
    · have distinct : e i ≠ e j := fun h => equal (e.injective h)
      change G (e i) (e j) = (if i = j then 7 else
        if IntervalBlockGram.sameBlock cut i j then 3 else -1)
      rw [ite_eq_right equal]
      by_cases together : IntervalBlockGram.sameBlock cut i j
      · rw [ite_eq_left together]
        exact ((sameBlock i j).mp together).resolve_left distinct
      · rw [ite_eq_right together]
        exact (off _ _ distinct).resolve_right
          (fun h => together ((sameBlock i j).mpr (Or.inr h)))
  calc
    G.det = (G.submatrix e e).det := (det_submatrix_equiv_self e G).symm
    _ = (IntervalBlockGram.gram cut).det := congrArg Matrix.det reindexed
    _ < 409600 := IntervalBlockGram.det_lt cut

end ClusterGram

open Finset _root_.Matrix

namespace FischerSevenRows

private theorem choose_front {p q n : ℕ} (sum : p + q = n) (x : Fin p → Fin n)
    (inj : Function.Injective x) :
    ∃ e : Fin p ⊕ Fin q ≃ Fin n, ∀ i, e (.inl i) = x i := by
  classical
  let r := Set.range x
  have size : Fintype.card r = p := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.ofInjective x inj).symm
  have rest : Fintype.card (rᶜ : Set (Fin n)) = q := by
    rw [Fintype.card_compl_set, size, Fintype.card_fin]
    omega
  let extend := Fintype.equivFinOfCardEq rest
  exact ⟨(Equiv.sumCongr (Equiv.ofInjective x inj) extend.symm).trans
    (Equiv.Set.sumCompl r), fun _ => rfl⟩

private theorem two_front {n : ℕ} (i j : Fin n) (different : i ≠ j) (big : 2 ≤ n) :
    ∃ e : Fin 2 ⊕ Fin (n-2) ≃ Fin n, e (.inl 0) = i ∧ e (.inl 1) = j := by
  let rows : Fin 2 → Fin n := ![i,j]
  have inj : Function.Injective rows := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [rows, Ne.symm different]
  obtain ⟨e, eq⟩ := choose_front (p := 2) (q := n-2) (by omega) rows inj
  exact ⟨e, eq 0, eq 1⟩

private theorem split_gram {p q n : ℕ}
    (A : Matrix (Fin n) (Fin 7) ℝ) (e : Fin p ⊕ Fin q ≃ Fin n) :
    let P := A.submatrix (e ∘ Sum.inl) id
    let Q := A.submatrix (e ∘ Sum.inr) id
    (A * Aᵀ).det ≤ (P * Pᵀ).det * (Q * Qᵀ).det := by
  let P := A.submatrix (e ∘ Sum.inl) id
  let Q := A.submatrix (e ∘ Sum.inr) id
  change (A * Aᵀ).det ≤ (P * Pᵀ).det * (Q * Qᵀ).det
  have rows : fromRows P Q = A.submatrix e id := by
    ext (i | i) j <;> rfl
  have gram :
      (A.submatrix e id) * (A.submatrix e id)ᵀ = (A * Aᵀ).submatrix e e := by
    ext i j
    simp [Matrix.mul_apply]
  simpa only [rows, gram, Matrix.det_submatrix_equiv_self] using
    Matrix.det_mul_transpose_self_fromRows_le P Q

/-- The large off-diagonal case is below the determinant threshold for a binary minor of ten. -/
private theorem bound_of_two_rows
    (A : Matrix (Fin 7) (Fin 7) ℝ)
    (length : ∀ i, A.row i ⬝ᵥ A.row i = 7)
    (pair : A.row 0 ⬝ᵥ A.row 1 = -5) :
    (A * Aᵀ).det < (640 : ℝ)^2 := by
  let e : Fin 2 ⊕ Fin 5 ≃ Fin 7 := finSumFinEquiv
  let P : Matrix (Fin 2) (Fin 7) ℝ := A.submatrix (e ∘ Sum.inl) id
  let Q : Matrix (Fin 5) (Fin 7) ℝ := A.submatrix (e ∘ Sum.inr) id
  have first : (P * Pᵀ).det = 24 := by
    rw [det_fin_two]
    change (A.row 0 ⬝ᵥ A.row 0) * (A.row 1 ⬝ᵥ A.row 1) -
      (A.row 0 ⬝ᵥ A.row 1) * (A.row 1 ⬝ᵥ A.row 0) = _
    rw [length, length, dotProduct_comm (A.row 1), pair]
    norm_num
  have second : (Q * Qᵀ).det ≤ 7^5 := by
    have lengthQ (i : Fin 5) : Q.row i ⬝ᵥ Q.row i = 7 := length (e (Sum.inr i))
    simpa only [lengthQ, prod_const, card_univ, Fintype.card_fin] using
      det_mul_transpose_self_le_prod Q
  calc
    (A * Aᵀ).det ≤ (P * Pᵀ).det * (Q * Qᵀ).det := split_gram A e
    _ = 24 * (Q * Qᵀ).det := by rw [first]
    _ ≤ 24 * 7^5 := mul_le_mul_of_nonneg_left second (by norm_num)
    _ < (640 : ℝ)^2 := by norm_num

private theorem four_rows_bound
    (A : Matrix (Fin 4) (Fin 7) ℝ)
    (length : ∀ i, A.row i ⬝ᵥ A.row i = 7)
    (dots : ∀ i j, i ≠ j → A.row i ⬝ᵥ A.row j = -1 ∨ A.row i ⬝ᵥ A.row j = 3) :
    (A * Aᵀ).det ≤ 2048 := by
  classical
  by_cases edge : ∃ i j, i ≠ j ∧ A.row i ⬝ᵥ A.row j = 3
  · obtain ⟨i, j, different, pair⟩ := edge
    obtain ⟨e, hi, hj⟩ := two_front i j different (by decide)
    let P : Matrix (Fin 2) (Fin 7) ℝ := A.submatrix (e ∘ Sum.inl) id
    let Q : Matrix (Fin 2) (Fin 7) ℝ := A.submatrix (e ∘ Sum.inr) id
    have first : (P * Pᵀ).det = 40 := by
      rw [det_fin_two]
      change (A.row (e (.inl 0)) ⬝ᵥ A.row (e (.inl 0))) *
        (A.row (e (.inl 1)) ⬝ᵥ A.row (e (.inl 1))) -
        (A.row (e (.inl 0)) ⬝ᵥ A.row (e (.inl 1))) *
        (A.row (e (.inl 1)) ⬝ᵥ A.row (e (.inl 0))) = _
      rw [hi, hj, length, length, dotProduct_comm (A.row j), pair]
      norm_num
    let x := e (.inr 0)
    let y := e (.inr 1)
    have distinct : x ≠ y := fun h => (by decide : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inr 1)
      (e.injective h)
    have second : (Q * Qᵀ).det ≤ 48 := by
      rw [det_fin_two]
      change (A.row x ⬝ᵥ A.row x) * (A.row y ⬝ᵥ A.row y) -
        (A.row x ⬝ᵥ A.row y) * (A.row y ⬝ᵥ A.row x) ≤ _
      rw [length, length, dotProduct_comm (A.row y)]
      rcases dots x y distinct with h | h <;> norm_num [h]
    calc
      (A * Aᵀ).det ≤ (P * Pᵀ).det * (Q * Qᵀ).det := split_gram A e
      _ = 40 * (Q * Qᵀ).det := by rw [first]
      _ ≤ 40 * 48 := mul_le_mul_of_nonneg_left second (by norm_num)
      _ ≤ 2048 := by norm_num
  · have off (i j : Fin 4) (different : i ≠ j) : A.row i ⬝ᵥ A.row j = -1 :=
      (dots i j different).resolve_right (fun h => edge ⟨i, j, different, h⟩)
    have gram : A * Aᵀ = !![7,-1,-1,-1; -1,7,-1,-1; -1,-1,7,-1; -1,-1,-1,7] := by
      ext i j
      fin_cases i <;> fin_cases j
      all_goals change A.row _ ⬝ᵥ A.row _ = _
      all_goals first | exact length _ | exact off _ _ (by decide)
    rw [gram]
    eval_det
    norm_num

private theorem bound_of_induced_path
    (A : Matrix (Fin 7) (Fin 7) ℝ)
    (length : ∀ i, A.row i ⬝ᵥ A.row i = 7)
    (dots : ∀ i j, i ≠ j → A.row i ⬝ᵥ A.row j = -1 ∨ A.row i ⬝ᵥ A.row j = 3)
    (pair01 : A.row 0 ⬝ᵥ A.row 1 = 3)
    (pair12 : A.row 1 ⬝ᵥ A.row 2 = 3)
    (missing02 : A.row 0 ⬝ᵥ A.row 2 = -1) :
    (A * Aᵀ).det < (640 : ℝ)^2 := by
  let e : Fin 3 ⊕ Fin 4 ≃ Fin 7 := finSumFinEquiv
  let P : Matrix (Fin 3) (Fin 7) ℝ := A.submatrix (e ∘ Sum.inl) id
  let Q : Matrix (Fin 4) (Fin 7) ℝ := A.submatrix (e ∘ Sum.inr) id
  have first : (P * Pᵀ) = !![7,3,-1; 3,7,3; -1,3,7] := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      change A.row _ ⬝ᵥ A.row _ = _
    all_goals first
      | exact length _
      | exact pair01
      | exact pair12
      | exact missing02
      | exact (dotProduct_comm _ _).trans pair01
      | exact (dotProduct_comm _ _).trans pair12
      | exact (dotProduct_comm _ _).trans missing02
  have firstDet : (P * Pᵀ).det = 192 := by
    rw [first]
    eval_det
  have second : (Q * Qᵀ).det ≤ 2048 := by
    apply four_rows_bound Q (fun i => length (e (Sum.inr i)))
    intro i j different
    exact dots _ _ (fun h => different (Sum.inr.inj (e.injective h)))
  calc
    (A * Aᵀ).det ≤ (P * Pᵀ).det * (Q * Qᵀ).det := split_gram A e
    _ = 192 * (Q * Qᵀ).det := by rw [firstDet]
    _ ≤ 192 * 2048 := mul_le_mul_of_nonneg_left second (by norm_num)
    _ < (640 : ℝ)^2 := by norm_num

end FischerSevenRows

open Finset _root_.Matrix

namespace NormalizeSevenRows

private theorem product_square_one {ι : Type*} [Fintype ι] (x : ι → ℤ)
    (square : ∀ i, x i * x i = 1) :
    (∏ i, x i) * (∏ i, x i) = 1 := by
  rw [← prod_mul_distrib]
  exact prod_eq_one (fun i _ => square i)

private theorem exists_normalized (A : Matrix (Fin 7) (Fin 7) ℤ)
    (sign : ∀ i j, A i j = 1 ∨ A i j = -1) :
    ∃ B : Matrix (Fin 7) (Fin 7) ℤ,
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      (∀ i, ∏ j, B i j = 1) ∧ B.det.natAbs = A.det.natAbs := by
  let scale (i : Fin 7) := ∏ j, A i j
  have scaleSquare (i : Fin 7) : scale i * scale i = 1 :=
    product_square_one (A i) (fun j => mul_self_eq_one_iff.mpr (sign i j))
  have scaleSign (i : Fin 7) : scale i = 1 ∨ scale i = -1 :=
    mul_self_eq_one_iff.mp (scaleSquare i)
  let B := diagonal scale * A
  have entry (i j : Fin 7) : B i j = scale i * A i j := diagonal_mul scale A i j
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i j
    rw [entry]
    rcases scaleSign i with h | h <;> rcases sign i j with ha | ha <;> simp [h, ha]
  · intro i
    simp only [entry, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    change scale i ^ 7 * scale i = 1
    calc
      scale i ^ 7 * scale i = (scale i * scale i) ^ 4 := by ring
      _ = 1 := by rw [scaleSquare, one_pow]
  · have totalSquare := product_square_one scale scaleSquare
    have totalSign := mul_self_eq_one_iff.mp totalSquare
    change ((diagonal scale * A).det).natAbs = A.det.natAbs
    rw [det_mul, det_diagonal, Int.natAbs_mul]
    rcases totalSign with h | h <;> simp [h]

end NormalizeSevenRows

open Finset

namespace EvenSignGram

/-- Two sign rows of length seven with product one disagree in an even number of entries. -/
private theorem dot_spectrum
    (a b : Fin 7 → ℤ)
    (asign : ∀ i, a i = 1 ∨ a i = -1)
    (bsign : ∀ i, b i = 1 ∨ b i = -1)
    (aproduct : ∏ i, a i = 1)
    (bproduct : ∏ i, b i = 1) :
    let d := ∑ i, a i * b i
    (d = 7 ∧ a = b) ∨ d = 3 ∨ d = -1 ∨ d = -5 := by
  classical
  let different (i : Fin 7) := a i * b i = -1
  let negative := univ.filter different
  let positive := univ.filter (fun i => ¬different i)
  have same (i : Fin 7) (hi : ¬different i) : a i * b i = 1 := by
    rcases asign i with ha | ha <;> rcases bsign i with hb | hb <;>
      simp_all [different]
  have prodNeg : (∏ i ∈ negative, a i * b i) = (-1 : ℤ) ^ negative.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun i hi => (mem_filter.mp hi).2)
  have prodPos : (∏ i ∈ positive, a i * b i) = 1 :=
    prod_eq_one fun i hi => same i (mem_filter.mp hi).2
  have exponent : (-1 : ℤ) ^ negative.card = 1 := by
    rw [← prodNeg, ← mul_one (∏ i ∈ negative, a i * b i), ← prodPos]
    change (∏ i ∈ univ.filter different, a i * b i) *
      (∏ i ∈ univ.filter (fun i => ¬different i), a i * b i) = ∏ i ∈ positive, a i * b i
    rw [prod_filter_mul_prod_filter_not, prod_mul_distrib, aproduct, bproduct, mul_one, prodPos]
  have even := (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)).mp exponent
  have sizes : negative.card + positive.card = 7 := by
    simpa only [negative, positive, card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) different
  have sumNeg : (∑ i ∈ negative, a i * b i) = -(negative.card : ℤ) := by
    rw [show (∑ i ∈ negative, a i * b i) = ∑ _i ∈ negative, (-1 : ℤ) from
      sum_congr rfl (fun i hi => (mem_filter.mp hi).2)]
    simp
  have sumPos : (∑ i ∈ positive, a i * b i) = positive.card := by
    rw [show (∑ i ∈ positive, a i * b i) = ∑ _i ∈ positive, (1 : ℤ) from
      sum_congr rfl (fun i hi => same i (mem_filter.mp hi).2)]
    simp
  have dot : (∑ i, a i * b i) = 7 - 2 * (negative.card : ℤ) := by
    rw [← sum_filter_add_sum_filter_not univ different (fun i => a i * b i)]
    change (∑ i ∈ negative, a i * b i) + (∑ i ∈ positive, a i * b i) = _
    rw [sumNeg, sumPos]
    omega
  dsimp only
  by_cases zero : negative.card = 0
  · refine Or.inl ⟨by omega, ?_⟩
    funext i
    have agreement : ¬different i := by
      intro hi
      have mem : i ∈ negative := mem_filter.mpr ⟨mem_univ _, hi⟩
      rw [card_eq_zero.mp zero] at mem
      exact notMem_empty _ mem
    have product := same i agreement
    rcases asign i with ha | ha <;> rcases bsign i with hb | hb <;> simp_all
  · right
    obtain ⟨half, twice⟩ := even
    omega

end EvenSignGram

open _root_.Matrix

namespace BinaryOrderSixBridge

private theorem bound_from_sign (signBound : ∀ H : Matrix (Fin 7) (Fin 7) ℤ,
    (∀ i j, H i j = 1 ∨ H i j = -1) → H.det.natAbs < 640)
    (A : Matrix (Fin 6) (Fin 6) ℤ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) :
    A.det.natAbs ≤ 9 := by
  let L : Matrix Unit (Fin 6) ℤ := fun _ _ => 1
  let C : Matrix (Fin 6) Unit ℤ := fun _ _ => 1
  let D : Matrix (Fin 6) (Fin 6) ℤ := fun i j => 1 - 2 * A i j
  let H := fromBlocks (1 : Matrix Unit Unit ℤ) L C D
  have allSigns (i j : Unit ⊕ Fin 6) : H i j = 1 ∨ H i j = -1 := by
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · change 1 - 2 * A i j = 1 ∨ 1 - 2 * A i j = -1
      rcases binary i j with h | h <;> norm_num [h]
  have blockEq : D - C * L = (-2 : ℤ) • A := by
    ext i j
    change (1 - 2 * A i j) - (C * L) i j = -2 * A i j
    rw [Matrix.mul_apply]
    simp [C, L]
  have determinant : H.det = (-2 : ℤ)^6 * A.det := by
    dsimp [H]
    rw [Matrix.det_fromBlocks_one₁₁, blockEq, Matrix.det_smul]
    simp
  let e : Fin 7 ≃ Unit ⊕ Fin 6 :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sum])).symm
  have bound : H.det.natAbs < 640 := by
    simpa only [Matrix.det_submatrix_equiv_self] using
      signBound (H.submatrix e e) (fun i j => allSigns (e i) (e j))
  rw [determinant, Int.natAbs_mul] at bound
  norm_num at bound
  omega

end BinaryOrderSixBridge

namespace SevenSignBound

open _root_.Matrix Finset

private theorem reindex_gram (A : Matrix (Fin 7) (Fin 7) ℝ) (e : Equiv.Perm (Fin 7)) :
    let B := A.submatrix e id
    (B * Bᵀ).det = (A * Aᵀ).det := by
  let B := A.submatrix e id
  have identity : B * Bᵀ = (A * Aᵀ).submatrix e e := by
    ext i j
    simp [B, Matrix.mul_apply]
  change (B * Bᵀ).det = (A * Aᵀ).det
  rw [identity, det_submatrix_equiv_self]

private theorem sign_bound (A : Matrix (Fin 7) (Fin 7) ℤ)
    (sign : ∀ i j, A i j = 1 ∨ A i j = -1) : A.det.natAbs < 640 := by
  classical
  obtain ⟨B, signB, prodB, sameAbs⟩ := NormalizeSevenRows.exists_normalized A sign
  rw [← sameAbs]
  change B.det.natAbs < (640 : ℤ).natAbs
  apply (Int.natAbs_lt_iff_sq_lt).mpr
  by_cases zero : B.det = 0
  · norm_num [zero]
  let G := B * Bᵀ
  have square : G.det = B.det^2 := by simp [G, det_mul, det_transpose, pow_two]
  have dotEq (i j : Fin 7) : G i j = ∑ k, B i k * B j k := rfl
  have diagonal (i : Fin 7) : G i i = 7 := by
    rw [dotEq]
    simpa using sum_congr
      (rfl : (univ : Finset (Fin 7)) = univ)
      (fun j _ => mul_self_eq_one_iff.mpr (signB i j))
  have symmetric (i j : Fin 7) : G i j = G j i := by
    simp only [dotEq]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have off (i j : Fin 7) (different : i ≠ j) : G i j = 3 ∨ G i j = -1 ∨ G i j = -5 := by
    have reading := EvenSignGram.dot_spectrum (B i) (B j) (signB i) (signB j) (prodB i) (prodB j)
    rcases reading with equal | other
    · exact False.elim (zero (det_zero_of_row_eq different equal.2))
    · exact other

  rw [← square]
  change G.det < 409600
  let R := B.map (Int.castRingHom ℝ)
  have reading (i j : Fin 7) : R.row i ⬝ᵥ R.row j = (G i j : ℝ) := by
    simp only [R, dotEq, dotProduct, Matrix.row, Matrix.map_apply,
      Int.cast_sum, Int.cast_mul]
    rfl
  have castGram : R * Rᵀ = G.map (Int.castRingHom ℝ) := by
    ext i j
    exact reading i j
  have transfer : (R * Rᵀ).det < (640 : ℝ)^2 → G.det < 409600 := by
    rw [castGram]
    change ((Int.castRingHom ℝ).mapMatrix G).det < (640 : ℝ)^2 → G.det < 409600
    rw [← (Int.castRingHom ℝ).map_det G]
    intro h
    norm_num at h
    exact_mod_cast h

  by_cases large : ∃ i j, i ≠ j ∧ G i j = -5
  · obtain ⟨i, j, different, pair⟩ := large
    obtain ⟨e, hi, hj⟩ := FischerSevenRows.two_front i j different (by decide)
    let perm : Equiv.Perm (Fin 7) := finSumFinEquiv.symm.trans e
    let S := R.submatrix perm id
    have n0 : perm 0 = i := hi
    have n1 : perm 1 = j := hj
    have diagS (k : Fin 7) : S.row k ⬝ᵥ S.row k = 7 := by
      change R.row (perm k) ⬝ᵥ R.row (perm k) = _
      simp [reading, diagonal]
    have pairS : S.row 0 ⬝ᵥ S.row 1 = -5 := by
      change R.row (perm 0) ⬝ᵥ R.row (perm 1) = _
      rw [n0, n1, reading, pair]
      norm_num
    apply transfer
    rw [← reindex_gram R perm]
    exact FischerSevenRows.bound_of_two_rows S diagS pairS

  have small (i j : Fin 7) (different : i ≠ j) : G i j = -1 ∨ G i j = 3 := by
    rcases off i j different with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact False.elim (large ⟨i, j, different, h⟩)
  by_cases path : ∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      G i j = 3 ∧ G j k = 3 ∧ G i k = -1
  · obtain ⟨i, j, k, hij, hjk, hik, pair01, pair12, missing02⟩ := path
    let rows : Fin 3 → Fin 7 := ![i,j,k]
    have inj : Function.Injective rows := by
      intro u v h
      fin_cases u <;> fin_cases v <;> simp_all [rows, Ne.symm hij, Ne.symm hjk, Ne.symm hik]
    obtain ⟨e, eq⟩ := FischerSevenRows.choose_front (p := 3) (q := 4) rfl rows inj
    let perm : Equiv.Perm (Fin 7) := finSumFinEquiv.symm.trans e
    let S := R.submatrix perm id
    have n0 : perm 0 = i := eq 0
    have n1 : perm 1 = j := eq 1
    have n2 : perm 2 = k := eq 2
    have diagS (a : Fin 7) : S.row a ⬝ᵥ S.row a = 7 := by
      change R.row (perm a) ⬝ᵥ R.row (perm a) = _
      simp [reading, diagonal]
    have dotS (a b : Fin 7) : S.row a ⬝ᵥ S.row b = (G (perm a) (perm b) : ℝ) :=
      reading (perm a) (perm b)
    have dotsS (a b : Fin 7) (ne : a ≠ b) :
        S.row a ⬝ᵥ S.row b = -1 ∨ S.row a ⬝ᵥ S.row b = 3 := by
      rcases small (perm a) (perm b) (fun h => ne (perm.injective h)) with h | h
      · exact Or.inl (by rw [dotS, h]; norm_num)
      · exact Or.inr (by rw [dotS, h]; norm_num)
    apply transfer
    rw [← reindex_gram R perm]
    apply FischerSevenRows.bound_of_induced_path S diagS dotsS
    · rw [dotS, n0, n1, pair01]
      norm_num
    · rw [dotS, n1, n2, pair12]
      norm_num
    · rw [dotS, n0, n2, missing02]
      norm_num
  · apply ClusterGram.bound G diagonal symmetric small
    intro i j k hij hjk hik eij ejk
    exact (small i k hik).resolve_left
      (fun eik => path ⟨i, j, k, hij, hjk, hik, eij, ejk, eik⟩)

private theorem binary_bound (A : Matrix (Fin 6) (Fin 6) ℤ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) : A.det.natAbs ≤ 9 :=
  BinaryOrderSixBridge.bound_from_sign sign_bound A binary

end SevenSignBound

open _root_.Matrix

theorem det_natAbs_le_nine {d : ℕ} (small : d ≤ 6) (A : Matrix (Fin d) (Fin d) ℤ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) : A.det.natAbs ≤ 9 := by
  let padded := fromBlocks A (0 : Matrix (Fin d) (Fin (6-d)) ℤ) (0 : Matrix (Fin (6-d)) (Fin d) ℤ) 1
  let e : Fin 6 ≃ Fin d ⊕ Fin (6-d) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le small))).symm
  have digits (i j : Fin d ⊕ Fin (6-d)) : padded i j = 0 ∨ padded i j = 1 := by
    rcases i with i | i <;> rcases j with j | j
    · exact binary i j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · change (1 : Matrix (Fin (6-d)) (Fin (6-d)) ℤ) i j = 0 ∨
        (1 : Matrix (Fin (6-d)) (Fin (6-d)) ℤ) i j = 1
      by_cases same : i = j <;> simp [Matrix.one_apply, same]
  have big := SevenSignBound.binary_bound (padded.submatrix e e) (fun i j => digits (e i) (e j))
  rw [det_submatrix_equiv_self] at big
  have determinant : padded.det = A.det := by
    change (fromBlocks A (0 : Matrix (Fin d) (Fin (6-d)) ℤ) (0 : Matrix (Fin (6-d)) (Fin d) ℤ) 1).det = A.det
    rw [det_fromBlocks_zero₂₁, det_one, mul_one]
  rwa [determinant] at big

end D5.S3.LinearAlgebra.Matrix.SmallOrderBinaryDeterminants
