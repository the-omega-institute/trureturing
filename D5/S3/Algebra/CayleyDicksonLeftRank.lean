/- GID: D5/S3/Algebra/CayleyDicksonLeftRank
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonLeftRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact ranks of two-term left multiplication in the octonions and sedenions. -/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Data.Rat.Cast.Defs

/-!
Use the ordered basis of the Cayley–Dickson doubling
`(a,b)(c,d) = (ac - conj(d)b, da + b conj(c))` over the rationals.
For the two-term left multipliers, each column has two signed entries.
The rank proof selects orthogonal columns and reconstructs every original column.
-/

namespace CayleyDicksonRank

open Matrix
open scoped TensorProduct

/-- Sign of the basis product, whose index is the XOR of the two indices.
The four cases are respectively ac, da, b conj(c), and -conj(d)b. -/
def sign : Nat → Nat → Nat → Int
  | 0, _, _ => 1
  | n + 1, a, b =>
    let h := 2 ^ n
    if a < h then
      if b < h then sign n a b else sign n (b-h) a
    else
      if b < h then (if b = 0 then 1 else -1) * sign n (a-h) b
      else (if b = h then -1 else 1) * sign n (b-h) (a-h)

abbrev Index (n : Nat) := Fin (2 ^ n)

def xor {n : Nat} (a b : Index n) : Index n :=
  (BitVec.xor ⟨a⟩ ⟨b⟩).toFin

def basisCoeff {n : Nat} (a k r : Index n) : Int :=
  if r = xor a k then sign n a.val k.val else 0

def entry {n : Nat} (a b r k : Index n) : Int :=
  basisCoeff a k r + basisCoeff b k r

/-- Extend the doubling basis product bilinearly to rational vectors. -/
def multiply {n : Nat} (x y : Index n → ℚ) : Index n → ℚ :=
  fun r => ∑ i, x i * ∑ k, (basisCoeff i k r : ℚ) * y k

def axis {n : Nat} (i : Index n) : Index n → ℚ :=
  fun j => if j = i then 1 else 0

/-- The matrix of left multiplication by the sum of the two basis vectors,
in the ordered basis of the iterated doubling. -/
def left {n : Nat} (a b : Index n) : Matrix (Index n) (Index n) ℚ :=
  fun r k => entry a b r k

theorem left_is_multiply {n : Nat} (a b : Index n) (y : Index n → ℚ) :
    left a b *ᵥ y = multiply (axis a + axis b) y := by
  funext r
  change (∑ k, (entry a b r k : ℚ) * y k) = _
  simp [entry, multiply, axis, add_mul, Finset.sum_add_distrib, ite_mul,
    Finset.sum_ite_eq']

private def dot {n : Nat} (a b k l : Index n) : Int :=
  sign n a.val k.val * entry a b (xor a k) l +
  sign n b.val k.val * entry a b (xor b k) l

private def partner {n : Nat} (a b k : Index n) : Index n := xor a (xor b k)

private def keep {n : Nat} (a b k : Index n) : Bool :=
  let p := partner a b k
  decide (k ≤ p ∨ (dot a b k p ≠ 2 ∧ dot a b k p ≠ -2))

private def scale {n : Nat} (a b k : Index n) : Int :=
  sign n a.val k.val * sign n b.val (partner a b k).val

private def target {n : Nat} (a b k : Index n) : Index n :=
  if keep a b k then k else partner a b k

private def coefficient {n : Nat} (a b k : Index n) : Int :=
  if keep a b k then 1 else scale a b k

private def mask {n : Nat} (a b : Index n) : Index n → ℚ :=
  fun k => if keep a b k then 1 else 0

private def retained {n : Nat} (a b : Index n) : Finset (Index n) :=
  Finset.univ.filter (fun k => keep a b k = true)

private theorem actual_dot {n : Nat} (a b k l : Index n) :
    ((left a b)ᵀ * left a b) k l = (dot a b k l : ℚ) := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, left, entry, basisCoeff, dot, Int.cast_add,
    Int.cast_mul, Int.cast_ite, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_mul]

private theorem rank_certificate {n : Nat} (a b : Index n)
    (hDot : ∀ k l, keep a b k = true → keep a b l = true →
      dot a b k l = if k = l then 2 else 0)
    (hRecover : ∀ r k, keep a b (target a b k) = true ∧
      entry a b r k = coefficient a b k * entry a b r (target a b k)) :
    (left a b).rank = (retained a b).card := by
  classical
  let D := Matrix.diagonal (mask a b)
  let C := left a b * D
  let H : Matrix (Index n) (Index n) ℚ :=
    fun r k => if r = target a b k then coefficient a b k else 0
  have hC (r k) : C r k = left a b r k * mask a b k := by
    exact Matrix.mul_diagonal (mask a b) (left a b) r k
  have hGram : Cᵀ * C = Matrix.diagonal (fun k => if keep a b k then (2 : ℚ) else 0) := by
    ext k l
    have h : (Cᵀ * C) k l = mask a b k * mask a b l * ((left a b)ᵀ * left a b) k l := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hC, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [h, actual_dot]
    simp only [Matrix.diagonal_apply]
    cases hk : keep a b k <;> cases hl : keep a b l
    · simp [mask, hk, hl]
    · simp [mask, hk, hl]
    · by_cases he : k = l
      · subst l
        simp [hk] at hl
      · simp [mask, hk, hl, he]
    · have hc := hDot k l hk hl
      by_cases he : k = l <;> simp [mask, hk, hl, he] at hc ⊢ <;> simp [hc]
  have hRestore : C * H = left a b := by
    ext r k
    obtain ⟨hm, hv⟩ := hRecover r k
    rw [Matrix.mul_apply]
    simp only [H, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hC,
      mask, hm, mul_one]
    simpa [left, mul_comm] using
      (congrArg (fun z : Int => (z : ℚ)) hv).symm
  have hCard (f : Index n → ℚ) (hf : ∀ k, f k ≠ 0 ↔ keep a b k = true) :
      (Matrix.diagonal f).rank = (retained a b).card := by
    rw [Matrix.rank_diagonal]
    let e : {k // f k ≠ 0} ≃ ↥(retained a b) := Equiv.subtypeEquivRight fun k => by
      simpa [retained] using hf k
    exact (Fintype.card_congr e).trans (Fintype.card_coe _)
  have hD : D.rank = (retained a b).card := by
    apply hCard
    intro k
    cases hk : keep a b k <;> simp [mask, hk]
  have hLower : (retained a b).card ≤ (left a b).rank := by
    have hx := Matrix.rank_mul_le_right Cᵀ C
    have hy := Matrix.rank_mul_le_left (left a b) D
    rw [hGram, hCard _ (fun k => by cases keep a b k <;> simp)] at hx
    exact hx.trans hy
  have hUpper : (left a b).rank ≤ (retained a b).card := by
    rw [← hRestore, ← hD]
    exact (Matrix.rank_mul_le_left C H).trans (Matrix.rank_mul_le_right (left a b) D)
  exact Nat.le_antisymm hUpper hLower

def low {n : Nat} (i : Index n) : Index (n+1) :=
  ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩

def high {n : Nat} (j : Index n) : Index (n+1) :=
  ⟨2 ^ n + j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩

def exceptional (i j : Index 3) : Bool := decide (i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j)

private def checked {n : Nat} (a b : Index n) (r : Nat) : Prop :=
    (∀ k l, keep a b k = true → keep a b l = true →
      dot a b k l = if k = l then 2 else 0) ∧
    (∀ p k, keep a b (target a b k) = true ∧
      entry a b p k = coefficient a b k * entry a b p (target a b k)) ∧
    (retained a b).card = r

instance {n : Nat} (a b : Index n) (r : Nat) : Decidable (checked a b r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem checked_oct (i j : Index 2) :
    checked (low i) (high j) 8 := by
  have h : ∀ i j : Index 2, checked (low i) (high j) 8 := by decide +kernel
  exact h i j

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem checked_sed (i j : Index 3) :
    checked (low i) (high j) (if exceptional i j then 12 else 16) := by
  fin_cases i <;>
    first
    | exact (show ∀ j : Index 3, checked (low _) (high j)
        (if exceptional _ j then 12 else 16) from by decide +kernel) j

theorem octonion_rank (i j : Index 2) : (left (low i) (high j)).rank = 8 := by
  obtain ⟨hDot, hRecover, hCard⟩ := checked_oct i j
  exact (rank_certificate _ _ hDot hRecover).trans hCard

theorem sedenion_rank (i j : Index 3) :
    (left (low i) (high j)).rank = if exceptional i j then 12 else 16 := by
  obtain ⟨hDot, hRecover, hCard⟩ := checked_sed i j
  exact (rank_certificate _ _ hDot hRecover).trans hCard

private theorem sedenion_count :
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => exceptional ij.1 ij.2)).card = 42 ∧
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => !exceptional ij.1 ij.2)).card = 22 := by
  let nonzero : Finset (Index 3) := Finset.univ.erase 0
  let diagonal := nonzero.image (fun i => (i, i))
  have diagonal_subset : diagonal ⊆ nonzero.product nonzero := by
    intro pair h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_product.mpr ⟨hi, hi⟩
  have diagonal_card : diagonal.card = nonzero.card :=
    Finset.card_image_of_injective nonzero (fun _ _ h => congrArg Prod.fst h)
  have nonzero_card : nonzero.card = 7 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rfl
  have filter_eq :
      Finset.univ.filter (fun ij : Index 3 × Index 3 => exceptional ij.1 ij.2) =
        nonzero.product nonzero \ diagonal := by
    ext ⟨i, j⟩
    have hdiag : (i, j) ∈ diagonal ↔ i = j ∧ i ∈ nonzero := by
      constructor
      · intro h
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
        cases he
        exact ⟨rfl, hx⟩
      · rintro ⟨rfl, hi⟩
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    have hp : (i, j) ∈ nonzero.product nonzero ↔ i ∈ nonzero ∧ j ∈ nonzero :=
      Finset.mem_product
    rw [Finset.mem_filter, Finset.mem_sdiff, hdiag, hp]
    have hm (a : Index 3) : a ∈ nonzero ↔ a ≠ 0 := by simp [nonzero]
    simp only [hm, Finset.mem_univ, true_and, exceptional, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hj, hij⟩
      exact ⟨⟨hi, hj⟩, fun hd => hij hd.1⟩
    · rintro ⟨⟨hi, hj⟩, h⟩
      exact ⟨hi, hj, fun hij => h ⟨hij, hi⟩⟩
  have hex :
      (Finset.univ.filter (fun ij : Index 3 × Index 3 => exceptional ij.1 ij.2)).card = 42 := by
    have hp : (nonzero.product nonzero).card = nonzero.card * nonzero.card :=
      Finset.card_product _ _
    rw [filter_eq, Finset.card_sdiff_of_subset diagonal_subset, hp,
      diagonal_card, nonzero_card]
  refine ⟨hex, ?_⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun ij : Index 3 × Index 3 => exceptional ij.1 ij.2 = true)
  rw [hex, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
  change 42 + (Finset.univ.filter
    (fun ij : Index 3 × Index 3 => ¬ exceptional ij.1 ij.2 = true)).card = 64 at hpart
  have hrest :
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => ¬ exceptional ij.1 ij.2 = true)).card =
      22 := by omega
  have heq : (fun ij : Index 3 × Index 3 => (!exceptional ij.1 ij.2) = true) =
      (fun ij => ¬ exceptional ij.1 ij.2 = true) := by
    funext ij
    cases exceptional ij.1 ij.2 <;> simp
  simpa only [heq] using hrest

private theorem sedenion_nullity (i j : Index 3) :
    Module.finrank ℚ (LinearMap.ker (left (low i) (high j)).mulVecLin) =
      if exceptional i j then 4 else 0 := by
  have h := (left (low i) (high j)).mulVecLin.finrank_range_add_finrank_ker
  change (left (low i) (high j)).rank + _ = _ at h
  rw [sedenion_rank, Module.finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_fin] at h
  cases he : exceptional i j <;> simp_all
  omega

private theorem sedenion_zero_divisor (r : Index 4) :
    left (1 : Index 4) 10 r 4 - left (1 : Index 4) 10 r 15 = 0 := by
  have h : ∀ r : Index 4,
      entry (1 : Index 4) 10 r 4 = entry (1 : Index 4) 10 r 15 := by decide +kernel
  exact sub_eq_zero.mpr (congrArg (fun z : Int => (z : ℚ)) (h r))

private theorem zero_divisor_vector :
    let v : Index 4 → ℚ := fun k => if k = 4 then 1 else if k = 15 then -1 else 0
    v ≠ 0 ∧ left (1 : Index 4) 10 *ᵥ v = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have h4 := congrFun h (4 : Index 4)
    norm_num at h4
  · funext r
    change (∑ k, left (1 : Index 4) 10 r k *
      (if k = 4 then 1 else if k = 15 then -1 else 0)) = 0
    have h : ∀ k : Index 4,
        (if k = 4 then (1 : ℚ) else if k = 15 then -1 else 0) =
        (if k = 4 then 1 else 0) + (if k = 15 then -1 else 0) := by
      intro k
      by_cases h4 : k = 4
      · subst k; norm_num
      · simp [h4]
    simp only [h, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one, mul_neg_one, ← sub_eq_add_neg]
    exact sedenion_zero_divisor r

private theorem signed_zero_product :
    multiply (axis (1 : Index 4) + axis 10) (axis 4 - axis 15) = 0 := by
  rw [← left_is_multiply]
  have hv : axis (4 : Index 4) - axis 15 =
      (fun k => if k = 4 then (1 : ℚ) else if k = 15 then -1 else 0) := by
    funext k
    by_cases h : k = 4
    · subst k; norm_num [axis]
    · by_cases h' : k = 15 <;> simp [axis, h, h']
  exact hv ▸ zero_divisor_vector.2

private theorem tensor_rank
    {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    [Module ℚ M] [Module ℚ N] [Module ℚ P] [Module ℚ Q]
    (f : M →ₗ[ℚ] P) (g : N →ₗ[ℚ] Q) :
    Module.finrank ℚ (LinearMap.range (TensorProduct.map f g)) =
      Module.finrank ℚ (LinearMap.range f) * Module.finrank ℚ (LinearMap.range g) := by
  let A := LinearMap.range f
  let B := LinearMap.range g
  obtain ⟨r, hr⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  obtain ⟨s, hs⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  have hi : Function.Injective (TensorProduct.mapIncl A B) := by
    apply Function.LeftInverse.injective (g := TensorProduct.map r s)
    intro z
    change (TensorProduct.map r s) ((TensorProduct.map A.subtype B.subtype) z) = z
    rw [TensorProduct.map_map r s A.subtype B.subtype, hr, hs, TensorProduct.map_id]
    rfl
  rw [TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj hi, Module.finrank_tensorProduct]

private theorem tensor_cube_rank (i j : Index 3) :
    let f := (left (low i) (high j)).mulVecLin
    Module.finrank ℚ (LinearMap.range (TensorProduct.map (TensorProduct.map f f) f)) =
      (if exceptional i j then 1728 else 4096) := by
  dsimp only
  rw [tensor_rank, tensor_rank]
  change (left (low i) (high j)).rank * (left (low i) (high j)).rank *
    (left (low i) (high j)).rank = (if exceptional i j then 1728 else 4096)
  rw [sedenion_rank]
  split <;> rfl

private theorem tensor_cube_nullity (i j : Index 3) :
    let f := (left (low i) (high j)).mulVecLin
    Module.finrank ℚ (LinearMap.ker (TensorProduct.map (TensorProduct.map f f) f)) =
      (if exceptional i j then 2368 else 0) := by
  dsimp only
  let V := Index 4 → ℚ
  let T := (V ⊗[ℚ] V) ⊗[ℚ] V
  have dimension : Module.finrank ℚ T = 4096 := by
    norm_num [T, V, Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card]
  have : Module.Finite ℚ T := Module.finite_of_finrank_eq_succ (n := 4095) dimension
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℚ) (V := T) (V₂ := T)
    (TensorProduct.map
      (TensorProduct.map (left (low i) (high j)).mulVecLin (left (low i) (high j)).mulVecLin)
      (left (low i) (high j)).mulVecLin)
  rw [tensor_cube_rank i j, dimension] at h
  let f : V →ₗ[ℚ] V := (left (low i) (high j)).mulVecLin
  let k := Module.finrank ℚ (LinearMap.ker (TensorProduct.map (TensorProduct.map f f) f))
  change (if exceptional i j then 1728 else 4096) + k = 4096 at h
  change k = (if exceptional i j then 2368 else 0)
  let rank := if exceptional i j then 1728 else 4096
  calc
    k = rank + k - rank := (Nat.add_sub_cancel_left rank k).symm
    _ = 4096 - rank := congrArg (fun n => n - rank) h
    _ = (if exceptional i j then 2368 else 0) := by
      dsimp only [rank]
      cases exceptional i j <;> rfl

/-- Rank, nullity, signed zero product and tensor rank in the sixteen-dimensional
doubling. The indices 0 and the equal-index pairs are the full-rank cases. -/
theorem sedenion_statistics :
    (∀ i j : Index 3,
      let f := (left (low i) (high j)).mulVecLin
      Module.finrank ℚ (LinearMap.ker f) = (if exceptional i j then 4 else 0) ∧
      Module.finrank ℚ (LinearMap.range (TensorProduct.map (TensorProduct.map f f) f)) =
        (if exceptional i j then 1728 else 4096) ∧
      Module.finrank ℚ (LinearMap.ker (TensorProduct.map (TensorProduct.map f f) f)) =
        (if exceptional i j then 2368 else 0)) ∧
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => exceptional ij.1 ij.2 = true)).card = 42 ∧
    (Finset.univ.filter (fun ij : Index 3 × Index 3 => !exceptional ij.1 ij.2 = true)).card = 22 ∧
    multiply (axis (1 : Index 4) + axis 10) (axis 4 - axis 15) = 0 :=
  ⟨fun i j => ⟨sedenion_nullity i j, tensor_cube_rank i j, tensor_cube_nullity i j⟩, sedenion_count.1,
    sedenion_count.2, signed_zero_product⟩

end CayleyDicksonRank
