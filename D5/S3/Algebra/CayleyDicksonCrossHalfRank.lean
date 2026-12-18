/- GID: D5/S3/Algebra/CayleyDicksonCrossHalfRank
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonCrossHalfRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cross-half signed Cayley-Dickson basis sums decompose the actual left multiplication matrix into two-dimensional blocks. -/

import D5.S3.Quantum.Information.GramGeometry.CycleGramSupport
import Mathlib.Data.Rat.Defs

namespace D5.S3.Algebra.CayleyDicksonCrossHalfRank

open Matrix

set_option autoImplicit false

/-- A family of two-dimensional blocks, with first and second coordinates
grouped into the two halves of the matrix. -/
def pairedMatrix {I K : Type*} [DecidableEq I] [Zero K]
    (a b c d : I → K) : Matrix (I ⊕ I) (I ⊕ I) K :=
  fromBlocks (diagonal a) (diagonal b) (diagonal c) (diagonal d)

/-- Each nonzero first pivot contributes one to rank; precisely those pairs
with nonzero two-by-two determinant contribute a second dimension. -/
private theorem rank_pairedMatrix {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    (a b c d : I → K) (ha : ∀ i, a i ≠ 0) :
    (pairedMatrix a b c d).rank =
      Fintype.card I + (Finset.univ.filter fun i => a i * d i ≠ b i * c i).card := by
  classical
  have haUnit : IsUnit a := Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (ha i)
  have hA : IsUnit (diagonal a) := Matrix.isUnit_diagonal.mpr haUnit
  have hInv : Ring.inverse a = fun i => (a i)⁻¹ := by
    funext i
    have hi := congrFun (Ring.mul_inverse_cancel a haUnit) i
    change a i * Ring.inverse a i = 1 at hi
    exact (mul_left_cancel₀ (ha i) (hi.trans (mul_inv_cancel₀ (ha i)).symm))
  unfold pairedMatrix
  rw [D5.S3.Quantum.Information.GramGeometry.CycleGramSupport.rank_fromBlocks_schur _ _ _ _ hA,
    Matrix.inv_diagonal, hInv]
  simp only [diagonal_mul_diagonal, diagonal_sub, rank_diagonal,
    Fintype.card_subtype]
  apply congrArg (fun k : ℕ => Fintype.card I + k)
  apply congrArg (fun s : Finset I => s.card)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h : a i ≠ 0 := ha i
  have hcalc : d i - c i * (a i)⁻¹ * b i = 0 ↔ a i * d i = b i * c i := by
    rw [sub_eq_zero]
    constructor
    · intro he
      rw [he]
      field_simp [h]
    · intro he
      apply mul_left_cancel₀ h
      rw [he]
      field_simp [h]
  exact not_congr hcalc

/-- Conjugation is positive at the identity basis vector and negative elsewhere. -/
def conjSign (q : ℕ) : ℚ := if q = 0 then 1 else -1

/-- Signed Cayley-Dickson multiplication, following the four half-index cases. -/
def sign : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 1
  | n + 1, p, q =>
    let m := 2^n
    if p < m then
      if q < m then sign n p q else sign n (q-m) p
    else
      if q < m then conjSign q * sign n (p-m) q
      else -conjSign (q-m) * sign n (q-m) (p-m)

private theorem conjSign_ne_zero (q : ℕ) : conjSign q ≠ 0 := by
  unfold conjSign
  split <;> norm_num

private theorem sign_ne_zero (n p q : ℕ) : sign n p q ≠ 0 := by
  induction n generalizing p q with
  | zero => simp [sign]
  | succ n ih =>
      simp only [sign]
      split <;> split <;> simp [ih, conjSign_ne_zero]

abbrev Half (n : ℕ) := Fin (2^n)
abbrev Index (n : ℕ) := Half n ⊕ Half n

/-- Numeric index of a basis vector in the lower or upper half. -/
def index {n : ℕ} : Index n → ℕ
  | .inl p => p.val
  | .inr p => 2^n + p.val

private theorem index_injective {n : ℕ} : Function.Injective (@index n) := by
  intro a b h
  cases a <;> cases b <;> rename_i a b
  · exact congrArg Sum.inl (Fin.ext h)
  · change a.val = 2^n + b.val at h
    omega
  · change 2^n + a.val = b.val at h
    omega
  · apply congrArg Sum.inr
    apply Fin.ext
    change 2^n + a.val = 2^n + b.val at h
    omega

/-- XOR within one half. -/
def xorHalf {n : ℕ} (a b : Half n) : Half n :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

private theorem xorHalf_comm {n : ℕ} (a b : Half n) :
    xorHalf a b = xorHalf b a := by
  apply Fin.ext
  exact Nat.xor_comm _ _

private theorem xorHalf_cancel {n : ℕ} (a b : Half n) :
    xorHalf a (xorHalf a b) = b := by
  apply Fin.ext
  simp [xorHalf, ← Nat.xor_assoc]

private theorem xorHalf_assoc {n : ℕ} (a b c : Half n) :
    xorHalf (xorHalf a b) c = xorHalf a (xorHalf b c) := by
  apply Fin.ext
  exact Nat.xor_assoc _ _ _

/-- Translation by XOR in a finite binary coordinate is an involutive permutation. -/
def xorPerm {n : ℕ} (a : Half n) : Half n ≃ Half n :=
  ⟨xorHalf a, xorHalf a, xorHalf_cancel a, xorHalf_cancel a⟩

/-- XOR of full basis indices, in the lower/upper representation. -/
def xorIndex {n : ℕ} : Index n → Index n → Index n
  | .inl a, .inl b => .inl (xorHalf a b)
  | .inl a, .inr b => .inr (xorHalf a b)
  | .inr a, .inl b => .inr (xorHalf a b)
  | .inr a, .inr b => .inl (xorHalf a b)

/-- The half-coordinate XOR agrees with numerical bitwise XOR. -/
theorem index_xor {n : ℕ} (a b : Index n) :
    index (xorIndex a b) = index a ^^^ index b := by
  have hlo (x : Half n) : x.val / 2^n = 0 := Nat.div_eq_of_lt x.isLt
  have hmod (x : Half n) : x.val % 2^n = x.val := Nat.mod_eq_of_lt x.isLt
  have hhi (x : Half n) : (2^n + x.val) / 2^n = 1 := by
    have hp : 0 < 2^n := by positivity
    rw [Nat.add_comm, Nat.add_div_right _ hp, hlo]
  have hhimod (x : Half n) : (2^n + x.val) % 2^n = x.val := by
    rw [Nat.add_mod, Nat.mod_self, zero_add, hmod, hmod]
  cases a <;> cases b <;> rename_i a b
  · rfl
  · have he := Nat.mod_add_div (index (.inl a : Index n) ^^^ index (.inr b)) (2^n)
    simp only [index, Nat.xor_mod_two_pow, Nat.xor_div_two_pow, hlo, hmod, hhi, hhimod] at he
    change 2^n + (a.val ^^^ b.val) = a.val ^^^ (2^n + b.val)
    simpa [Nat.add_comm] using he
  · have he := Nat.mod_add_div (index (.inr a : Index n) ^^^ index (.inl b)) (2^n)
    simp only [index, Nat.xor_mod_two_pow, Nat.xor_div_two_pow, hlo, hmod, hhi, hhimod] at he
    change 2^n + (a.val ^^^ b.val) = (2^n + a.val) ^^^ b.val
    simpa [Nat.add_comm] using he
  · have he := Nat.mod_add_div (index (.inr a : Index n) ^^^ index (.inr b)) (2^n)
    simp only [index, Nat.xor_mod_two_pow, Nat.xor_div_two_pow, hhi, hhimod] at he
    change a.val ^^^ b.val = (2^n + a.val) ^^^ (2^n + b.val)
    simpa using he

/-- Actual matrix of left multiplication by one signed basis vector. -/
def leftBasis {n : ℕ} (a : Index n) : Matrix (Index n) (Index n) ℚ :=
  fun r p => if index r = index a ^^^ index p then sign (n+1) (index a) (index p) else 0

/-- Actual left multiplication by the sum of a lower and an upper basis vector. -/
def leftSum {n : ℕ} (i j : Half n) : Matrix (Index n) (Index n) ℚ :=
  leftBasis (.inl i) + leftBasis (.inr j)

/-- In each paired block the low-column index is p, and the upper-column
index is p XOR i XOR j. -/
def colPerm {n : ℕ} (i j : Half n) : Index n ≃ Index n :=
  Equiv.sumCongr (Equiv.refl _) ((xorPerm i).trans (xorPerm j))

/-- The two row indices of the paired block are p XOR i and p XOR j. -/
def rowPerm {n : ℕ} (i j : Half n) : Index n ≃ Index n :=
  Equiv.sumCongr (xorPerm i) (xorPerm j)

/-- The four nonzero entries in each paired block. -/
def pivot {n : ℕ} (i : Half n) (p : Half n) : ℚ :=
  sign (n+1) (index (.inl i)) (index (.inl p))

def upperRight {n : ℕ} (i j p : Half n) : ℚ :=
  sign (n+1) (index (.inr j)) (index (.inr (xorHalf j (xorHalf i p))))

def lowerLeft {n : ℕ} (j p : Half n) : ℚ :=
  sign (n+1) (index (.inr j)) (index (.inl p))

def lowerRight {n : ℕ} (i j p : Half n) : ℚ :=
  sign (n+1) (index (.inl i)) (index (.inr (xorHalf j (xorHalf i p))))

/-- The actual signed basis matrix becomes paired diagonal blocks after
permuting rows and columns. -/
theorem leftSum_submatrix {n : ℕ} (i j : Half n) :
    (leftSum i j).submatrix (rowPerm i j) (colPerm i j) =
      pairedMatrix (pivot i) (upperRight i j) (lowerLeft j) (lowerRight i j) := by
  ext r p
  cases r <;> cases p <;> rename_i r p
  all_goals
    have hh : xorHalf i (xorHalf j (xorHalf i p)) = xorHalf j p := by
      rw [← xorHalf_assoc i j, xorHalf_comm i j, xorHalf_assoc, xorHalf_cancel]
    have hi : xorHalf i r = xorHalf i p ↔ r = p := (xorPerm i).injective.eq_iff
    have hj : xorHalf j r = xorHalf j p ↔ r = p := (xorPerm j).injective.eq_iff
    simp only [Matrix.submatrix_apply, leftSum, Matrix.add_apply, leftBasis,
      ← index_xor, index_injective.eq_iff]
    simp [rowPerm, colPerm, xorPerm, xorIndex, pairedMatrix,
      diagonal_apply, pivot, upperRight, lowerLeft, lowerRight, xorHalf_cancel, hh, hi, hj]
    split <;> simp_all

/-- The rank of a cross-half left multiplication matrix is the number of
paired blocks plus the number with nonzero determinant. -/
theorem leftSum_rank {n : ℕ} (i j : Half n) :
    (leftSum i j).rank =
      2^n + (Finset.univ.filter fun p : Half n =>
        pivot i p * lowerRight i j p ≠ upperRight i j p * lowerLeft j p).card := by
  rw [← Matrix.rank_submatrix _ (rowPerm i j) (colPerm i j), leftSum_submatrix,
    rank_pairedMatrix]
  · simp
  · intro p
    exact sign_ne_zero _ _ _

end D5.S3.Algebra.CayleyDicksonCrossHalfRank
