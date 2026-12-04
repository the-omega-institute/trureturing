/- GID: D5/S3/LinearAlgebra/Matrix/ToeplitzRankTwo
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/ToeplitzRankTwo
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every rank-two complex three-by-three matrix is a product of three ordinary Toeplitz matrices. -/

import D5.S3.Quantum.Matrix.Toeplitz.FactorizationRefutation
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Three Toeplitz factors for complex matrices of size three and rank two -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open D5.S3.Quantum.Matrix.Toeplitz.FactorizationRefutation (IsOrdinaryToeplitz)

namespace D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

private def HasThreeFactors (A : Mat3) : Prop :=
  ∃ L V R : Mat3,
    IsOrdinaryToeplitz L ∧ IsOrdinaryToeplitz V ∧ IsOrdinaryToeplitz R ∧ A = L * V * R

private theorem toeplitz_iff (T : Mat3) :
    IsOrdinaryToeplitz T ↔
      T 0 0 = T 1 1 ∧ T 0 1 = T 1 2 ∧ T 1 0 = T 2 1 ∧ T 1 1 = T 2 2 := by
  constructor
  · intro h
    exact ⟨h 0 0 (by decide) (by decide), h 0 1 (by decide) (by decide),
      h 1 0 (by decide) (by decide), h 1 1 (by decide) (by decide)⟩
  · rintro ⟨h00, h01, h10, h11⟩ i j hi hj
    fin_cases i <;> fin_cases j
    all_goals first | exact h00 | exact h01 | exact h10 | exact h11 | simp at hi hj

namespace RowSpace

open Module Submodule

private def rowSpace (A : Mat3) : Submodule ℂ (Fin 3 → ℂ) :=
  Submodule.span ℂ (Set.range A.row)

private def rowInSpace (A : Mat3) (i : Fin 3) : rowSpace A :=
  ⟨A.row i, subset_span ⟨i, rfl⟩⟩

private def rowCoordinate (A : Mat3) (j : Fin 3) : rowSpace A →ₗ[ℂ] ℂ :=
  (LinearMap.proj j).comp (rowSpace A).subtype

private theorem coordinate_ker_ne_top (A : Mat3) (j : Fin 3) (hj : A.col j ≠ 0) :
    LinearMap.ker (rowCoordinate A j) ≠ ⊤ := by
  intro h
  apply hj
  funext i
  have hi : rowInSpace A i ∈ LinearMap.ker (rowCoordinate A j) := by rw [h]; trivial
  exact LinearMap.mem_ker.mp hi

private theorem line_ne_top {A : Mat3} (hdim : finrank ℂ (rowSpace A) = 2)
    (x : rowSpace A) (hx : x ≠ 0) : ℂ ∙ x ≠ ⊤ := by
  intro h
  have hline := finrank_span_singleton (K := ℂ) hx
  rw [h, finrank_top, hdim] at hline
  contradiction

/-- Choose a basis `r, s` of the actual row space with `s 2 = r 0`. The second
coefficient of the first row and the first coefficient of the last row are nonzero. -/
private theorem exists_matched_row_basis (A : Mat3) (hRank : A.rank = 2)
    (hRowFirst : A.row 0 ≠ 0) (hRowLast : A.row 2 ≠ 0)
    (hColFirst : A.col 0 ≠ 0) (hColLast : A.col 2 ≠ 0) :
    ∃ b : Basis (Fin 2) ℂ (rowSpace A),
      (b 1).val 2 = (b 0).val 0 ∧
      b.repr (rowInSpace A 0) 1 ≠ 0 ∧ b.repr (rowInSpace A 2) 0 ≠ 0 := by
  classical
  have hdim : finrank ℂ (rowSpace A) = 2 := A.rank_eq_finrank_span_row ▸ hRank
  let first := rowInSpace A 0
  let last := rowInSpace A 2
  have hfirst : first ≠ 0 := fun h => hRowFirst (congrArg Subtype.val h)
  have hlast : last ≠ 0 := fun h => hRowLast (congrArg Subtype.val h)
  let rForbidden : Fin 2 → Submodule ℂ (rowSpace A) :=
    ![ℂ ∙ first, LinearMap.ker (rowCoordinate A 0)]
  obtain ⟨r, hr⟩ := Submodule.exists_forall_notMem_of_forall_ne_top rForbidden (by
    intro i
    fin_cases i
    · exact line_ne_top hdim first hfirst
    · exact coordinate_ker_ne_top A 0 hColFirst)
  have hrFirst : r ∉ ℂ ∙ first := hr 0
  have hrCoord : r.val 0 ≠ 0 := fun h => hr 1 (LinearMap.mem_ker.mpr h)
  have hr0 : r ≠ 0 := fun h => hrFirst (h ▸ (ℂ ∙ first).zero_mem)
  let sForbidden : Fin 3 → Submodule ℂ (rowSpace A) :=
    ![ℂ ∙ last, ℂ ∙ r, LinearMap.ker (rowCoordinate A 2)]
  obtain ⟨t, ht⟩ := Submodule.exists_forall_notMem_of_forall_ne_top sForbidden (by
    intro i
    fin_cases i
    · exact line_ne_top hdim last hlast
    · exact line_ne_top hdim r hr0
    · exact coordinate_ker_ne_top A 2 hColLast)
  have htCoord : t.val 2 ≠ 0 := fun h => ht 2 (LinearMap.mem_ker.mpr h)
  let scale := r.val 0 / t.val 2
  have hscale : scale ≠ 0 := div_ne_zero hrCoord htCoord
  let s := scale • t
  have hsLast : s ∉ ℂ ∙ last := fun h => ht 0 (((ℂ ∙ last).smul_mem_iff hscale).mp h)
  have hsR : s ∉ ℂ ∙ r := fun h => ht 1 (((ℂ ∙ r).smul_mem_iff hscale).mp h)
  have hmatch : s.val 2 = r.val 0 := by
    change r.val 0 / t.val 2 * t.val 2 = r.val 0
    exact div_mul_cancel₀ _ htCoord
  have hind : LinearIndependent ℂ ![r, s] :=
    (LinearIndependent.pair_iff' hr0).mpr fun a h =>
      hsR (mem_span_singleton.mpr ⟨a, h⟩)
  let b := basisOfLinearIndependentOfCardEqFinrank hind (by rw [hdim, Fintype.card_fin])
  have hb : ⇑b = ![r, s] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hb0 : b 0 = r := congrFun hb 0
  have hb1 : b 1 = s := congrFun hb 1
  refine ⟨b, by rw [hb1, hb0, hmatch], ?_, ?_⟩
  · intro hc
    have hrow := b.sum_repr first
    rw [Fin.sum_univ_two, hb0, hb1, hc, zero_smul, add_zero] at hrow
    have hcoeff : b.repr first 0 ≠ 0 := by
      intro h
      apply hfirst
      simpa [h] using hrow.symm
    apply hrFirst
    apply ((ℂ ∙ first).smul_mem_iff hcoeff).mp
    rw [hrow]
    exact mem_span_singleton_self first
  · intro hg
    have hrow := b.sum_repr last
    rw [Fin.sum_univ_two, hb0, hb1, hg, zero_smul, zero_add] at hrow
    have hcoeff : b.repr last 1 ≠ 0 := by
      intro h
      apply hlast
      simpa [h] using hrow.symm
    apply hsLast
    apply ((ℂ ∙ last).smul_mem_iff hcoeff).mp
    rw [hrow]
    exact mem_span_singleton_self last

/-- The rows of `A` are `a i • r + c i • s`. -/
private def leftFactor (a c : Fin 3 → ℂ) : Mat3 :=
  !![a 2,               a 1,               a 0;
     c 1 * a 2 / c 0,   a 2,               a 1;
     c 2 * a 2 / c 0,   c 1 * a 2 / c 0,   a 2]

private def middleFactor (a c : Fin 3 → ℂ) : Mat3 :=
  !![0, 0, c 0 / a 2;
     0, 0, 0;
     1, 0, 0]

/-- Use the matching coordinate `s 2 = r 0` in the bottom-right entry. -/
private def rightFactor (r s : Fin 3 → ℂ) : Mat3 :=
  !![r 0, r 1, r 2;
     s 1, r 0, r 1;
     s 0, s 1, r 0]

private theorem literal_toeplitz (d l₁ l₂ u₁ u₂ : ℂ) :
    IsOrdinaryToeplitz !![d, u₁, u₂; l₁, d, u₁; l₂, l₁, d] := by
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | simp at hi hj

private theorem leftFactor_toeplitz (a c : Fin 3 → ℂ) : IsOrdinaryToeplitz (leftFactor a c) :=
  literal_toeplitz _ _ _ _ _

private theorem middleFactor_toeplitz (a c : Fin 3 → ℂ) : IsOrdinaryToeplitz (middleFactor a c) :=
  literal_toeplitz _ _ _ _ _

private theorem rightFactor_toeplitz (r s : Fin 3 → ℂ) : IsOrdinaryToeplitz (rightFactor r s) :=
  literal_toeplitz _ _ _ _ _

private theorem mul_leftFactor_middleFactor (a c : Fin 3 → ℂ) (hc : c 0 ≠ 0) (ha : a 2 ≠ 0) :
    leftFactor a c * middleFactor a c = !![a 0, 0, c 0; a 1, 0, c 1; a 2, 0, c 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftFactor, middleFactor, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp [hc, ha]

/-- Recover `A` entry by entry from the two chosen rows and their coefficients. -/
private theorem factorization_of_row_coordinates (A : Mat3) (r s a c : Fin 3 → ℂ)
    (hmatch : s 2 = r 0) (hc : c 0 ≠ 0) (ha : a 2 ≠ 0)
    (hrows : ∀ i j, A i j = a i * r j + c i * s j) :
    A = leftFactor a c * middleFactor a c * rightFactor r s := by
  rw [mul_leftFactor_middleFactor a c hc ha]
  ext i j
  rw [hrows]
  fin_cases i <;> fin_cases j <;>
    simp [rightFactor, Matrix.mul_apply, Fin.sum_univ_succ, hmatch]

/-- The rank-two branch with all four outer rows and columns nonzero. -/
private theorem factor_of_nonzero_outer_rows_and_cols (A : Mat3) (hRank : A.rank = 2)
    (hRowFirst : A.row 0 ≠ 0) (hRowLast : A.row 2 ≠ 0)
    (hColFirst : A.col 0 ≠ 0) (hColLast : A.col 2 ≠ 0) :
    HasThreeFactors A := by
  obtain ⟨b, hmatch, hc, ha⟩ :=
    exists_matched_row_basis A hRank hRowFirst hRowLast hColFirst hColLast
  let r := (b 0).val
  let s := (b 1).val
  let a (i : Fin 3) := b.repr (rowInSpace A i) 0
  let c (i : Fin 3) := b.repr (rowInSpace A i) 1
  have hrows (i j : Fin 3) : A i j = a i * r j + c i * s j := by
    have hi := b.sum_repr (rowInSpace A i)
    rw [Fin.sum_univ_two] at hi
    exact (congrArg (fun x : rowSpace A => x.val j) hi).symm
  exact ⟨leftFactor a c, middleFactor a c, rightFactor r s,
    leftFactor_toeplitz a c, middleFactor_toeplitz a c, rightFactor_toeplitz r s,
    factorization_of_row_coordinates A r s a c hmatch hc ha hrows⟩

end RowSpace

namespace ZeroFirstRow

open Polynomial

/-- Right multiplication by this cyclic shift sends a row `(d,e,f)` to `(f,d,e)`. -/
private def cycle : Mat3 := !![0,1,0; 0,0,1; 1,0,0]

/-- The lower shift inserts a zero first row when multiplying from the left. -/
private def shift : Mat3 := !![0,0,0; 1,0,0; 0,1,0]

/-- The left factor `S + q S²`. -/
private def leftFactor (q : ℂ) : Mat3 := shift + q • (shift ^ 2)

private theorem leftFactor_entries (q : ℂ) :
    leftFactor q = !![0,0,0; 1,0,0; q,1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftFactor, shift, pow_two]

/-- The first-row convention for a three-by-three circulant. -/
private def circulant (r : Fin 3 → ℂ) : Mat3 := Matrix.circulant ![r 0,r 2,r 1]

private theorem circulant_entries (r : Fin 3 → ℂ) :
    circulant r = !![r 0,r 1,r 2; r 2,r 0,r 1; r 1,r 2,r 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The first row of the circulant used for the parameter `q`. -/
private def pivotRow (A : Mat3) (q : ℂ) : Fin 3 → ℂ :=
  fun j => A 2 j - q * A 1 j - (A 1 ᵥ* cycle) j

/-- The circulant used to reduce the last two rows. -/
private def pivot (A : Mat3) (q : ℂ) : Mat3 := circulant (pivotRow A q)

private theorem row_cycle (r : Fin 3 → ℂ) :
    r ᵥ* cycle = ![r 2, r 0, r 1] := by
  funext j
  fin_cases j <;> simp [cycle, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- The determinant of the first-row circulant is the sum of cubes minus the triple product. -/
private theorem det_circulant (r : Fin 3 → ℂ) :
    (circulant r).det = r 0 ^ 3 + r 1 ^ 3 + r 2 ^ 3 - 3 * r 0 * r 1 * r 2 := by
  rw [circulant_entries, Matrix.det_fin_three]
  simp
  ring

/-- A normalized generator of a Fourier line for the right kernel. -/
private def fourier (w : ℂ) : Fin 3 → ℂ := ![1,w,w ^ 2]

private theorem cycle_mul_fourier {w : ℂ} (hw : w ^ 3 = 1) :
    cycle *ᵥ fourier w = w • fourier w := by
  funext j
  fin_cases j <;> simp [cycle, fourier, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring
  · linear_combination -hw

private theorem fourier_ne_zero (w : ℂ) : fourier w ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [fourier] at h0

private def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))

private theorem omega_primitive : IsPrimitiveRoot omega3 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)

private theorem omega_cube : omega3 ^ 3 = 1 := omega_primitive.pow_eq_one

private theorem omega_sum : omega3 + omega3 ^ 2 = -1 := by
  have hn : omega3 ≠ 1 := by
    intro h
    have hd : 3 ∣ 1 := omega_primitive.dvd_of_pow_eq_one 1 (by simp [h])
    norm_num at hd
  have hp : (omega3 - 1) * (omega3 + omega3 ^ 2 + 1) = 0 := by
    linear_combination omega_cube
  have hs := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hn)
  linear_combination hs

private theorem det_circulant_fourier (r : Fin 3 → ℂ) :
    (circulant r).det =
      (r ⬝ᵥ fourier 1) * (r ⬝ᵥ fourier omega3) * (r ⬝ᵥ fourier (omega3 ^ 2)) := by
  have hp : (omega3 ^ 2) ^ 2 = omega3 := by linear_combination omega3 * omega_cube
  rw [det_circulant]
  simp [dotProduct, Fin.sum_univ_three, fourier, hp]
  rw [mul_assoc (r 0 + r 1 + r 2)]
  have h :
      (r 0 + r 1 * omega3 + r 2 * omega3 ^ 2) *
          (r 0 + r 1 * omega3 ^ 2 + r 2 * omega3) =
        r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 +
          (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * (omega3 + omega3 ^ 2) := by
    linear_combination (r 1 ^ 2 + r 2 ^ 2 + r 1 * r 2 * omega3) * omega_cube
  rw [h, omega_sum]
  ring

private theorem pivot_eigenvalue (A : Mat3) (q : ℂ) {w : ℂ} (hw : w ^ 3 = 1) :
    pivotRow A q ⬝ᵥ fourier w =
      A 2 ⬝ᵥ fourier w - (q + w) * (A 1 ⬝ᵥ fourier w) := by
  have hcycle : (A 1 ᵥ* cycle) ⬝ᵥ fourier w = w * (A 1 ⬝ᵥ fourier w) := by
    rw [← dotProduct_mulVec, cycle_mul_fourier hw, dotProduct_smul, smul_eq_mul, mul_comm]
  change (A 2 - q • A 1 - A 1 ᵥ* cycle) ⬝ᵥ fourier w = _
  rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, hcycle, smul_eq_mul]
  ring

private def affine (A : Mat3) (w : ℂ) : ℂ[X] :=
  C (A 2 ⬝ᵥ fourier w) - (X + C w) * C (A 1 ⬝ᵥ fourier w)

private theorem eval_affine (A : Mat3) (q w : ℂ) :
    (affine A w).eval q = A 2 ⬝ᵥ fourier w - (q + w) * (A 1 ⬝ᵥ fourier w) := by
  simp [affine]

private theorem degree_affine (A : Mat3) (w : ℂ) : (affine A w).natDegree ≤ 1 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · apply natDegree_mul_le.trans
    simp

private theorem affine_ne_zero (A : Mat3) (hrow : ∀ j, A 0 j = 0) {w : ℂ}
    (h : A *ᵥ fourier w ≠ 0) : affine A w ≠ 0 := by
  intro hz
  have ev (q : ℂ) : (affine A w).eval q = 0 := by simp [hz]
  have h0 := ev 0
  have h1 := ev 1
  simp only [eval_affine] at h0 h1
  have hr : A 1 ⬝ᵥ fourier w = 0 := by linear_combination h0 - h1
  have hs : A 2 ⬝ᵥ fourier w = 0 := by simpa [hr] using h0
  apply h
  funext j
  fin_cases j <;> first | exact hr | exact hs | simp [Matrix.mulVec, dotProduct, hrow]

private theorem exists_eval_ne_zero (p : ℂ[X]) (hp : p ≠ 0)
    (hd : p.natDegree ≤ 3) : ∃ q : Fin 4, p.eval (q.val : ℂ) ≠ 0 := by
  classical
  by_contra! hz
  let Q : Finset ℂ := {0, 1, 2, 3}
  have hQ : Q.card = 4 := by
    simp [Q, Finset.card_insert_of_notMem, show (0 : ℂ) ≠ 2 by norm_num,
      show (0 : ℂ) ≠ 3 by norm_num, show (1 : ℂ) ≠ 2 by norm_num,
      show (1 : ℂ) ≠ 3 by norm_num]
  have hsub : Q.val ⊆ p.roots := by
    intro x hx
    change x ∈ Q at hx
    rw [mem_roots hp, IsRoot.def]
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simpa using hz 0
    · simpa using hz 1
    · simpa using hz 2
    · simpa using hz 3
  have hcard := (card_le_degree_of_subset_roots hsub).trans hd
  rw [hQ] at hcard
  omega

private theorem exists_pivot_of_no_fourier_kernel (A : Mat3) (hrow : ∀ j, A 0 j = 0)
    (h : ∀ w : ℂ, w ^ 3 = 1 → A *ᵥ fourier w ≠ 0) :
    ∃ q : Fin 4, (pivot A (q.val : ℂ)).det ≠ 0 := by
  have hw2 : (omega3 ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, omega_cube, one_pow]
  let p := affine A 1 * affine A omega3 * affine A (omega3 ^ 2)
  have h1 := affine_ne_zero A hrow (h 1 (by simp))
  have h2 := affine_ne_zero A hrow (h omega3 omega_cube)
  have h3 := affine_ne_zero A hrow (h (omega3 ^ 2) hw2)
  have hd : p.natDegree ≤ 3 := by
    dsimp [p]
    rw [natDegree_mul (mul_ne_zero h1 h2) h3, natDegree_mul h1 h2]
    have ha := degree_affine A 1
    have hb := degree_affine A omega3
    have hc := degree_affine A (omega3 ^ 2)
    omega
  obtain ⟨q, hq⟩ := exists_eval_ne_zero p (mul_ne_zero (mul_ne_zero h1 h2) h3) hd
  refine ⟨q, ?_⟩
  simpa only [p, eval_mul, eval_affine, pivot, det_circulant_fourier,
    pivot_eigenvalue A _ (one_pow 3), pivot_eigenvalue A _ omega_cube,
    pivot_eigenvalue A _ hw2] using hq

private theorem commute_cycle (r : Fin 3 → ℂ) :
    circulant r * cycle = cycle * circulant r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circulant_entries, cycle, Matrix.mul_apply, Fin.sum_univ_three]

private theorem inv_commute_cycle (H : Mat3) (hH : IsUnit H.det)
    (comm : H * cycle = cycle * H) : cycle * H⁻¹ = H⁻¹ * cycle := by
  calc
    cycle * H⁻¹ = H⁻¹ * (H * (cycle * H⁻¹)) := (H.nonsing_inv_mul_cancel_left _ hH).symm
    _ = H⁻¹ * cycle := by
      rw [← Matrix.mul_assoc H cycle, comm, Matrix.mul_assoc cycle H,
        H.mul_nonsing_inv hH, Matrix.mul_one]

/-- The middle factor uses the first reduced row and the first entry of the second reduced row. -/
private def middleFactor (A : Mat3) (q : ℂ) : Mat3 :=
  let u := A 1 ᵥ* (pivot A q)⁻¹
  let v := (fun j => A 2 j - q * A 1 j) ᵥ* (pivot A q)⁻¹
  !![u 0,u 1,u 2; v 0,u 0,u 1; 0,v 0,u 0]

private theorem left_toeplitz (q : ℂ) : IsOrdinaryToeplitz (leftFactor q) := by
  rw [leftFactor_entries, toeplitz_iff]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem middle_toeplitz (A : Mat3) (q : ℂ) :
    IsOrdinaryToeplitz (middleFactor A q) := by
  rw [toeplitz_iff]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem pivot_toeplitz (A : Mat3) (q : ℂ) : IsOrdinaryToeplitz (pivot A q) := by
  rw [pivot, circulant_entries, toeplitz_iff]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Recovery with the original lower shift, using inverses only for the circulant. -/
private theorem recover (A : Mat3) (q : ℂ) (hrow : ∀ j, A 0 j = 0) (h : (pivot A q).det ≠ 0) :
    IsOrdinaryToeplitz (leftFactor q) ∧ IsOrdinaryToeplitz (middleFactor A q) ∧
      IsOrdinaryToeplitz (pivot A q) ∧ A = leftFactor q * middleFactor A q * pivot A q := by
  refine ⟨left_toeplitz q, middle_toeplitz A q, pivot_toeplitz A q, ?_⟩
  let H := pivot A q
  let u := A 1 ᵥ* H⁻¹
  let v := (fun j => A 2 j - q * A 1 j) ᵥ* H⁻¹
  have hH : IsUnit H.det := isUnit_iff_ne_zero.mpr h
  have comm := inv_commute_cycle H hH (commute_cycle (pivotRow A q))
  have hdelta : pivotRow A q ᵥ* H⁻¹ = (1 : Mat3) 0 := by
    have hfirst : H 0 = pivotRow A q := by
      dsimp only [H, pivot]
      rw [circulant_entries]
      funext j
      fin_cases j <;> rfl
    rw [← hfirst]
    exact congrArg (fun K : Mat3 => K 0) (H.mul_nonsing_inv hH)
  have hv : v = fun j => (u ᵥ* cycle) j + (1 : Mat3) 0 j := by
    funext j
    have hd := congrFun hdelta j
    have hcomm : (A 1 ᵥ* cycle) ᵥ* H⁻¹ = u ᵥ* cycle := by
      rw [vecMul_vecMul, comm, ← vecMul_vecMul]
    rw [← congrFun hcomm j, ← hd]
    simp [v, pivotRow, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    ring
  have hv1 : v 1 = u 0 := by
    simpa [row_cycle, Matrix.one_apply] using congrFun hv 1
  have hv2 : v 2 = u 1 := by
    simpa [row_cycle, Matrix.one_apply] using congrFun hv 2
  have h2 (j : Fin 3) : (A * H⁻¹) 2 j = q * u j + v j := by
    simp [u, v, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    ring
  have hmul : A * H⁻¹ = leftFactor q * middleFactor A q := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      conv_rhs => rw [leftFactor_entries]; simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, hrow]
    · simp [Matrix.mul_apply, hrow]
    · simp [Matrix.mul_apply, hrow]
    · rfl
    · rfl
    · rfl
    · change (A * H⁻¹) 2 0 = q * u 0 + v 0
      exact h2 0
    · change (A * H⁻¹) 2 1 = q * u 1 + u 0
      rw [h2, hv1]
    · change (A * H⁻¹) 2 2 = q * u 2 + u 1
      rw [h2, hv2]
  calc
    A = A * H⁻¹ * H := (H.nonsing_inv_mul_cancel_right A hH).symm
    _ = leftFactor q * middleFactor A q * H := by rw [hmul]

/-- The geometric diagonal with ratio two. -/
private def D : Mat3 := Matrix.diagonal ![1,2,4]

/-- The inverse of the geometric diagonal. -/
private def Dinv : Mat3 := Matrix.diagonal ![1, 1/2, 1/4]

private theorem Dinv_mul_D : Dinv * D = 1 := by
  rw [Dinv, D, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply, Matrix.one_apply]

/-- Conjugation by the geometric diagonal multiplies each ordinary diagonal by a constant. -/
private def conjugate (A : Mat3) : Mat3 := D * A * Dinv

/-- Conjugation back to the original coordinates. -/
private def unconjugate (A : Mat3) : Mat3 := Dinv * A * D

private theorem unconjugate_mul (A B : Mat3) :
    unconjugate (A * B) = unconjugate A * unconjugate B := by
  unfold unconjugate
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D Dinv]
  have h : D * Dinv = 1 := by
    rw [D, Dinv, Matrix.diagonal_mul_diagonal, ← Dinv_mul_D, D, Dinv,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [h, Matrix.one_mul]

private theorem unconjugate_conjugate (A : Mat3) : unconjugate (conjugate A) = A := by
  unfold unconjugate conjugate
  rw [← Matrix.mul_assoc Dinv, ← Matrix.mul_assoc Dinv D A, Dinv_mul_D,
    Matrix.one_mul, Matrix.mul_assoc A, Dinv_mul_D, Matrix.mul_one]

private theorem unconjugate_toeplitz (A : Mat3) (h : IsOrdinaryToeplitz A) :
    IsOrdinaryToeplitz (unconjugate A) := by
  rw [toeplitz_iff] at h ⊢
  rcases h with ⟨h00, h01, h10, h11⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [unconjugate, D, Dinv, h00, h01, h10, h11] <;> ring

private theorem conjugate_zero_row (A : Mat3) (hrow : ∀ j, A 0 j = 0) :
    ∀ j, conjugate A 0 j = 0 := by
  intro j
  simp [conjugate, D, Dinv, hrow]

private theorem conjugate_avoids_fourier (A : Mat3) (hrank : A.rank = 2) {w : ℂ}
    (hw : w ^ 3 = 1) (h : A *ᵥ fourier w = 0) :
    ∀ z : ℂ, z ^ 3 = 1 → conjugate A *ᵥ fourier z ≠ 0 := by
  intro z hz hzker
  let K := A.mulVecLin.ker
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℂ K = Module.finrank ℂ (Fin 3 → ℂ) at hdim
  rw [hrank, Module.finrank_pi, Fintype.card_fin] at hdim
  have hk : Module.finrank ℂ K = 1 := by omega
  let x : K := ⟨fourier w, h⟩
  have hx : x ≠ 0 := by
    intro hx0
    exact fourier_ne_zero w (congrArg Subtype.val hx0)
  have hyker : A *ᵥ (Dinv *ᵥ fourier z) = 0 := by
    have hzker' := congrArg (fun v => Dinv *ᵥ v) hzker
    simpa only [conjugate, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Dinv_mul_D,
      Matrix.one_mul, Matrix.mulVec_zero] using hzker'
  let y : K := ⟨Dinv *ᵥ fourier z, hyker⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' x hx).mp hk y
  have hc0 : c = 1 := by
    have hh := congrArg (fun a : K => a.val 0) hc
    simpa [x, y, Dinv, fourier, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hh
  have hmid : w = (1/2 : ℂ) * z := by
    have hh := congrArg (fun a : K => a.val 1) hc
    simpa [x, y, Dinv, hc0, fourier, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hh
  rw [hmid, mul_pow, hz] at hw
  norm_num at hw

/-- One of the original and conjugated matrices has a nonsingular pivot among the four values. -/
private theorem exists_pivot (A : Mat3) (hrow : ∀ j, A 0 j = 0) (hrank : A.rank = 2) :
    (∃ q : Fin 4, (pivot A (q.val : ℂ)).det ≠ 0) ∨
      (∃ q : Fin 4, (pivot (conjugate A) (q.val : ℂ)).det ≠ 0) := by
  by_cases h : ∃ w : ℂ, w ^ 3 = 1 ∧ A *ᵥ fourier w = 0
  · obtain ⟨w, hw, hker⟩ := h
    exact Or.inr (exists_pivot_of_no_fourier_kernel _ (conjugate_zero_row A hrow)
      (conjugate_avoids_fourier A hrank hw hker))
  · exact Or.inl (exists_pivot_of_no_fourier_kernel A hrow
      (fun w hw hker => h ⟨w, hw, hker⟩))

/-- Factor a zero-first-row matrix in the original or in the geometrically scaled coordinates. -/
private theorem factor_of_zero_first_row (A : Mat3) (hrow : ∀ j, A 0 j = 0)
    (hrank : A.rank = 2) : HasThreeFactors A := by
  rcases exists_pivot A hrow hrank with ⟨q, hq⟩ | ⟨q, hq⟩
  · let c : ℂ := q.val
    obtain ⟨hL, hT, hH, hA⟩ := recover A c hrow hq
    exact ⟨leftFactor c, middleFactor A c, pivot A c, hL, hT, hH, hA⟩
  · let c : ℂ := q.val
    let B := conjugate A
    obtain ⟨hL, hT, hH, hB⟩ := recover B c (conjugate_zero_row A hrow) hq
    refine ⟨unconjugate (leftFactor c), unconjugate (middleFactor B c),
      unconjugate (pivot B c), unconjugate_toeplitz _ hL, unconjugate_toeplitz _ hT,
      unconjugate_toeplitz _ hH, ?_⟩
    rw [← unconjugate_mul, ← unconjugate_mul, ← hB]
    exact (unconjugate_conjugate A).symm

end ZeroFirstRow

private def reverseBoth (A : Mat3) : Mat3 :=
  A.submatrix Fin.revPerm Fin.revPerm

private theorem reverseBoth_reverseBoth (A : Mat3) : reverseBoth (reverseBoth A) = A := by
  ext i j
  change A (Fin.rev (Fin.rev i)) (Fin.rev (Fin.rev j)) = A i j
  rw [Fin.rev_rev, Fin.rev_rev]

private theorem reverseBoth_mul (A B : Mat3) :
    reverseBoth (A * B) = reverseBoth A * reverseBoth B :=
  (Matrix.submatrix_mul_equiv A B Fin.revPerm Fin.revPerm Fin.revPerm).symm

private theorem reverseBoth_toeplitz {A : Mat3} (hA : IsOrdinaryToeplitz A) :
    IsOrdinaryToeplitz (reverseBoth A) := by
  rw [toeplitz_iff] at hA ⊢
  exact ⟨hA.2.2.2.symm, hA.2.2.1.symm, hA.2.1.symm, hA.1.symm⟩

private theorem transpose_toeplitz {A : Mat3} (hA : IsOrdinaryToeplitz A) :
    IsOrdinaryToeplitz Aᵀ :=
  fun i j hi hj => hA j i hj hi

private theorem reverseBoth_factors {A : Mat3} (h : HasThreeFactors A) :
    HasThreeFactors (reverseBoth A) := by
  obtain ⟨L, V, R, hL, hV, hR, rfl⟩ := h
  exact ⟨reverseBoth L, reverseBoth V, reverseBoth R,
    reverseBoth_toeplitz hL, reverseBoth_toeplitz hV, reverseBoth_toeplitz hR,
    by rw [reverseBoth_mul, reverseBoth_mul]⟩

private theorem transpose_factors {A : Mat3} (h : HasThreeFactors A) :
    HasThreeFactors Aᵀ := by
  obtain ⟨L, V, R, hL, hV, hR, rfl⟩ := h
  exact ⟨Rᵀ, Vᵀ, Lᵀ, transpose_toeplitz hR, transpose_toeplitz hV, transpose_toeplitz hL,
    by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]⟩

private theorem factor_of_zero_last_row (A : Mat3) (hrow : A.row 2 = 0) (hrank : A.rank = 2) :
    HasThreeFactors A := by
  have hfirst (j : Fin 3) : reverseBoth A 0 j = 0 := congrFun hrow (Fin.rev j)
  have hrev : (reverseBoth A).rank = 2 :=
    (Matrix.rank_submatrix A Fin.revPerm Fin.revPerm).trans hrank
  simpa only [reverseBoth_reverseBoth] using
    reverseBoth_factors (ZeroFirstRow.factor_of_zero_first_row _ hfirst hrev)

/-- Every rank-two complex matrix of size three is a product of three ordinary Toeplitz matrices. -/
theorem exists_toeplitz_factorization (A : Matrix (Fin 3) (Fin 3) ℂ) (hRank : A.rank = 2) :
    ∃ L V R : Matrix (Fin 3) (Fin 3) ℂ,
      IsOrdinaryToeplitz L ∧ IsOrdinaryToeplitz V ∧ IsOrdinaryToeplitz R ∧ A = L * V * R := by
  by_cases h₀ : A.row 0 = 0
  · exact ZeroFirstRow.factor_of_zero_first_row A (congrFun h₀) hRank
  by_cases h₂ : A.row 2 = 0
  · exact factor_of_zero_last_row A h₂ hRank
  by_cases hc₀ : A.col 0 = 0
  · have hfirst (j : Fin 3) : Aᵀ 0 j = 0 := congrFun hc₀ j
    change HasThreeFactors A
    simpa only [Matrix.transpose_transpose] using
      transpose_factors (ZeroFirstRow.factor_of_zero_first_row Aᵀ hfirst
        (Matrix.rank_transpose A |>.trans hRank))
  by_cases hc₂ : A.col 2 = 0
  · have hlast : Aᵀ.row 2 = 0 := hc₂
    change HasThreeFactors A
    simpa only [Matrix.transpose_transpose] using
      transpose_factors (factor_of_zero_last_row Aᵀ hlast (Matrix.rank_transpose A |>.trans hRank))
  exact RowSpace.factor_of_nonzero_outer_rows_and_cols A hRank h₀ h₂ hc₀ hc₂

end D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo
