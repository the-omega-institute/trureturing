/- GID: D5/S3/Quantum/Semigroups/WuWeightedCubicForms
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuWeightedCubicForms
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted cubic trace forms and directional estimates for a cold CAR mode. -/

import D5.S3.Quantum.Semigroups.WuTwoModeCliffordPluecker
import Mathlib.Data.Matrix.Composition
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NoncommRing

/-!
# Weighted cubic forms for a cold CAR mode and a tracial spectator

Cold-first blocks give trace forms for the cubic mass, the spectator energy,
and the two directed CAR overlaps. The mass coefficients are parameters in
the directional estimates. Directional coefficients are real, with complex
matrix arguments.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace D5.S3.Quantum.Semigroups.WuUniformGibbsWeightedCubic

open WuCubicOperatorBridge (Mat Occupation)
open WuCubicThermalBasis (e)
open WuTwoModeCliffordPluecker (jump jump_right jump_left)
open D5.S3.Quantum.FiniteDimensional (qubitZ)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (pauliMatrix)
open private gamma from D5.S3.Quantum.Semigroups.WuRepeatedMiddleCubic

abbrev Q := Fin 2
abbrev Block := Matrix Q Q ℂ

/-- The cold index is the second component of a physical occupation. -/
def blocks : Mat ≃ₐ[ℂ] Matrix Q Q Block :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm Q Q)).trans
    (Matrix.compAlgEquiv Q Q ℂ ℂ).symm

def block (X : Mat) (i j : Q) : Block := blocks X i j

@[simp] theorem block_apply (X : Mat) (i j p q : Q) :
    block X i j p q = X (p, i) (q, j) := rfl

def hsSq (A : Block) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- On self-adjoint matrices the two crossing block norms agree.
The maximum gives a symmetric extension to arbitrary complex perturbations. -/
def weightedSq (t : ℝ) (Y : Mat) : ℝ :=
  t ^ 3 * hsSq (block Y 0 0) +
    t * max (hsSq (block Y 0 1)) (hsSq (block Y 1 0)) + hsSq (block Y 1 1)

private theorem hsSq_nonneg (A : Block) : 0 ≤ hsSq A := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weightedSq_nonneg {t : ℝ} (ht : 0 ≤ t) (Y : Mat) : 0 ≤ weightedSq t Y := by
  have hcross := (hsSq_nonneg (block Y 0 1)).trans
    (le_max_left (hsSq (block Y 0 1)) (hsSq (block Y 1 0)))
  exact add_nonneg (add_nonneg (mul_nonneg (pow_nonneg ht _) (hsSq_nonneg _))
    (mul_nonneg ht hcross)) (hsSq_nonneg _)

theorem weightedSq_of_isHermitian (t : ℝ) {Y : Mat} (hY : Y.IsHermitian) :
    weightedSq t Y =
      t ^ 3 * hsSq (block Y 0 0) + t * hsSq (block Y 0 1) + hsSq (block Y 1 1) := by
  have h (p q : Q) : Y (p, 1) (q, 0) = star (Y (q, 0) (p, 1)) :=
    (hY.apply (p, 1) (q, 0)).symm
  have hcross : hsSq (block Y 1 0) = hsSq (block Y 0 1) := by
    simp only [hsSq, block_apply, h, norm_star]
    exact Finset.sum_comm
  simp [weightedSq, hcross]

/-- The kernel of spectator occupation pinching in the physical coordinates. -/
def IsTransverse (Y : Mat) : Prop := ∀ (p i j : Q), Y (p, i) (p, j) = 0

/-- Each allowed complex entry contributes its two real squares. In particular
the transverse block 01 has two independent complex positions. The conjugate
block 10 has already been accounted for by `weightedSq_of_isHermitian`. -/
theorem transverse_block_hsSq {Y : Mat} (hY : IsTransverse Y) (i j : Q) :
    hsSq (block Y i j) =
      (Y (0, i) (1, j)).re ^ 2 + (Y (0, i) (1, j)).im ^ 2 +
      ((Y (1, i) (0, j)).re ^ 2 + (Y (1, i) (0, j)).im ^ 2) := by
  simp only [hsSq, Fin.sum_univ_two, block_apply, hY 0 i j, hY 1 i j,
    Complex.sq_norm, Complex.normSq_apply, Complex.zero_re, Complex.zero_im,
    zero_mul, zero_add, add_zero] <;> simp only [pow_two]

private theorem opNorm_sq_le_hsSq (A : Block) : ‖A‖ ^ 2 ≤ hsSq A := by
  let T : EuclideanSpace ℂ Q →L[ℂ] EuclideanSpace ℂ Q :=
    Matrix.toEuclideanCLM (n := Q) (𝕜 := ℂ) A
  have h : ‖A‖ ≤ Real.sqrt (hsSq A) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM A]
    change ‖T‖ ≤ _
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simp only [EuclideanSpace.norm_sq_eq (T x), mul_pow, Real.sq_sqrt (hsSq_nonneg A)]
    change (∑ i : Q, ‖WithLp.ofLp (T x) i‖ ^ 2) ≤ _
    simp only [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    calc
      _ ≤ ∑ i : Q, (∑ j : Q, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [EuclideanSpace.norm_sq_eq x]
        exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)).mpr
          (by simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => A i j * x j))).trans
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖x j‖))
      _ = _ := by rw [hsSq, Finset.sum_mul]
  simpa only [Real.sq_sqrt (hsSq_nonneg A)] using
    (sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mpr h

private def inclusion (i : Q) : Matrix Occupation Q ℂ :=
  fun o p => if o = (p, i) then 1 else 0

private theorem inclusion_isometry (i : Q) :
    (inclusion i)ᴴ * inclusion i = 1 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases p <;> fin_cases q <;> fin_cases i <;>
    norm_num [inclusion, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]

theorem norm_block_le (X : Mat) (i j : Q) : ‖block X i j‖ ≤ ‖X‖ := by
  have hnorm (k : Q) : ‖inclusion k‖ ≤ 1 := by
    have hk := Matrix.l2_opNorm_conjTranspose_mul_self (inclusion k)
    rw [inclusion_isometry, norm_one] at hk
    exact (sq_le_sq₀ (norm_nonneg (inclusion k)) zero_le_one).mp
      (by simpa only [pow_two, one_mul] using hk.symm.le)
  have hblock : block X i j = (inclusion i)ᴴ * X * inclusion j := by
    ext p q
    simp only [block_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      inclusion, Fintype.sum_prod_type, Prod.mk.injEq]
    fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two]
  rw [hblock]
  calc
    _ ≤ (‖(inclusion i)ᴴ‖ * ‖X‖) * ‖inclusion j‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1 * ‖X‖) * 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr <;> apply hnorm
    _ = _ := by ring

private theorem norm_entry_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ n := PiLp.single 2 j 1
  have hx : ‖x‖ = 1 := by simp [x]
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
  let y : EuclideanSpace ℂ n := T x
  have hy : ‖y‖ ≤ ‖A‖ := by
    simpa only [y, T, Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one] using T.le_opNorm x
  have hentry : y i = A i j := by
    change WithLp.ofLp (T x) i = _
    simp only [T, x, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single,
      Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← hentry]
  exact (PiLp.norm_apply_le y i).trans hy

private theorem trace_bound (A B C V W : Block) (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1) :
    |(A * B * V * C * W).trace.re| ≤ 2 * (‖A‖ * ‖B‖ * ‖C‖) := by
  let P := A * B * V * C * W
  have hp : ‖P‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := by
    calc
      ‖P‖ ≤ ‖A * B * V * C‖ * ‖W‖ := norm_mul_le _ _
      _ ≤ ‖A * B * V‖ * ‖C‖ * ‖W‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg W)
      _ ≤ ‖A * B‖ * ‖V‖ * ‖C‖ * ‖W‖ := by
        gcongr
        exact norm_mul_le _ _
      _ ≤ ‖A‖ * ‖B‖ * ‖V‖ * ‖C‖ * ‖W‖ := by
        gcongr
        exact norm_mul_le _ _
      _ ≤ ‖A‖ * ‖B‖ * 1 * ‖C‖ * 1 := by gcongr
      _ = _ := by ring
  calc
    |P.trace.re| ≤ ‖P.trace‖ := Complex.abs_re_le_norm _
    _ ≤ ‖P 0 0‖ + ‖P 1 1‖ := by rw [Matrix.trace_fin_two]; exact norm_add_le _ _
    _ ≤ ‖P‖ + ‖P‖ := add_le_add (norm_entry_le _ _ _) (norm_entry_le _ _ _)
    _ ≤ _ := by linarith

/-- Twice the exponent attached to a marked block. -/
def edgeWeight (i j : Q) : ℕ := if i = j then (if i = 0 then 3 else 0) else 1

def lowVisit (i : Q) : ℕ := if i = 0 then 1 else 0

/-- The three possible placements of two distinct marks in a closed cubic cycle. -/
theorem cubic_cycle_exponents (i j k : Q) :
    let m := 2 * (lowVisit i + lowVisit j + lowVisit k)
    edgeWeight i j + edgeWeight j k ≤ m ∧
    edgeWeight i j + edgeWeight k i ≤ m ∧
    edgeWeight j k + edgeWeight k i ≤ m := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem weighted_block_norm {t : ℝ} (ht : 0 ≤ t) (Y : Mat) (i j : Q) :
    Real.sqrt t ^ edgeWeight i j * ‖block Y i j‖ ≤ Real.sqrt (weightedSq t Y) := by
  have h00 : t ^ 3 * ‖block Y 0 0‖ ^ 2 ≤ t ^ 3 * hsSq (block Y 0 0) :=
    mul_le_mul_of_nonneg_left (opNorm_sq_le_hsSq _) (pow_nonneg ht _)
  have h01 : t * ‖block Y 0 1‖ ^ 2 ≤ t * max (hsSq (block Y 0 1)) (hsSq (block Y 1 0)) :=
    mul_le_mul_of_nonneg_left ((opNorm_sq_le_hsSq _).trans (le_max_left _ _)) ht
  have h10 : t * ‖block Y 1 0‖ ^ 2 ≤ t * max (hsSq (block Y 0 1)) (hsSq (block Y 1 0)) :=
    mul_le_mul_of_nonneg_left ((opNorm_sq_le_hsSq _).trans (le_max_right _ _)) ht
  have h11 := opNorm_sq_le_hsSq (block Y 1 1)
  have hn00 : 0 ≤ t ^ 3 * hsSq (block Y 0 0) := mul_nonneg (pow_nonneg ht _) (hsSq_nonneg _)
  have hn01 : 0 ≤ t * max (hsSq (block Y 0 1)) (hsSq (block Y 1 0)) :=
    mul_nonneg ht ((hsSq_nonneg _).trans (le_max_left _ _))
  have hn11 := hsSq_nonneg (block Y 1 1)
  apply (sq_le_sq₀ (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _))
    (Real.sqrt_nonneg _)).mp
  rw [mul_pow, ← pow_mul, Real.sq_sqrt (weightedSq_nonneg ht Y), weightedSq]
  have hp (n : ℕ) : Real.sqrt t ^ (n * 2) = t ^ n := by
    rw [Nat.mul_comm, pow_mul, Real.sq_sqrt ht]
  rw [hp]
  fin_cases i <;> fin_cases j <;> norm_num [edgeWeight] <;> linarith

/-- The sandwich power pays for two marked blocks, which may come from
different complex matrices. The exponents are measured in powers of √t. -/
theorem two_marked_block_product {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (Y Z : Mat) (i j k l : Q) {m : ℕ} (hm : edgeWeight i j + edgeWeight k l ≤ m) :
    Real.sqrt t ^ m * (‖block Y i j‖ * ‖block Z k l‖) ≤
      Real.sqrt (weightedSq t Y) * Real.sqrt (weightedSq t Z) := by
  have hroot := Real.sqrt_nonneg t
  have hroot1 : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
  calc
    _ ≤ Real.sqrt t ^ (edgeWeight i j + edgeWeight k l) *
        (‖block Y i j‖ * ‖block Z k l‖) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hroot hroot1 hm) (by positivity)
    _ = (Real.sqrt t ^ edgeWeight i j * ‖block Y i j‖) *
        (Real.sqrt t ^ edgeWeight k l * ‖block Z k l‖) := by rw [pow_add]; ring
    _ ≤ _ := by
      exact mul_le_mul (weighted_block_norm ht Y i j) (weighted_block_norm ht Z k l)
        (by positivity) (Real.sqrt_nonneg _)

private theorem sqrt_pow_even {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    Real.sqrt t ^ (2 * m) = t ^ m := by
  rw [pow_mul, Real.sq_sqrt ht]

abbrev Form := Mat → Mat → Mat → ℝ

def quadratic (F : Form) (X Y : Mat) : ℝ :=
  F X Y Y + F Y X Y + F Y Y X

private def ThreeBounds (F : Form) (X Y : Mat) (bnd : ℝ) : Prop :=
  |F X Y Y| ≤ bnd ∧ |F Y X Y| ≤ bnd ∧ |F Y Y X| ≤ bnd

private theorem ThreeBounds.quadratic_le {F : Form} {H Y : Mat} {d : ℝ}
    (h : ThreeBounds F H Y d) : |quadratic F H Y| ≤ 3 * d := by
  rcases h with ⟨h₁, h₂, h₃⟩
  unfold quadratic
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
    (le_of_eq (by ring)))

private def traceTerm (t : ℝ) (m : ℕ) (i j k l p q : Q) (V W : Block) : Form :=
  fun A B C => Real.sqrt t ^ m * (block A i j * block B k l * V * block C p q * W).trace.re

private theorem traceTerm_bounds {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ)
    (i j k l p q : Q) (V W : Block) (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (h₁₂ : edgeWeight i j + edgeWeight k l ≤ m)
    (h₁₃ : edgeWeight i j + edgeWeight p q ≤ m)
    (h₂₃ : edgeWeight k l + edgeWeight p q ≤ m) (H Y : Mat) :
    ThreeBounds (traceTerm t m i j k l p q V W) H Y (2 * (‖H‖ * weightedSq t Y)) := by
  have norm_prod (a b c : Block) :
      |Real.sqrt t ^ m * (a * b * V * c * W).trace.re| ≤
        2 * (Real.sqrt t ^ m * (‖a‖ * ‖b‖ * ‖c‖)) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
    calc
      _ ≤ Real.sqrt t ^ m * (2 * (‖a‖ * ‖b‖ * ‖c‖)) :=
        mul_le_mul_of_nonneg_left (trace_bound a b c V W hV hW)
          (pow_nonneg (Real.sqrt_nonneg _) _)
      _ = _ := by ring
  have finish (a1 a2 a3 : ℝ) (h1 : a1 ≤ ‖H‖) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
      (h23 : Real.sqrt t ^ m * (a2 * a3) ≤
        Real.sqrt (weightedSq t Y) * Real.sqrt (weightedSq t Y)) :
      2 * (a1 * (Real.sqrt t ^ m * (a2 * a3))) ≤ 2 * (‖H‖ * weightedSq t Y) := by
    rw [← pow_two, Real.sq_sqrt (weightedSq_nonneg ht Y)] at h23
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h23 (mul_nonneg (pow_nonneg (Real.sqrt_nonneg t) m)
        (mul_nonneg ha2 ha3)) (norm_nonneg H)) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_prod _ _ _).trans ?_
    convert finish _ _ _ (norm_block_le H i j) (norm_nonneg _) (norm_nonneg _)
      (two_marked_block_product ht ht1 Y Y k l p q h₂₃) using 1 <;> ring
  · refine (norm_prod _ _ _).trans ?_
    convert finish _ _ _ (norm_block_le H k l) (norm_nonneg _) (norm_nonneg _)
      (two_marked_block_product ht ht1 Y Y i j p q h₁₃) using 1 <;> ring
  · refine (norm_prod _ _ _).trans ?_
    convert finish _ _ _ (norm_block_le H p q) (norm_nonneg _) (norm_nonneg _)
      (two_marked_block_product ht ht1 Y Y i j k l h₁₂) using 1 <;> ring

/-- A closed three-block trace with a possible projection on the starting block
and with fixed cold-preserving insertions after the second and third factors. -/
def cycleForm (t : ℝ) (u : Q → ℝ) (V W : Block) : Form :=
  fun A B C => ∑ i, ∑ j, ∑ k, u i *
    traceTerm t (2 * (lowVisit i + lowVisit j + lowVisit k)) i j j k k i V W A B C

private theorem cycleForm_bounds {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (u : Q → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (V W : Block) (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1) (H Y : Mat) :
    ThreeBounds (cycleForm t u V W) H Y (16 * (‖H‖ * weightedSq t Y)) := by
  have sum_bound (A B C : Mat)
      (h : ∀ i j k : Q, |traceTerm t (2 * (lowVisit i + lowVisit j + lowVisit k))
          i j j k k i V W A B C| ≤ 2 * (‖H‖ * weightedSq t Y)) :
      |cycleForm t u V W A B C| ≤ 16 * (‖H‖ * weightedSq t Y) := by
    unfold cycleForm
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i : Q, ∑ j : Q, ∑ k : Q, 2 * (‖H‖ * weightedSq t Y) := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        simpa only [one_mul] using
          mul_le_mul (hu i) (h i j k) (abs_nonneg _) zero_le_one
      _ = _ := by simp only [Fin.sum_univ_two]; ring
  have h (i j k : Q) := cubic_cycle_exponents i j k
  have hb (i j k : Q) := traceTerm_bounds ht ht1 _ i j j k k i V W hV hW
    (h i j k).1 (h i j k).2.1 (h i j k).2.2 H Y
  exact ⟨sum_bound _ _ _ (fun i j k => (hb i j k).1),
    sum_bound _ _ _ (fun i j k => (hb i j k).2.1),
    sum_bound _ _ _ (fun i j k => (hb i j k).2.2)⟩

/-- Twice the quadratic coefficient of any of the eight-cycle trace sums.
The three placements of the unmarked block give the six ordered marks in the
directional second derivative. -/
theorem cycle_second_coefficient_bound {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (u : Q → ℝ) (hu : ∀ i, |u i| ≤ 1) (V W : Block) (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1)
    (H Y : Mat) :
    |2 * quadratic (cycleForm t u V W) H Y| ≤ 96 * ‖H‖ * weightedSq t Y := by
  have h := (cycleForm_bounds ht ht1 u hu V W hV hW H Y).quadratic_le
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (3 * (16 * (‖H‖ * weightedSq t Y))) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

def scaleEntry (t : ℝ) (i : Q) : ℝ := if i = 0 then Real.sqrt t else 1

/-- The relative Gibbs sandwich uses `diag(√t I,I)` in cold-first order. -/
def relativeRoot (t : ℝ) : Mat := diagonal fun o => (scaleEntry t o.2 : ℂ)

def M (t : ℝ) (X : Mat) : Mat := relativeRoot t * X * relativeRoot t

def coldProjection : Mat := diagonal fun o => if o.2 = 0 then 1 else 0

def projWeight (i : Q) : ℝ := if i = 0 then 1 else 0

private def coldDiagonal (V : Block) : Mat :=
  Matrix.of fun o o' => if o.2 = o'.2 then V o.1 o'.1 else 0

private theorem blocks_coldDiagonal (V : Block) :
    blocks (coldDiagonal V) = diagonal (fun _ : Q => V) := by
  ext i j p q
  change (if i = j then V p q else 0) = (diagonal (fun _ : Q => V) i j) p q
  by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]

private theorem coldDiagonal_one : coldDiagonal (1 : Block) = 1 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [coldDiagonal, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = j <;> simp [h]

private theorem block_M (t : ℝ) (X : Mat) (i j : Q) :
    blocks (M t X) i j = (↑(scaleEntry t i * scaleEntry t j) : ℂ) • block X i j := by
  ext p q
  change (M t X) (p, i) (q, j) = _
  simp only [M, relativeRoot, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    block_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private theorem block_M' (t : ℝ) (X : Mat) (i j : Q) :
    block (M t X) i j = (↑(scaleEntry t i * scaleEntry t j) : ℂ) • block X i j :=
  block_M t X i j

private theorem trace_blocks (X : Mat) :
    X.trace = ∑ i : Q, (blocks X i i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem blocks_coldProjection :
    blocks coldProjection = diagonal fun i => (projWeight i : ℂ) • (1 : Block) := by
  ext i j p q
  change (coldProjection (p, i) (q, j)) = _
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq (fun r : Q => (projWeight r : ℂ) • (1 : Block)) i]
    by_cases hp : p = q <;> by_cases hi : i = 0 <;>
      simp [coldProjection, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply,
        projWeight, hp, hi, Prod.mk.injEq]
  · rw [Matrix.diagonal_apply_ne (fun r : Q => (projWeight r : ℂ) • (1 : Block)) h]
    simp [coldProjection, Matrix.diagonal_apply, h, Prod.mk.injEq]

private theorem sandwich_cycle_scalar (t : ℝ) (i j k : Q) :
    (scaleEntry t i * scaleEntry t j) * (scaleEntry t j * scaleEntry t k) *
      (scaleEntry t k * scaleEntry t i) =
        Real.sqrt t ^ (2 * (lowVisit i + lowVisit j + lowVisit k)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [scaleEntry, lowVisit] <;> ring

private theorem trace_cycle_identity (t : ℝ) (u : Q → ℝ) (P : Mat)
    (hP : blocks P = diagonal fun i => (u i : ℂ) • (1 : Block))
    (V W : Block) (A B C : Mat) :
    (P * M t A * M t B * coldDiagonal V * M t C * coldDiagonal W).trace.re =
      cycleForm t u V W A B C := by
  rw [trace_blocks]
  simp only [map_mul, hP, blocks_coldDiagonal, Complex.re_sum]
  unfold cycleForm traceTerm
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  calc
    _ = ∑ k : Q, ∑ j : Q,
        (((u i : ℂ) • (1 : Block)) * blocks (M t A) i j * blocks (M t B) j k *
          V * blocks (M t C) k i * W).trace.re := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_diagonal, Matrix.mul_apply]
      have hleft (j : Q) :
          (diagonal (fun r : Q => (u r : ℂ) • (1 : Block)) * blocks (M t A)) i j =
            ((u i : ℂ) • (1 : Block)) * blocks (M t A) i j :=
        Matrix.diagonal_mul (α := Block) _ _ i j
      simp only [hleft, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [block_M, block_M, block_M]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul,
        smul_eq_mul, Complex.re_ofReal_mul]
      rw [← sandwich_cycle_scalar]
      ring

@[simp] theorem blocks_one :
    blocks (1 : Mat) = diagonal (fun _ : Q => (1 : Block)) := by
  rw [← coldDiagonal_one, blocks_coldDiagonal]

private theorem spectator_jump : jump 1 = coldDiagonal e := by
  rw [jump_left]
  change e ⊗ₖ (1 : Block) = _
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h : i = j <;> simp [coldDiagonal, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

private theorem coldDiagonal_adj (V : Block) : (coldDiagonal V)ᴴ = coldDiagonal Vᴴ := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases h : i = j <;> simp [coldDiagonal, Matrix.conjTranspose_apply, h, eq_comm]

private theorem blocks_cold_jump :
    blocks (jump 0) = Matrix.of (fun i j : Q => if i = 0 ∧ j = 1 then qubitZ else 0) := by
  rw [jump_right]
  ext i j p q
  change (pauliMatrix _ ⊗ₖ e) (p,i) (q,j) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, e, Matrix.kroneckerMap_apply]

private theorem blocks_cold_jump_adj :
    blocks (jump 0)ᴴ = Matrix.of (fun i j : Q => if i = 1 ∧ j = 0 then qubitZ else 0) := by
  have h (i j p q : Q) : blocks (jump 0)ᴴ i j p q = star (blocks (jump 0) j i q p) := rfl
  ext i j p q
  rw [h, blocks_cold_jump]
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;> norm_num [qubitZ]

def massForm (t : ℝ) : Form := cycleForm t (fun _ => 1) 1 1
def coldMassForm (t : ℝ) : Form := cycleForm t projWeight 1 1
def spectatorForm (t : ℝ) : Form := cycleForm t (fun _ => 1) e eᴴ
def spectatorAdjForm (t : ℝ) : Form := cycleForm t (fun _ => 1) eᴴ e

theorem massForm_eq (t : ℝ) (A B C : Mat) :
    massForm t A B C = (M t A * M t B * M t C).trace.re := by
  symm
  simpa only [Matrix.one_mul, Matrix.mul_one, coldDiagonal_one, massForm] using
    trace_cycle_identity t (fun _ => 1) 1 (by simp) 1 1 A B C

theorem coldMassForm_eq (t : ℝ) (A B C : Mat) :
    coldMassForm t A B C = (coldProjection * M t A * M t B * M t C).trace.re := by
  symm
  simpa only [Matrix.mul_one, coldDiagonal_one, coldMassForm] using
    trace_cycle_identity t projWeight coldProjection blocks_coldProjection 1 1 A B C

theorem spectatorForm_eq (t : ℝ) (A B C : Mat) :
    spectatorForm t A B C = (M t A * M t B * jump 1 * M t C * (jump 1)ᴴ).trace.re := by
  rw [spectator_jump, coldDiagonal_adj]
  symm
  simpa only [Matrix.one_mul, spectatorForm] using
    trace_cycle_identity t (fun _ => 1) 1 (by simp) e eᴴ A B C

theorem spectatorAdjForm_eq (t : ℝ) (A B C : Mat) :
    spectatorAdjForm t A B C = (M t A * M t B * (jump 1)ᴴ * M t C * jump 1).trace.re := by
  rw [spectator_jump, coldDiagonal_adj]
  symm
  simpa only [Matrix.one_mul, spectatorAdjForm] using
    trace_cycle_identity t (fun _ => 1) 1 (by simp) eᴴ e A B C

/-- The two directed overlaps, with their factors of (t=1/R).
The common rate `(9/4)/(1+t^3)` is factored out. -/
def coldForward (t : ℝ) : Form := fun A B C =>
  t ^ 3 * (block A 0 0 * block B 0 0 * qubitZ * block C 1 1 * qubitZ).trace.re +
  t ^ 2 * (block A 0 1 * block B 1 0 * qubitZ * block C 1 1 * qubitZ).trace.re

def coldBackward (t : ℝ) : Form := fun A B C =>
  t ^ 3 * (block A 1 1 * block B 1 1 * qubitZ * block C 0 0 * qubitZ).trace.re +
  t ^ 4 * (block A 1 0 * block B 0 1 * qubitZ * block C 0 0 * qubitZ).trace.re

theorem cold_gain (N : Mat) :
    blocks (jump 0 * N * (jump 0)ᴴ) =
      diagonal (fun i : Q => if i = 0 then qubitZ * block N 1 1 * qubitZ else 0) := by
  apply Matrix.ext
  intro i j
  simp only [map_mul, blocks_cold_jump, blocks_cold_jump_adj]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, block]

theorem cold_gain_adj (N : Mat) :
    blocks ((jump 0)ᴴ * N * jump 0) =
      diagonal (fun i : Q => if i = 1 then qubitZ * block N 0 0 * qubitZ else 0) := by
  apply Matrix.ext
  intro i j
  simp only [map_mul, blocks_cold_jump, blocks_cold_jump_adj]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, block]

theorem coldForward_eq {t : ℝ} (ht : 0 ≤ t) (A B C : Mat) :
    coldForward t A B C = t * (M t A * M t B * jump 0 * M t C * (jump 0)ᴴ).trace.re := by
  have hprod : M t A * M t B * jump 0 * M t C * (jump 0)ᴴ =
      (M t A * M t B) * (jump 0 * M t C * (jump 0)ᴴ) := by noncomm_ring
  rw [hprod, trace_blocks, map_mul blocks (M t A * M t B) (jump 0 * M t C * (jump 0)ᴴ),
    cold_gain, map_mul blocks (M t A) (M t B)]
  have h10 : (1 : Q) ≠ 0 := by decide
  simp only [Matrix.mul_diagonal (α := Block) (m := Q) (n := Q),
    Fin.sum_univ_two, ite_true, if_neg h10, Matrix.mul_zero, Matrix.trace_zero, add_zero]
  rw [(Matrix.two_mul_expl (blocks (M t A)) (blocks (M t B))).1]
  simp only [block_M, block_M', scaleEntry, ite_true, if_neg h10, mul_one, one_mul,
    Real.mul_self_sqrt ht, Complex.ofReal_one, one_smul]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt ht, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, coldForward, Matrix.mul_assoc] <;> ring

theorem coldBackward_eq {t : ℝ} (ht : 0 ≤ t) (A B C : Mat) :
    coldBackward t A B C = t ^ 2 * (M t A * M t B * (jump 0)ᴴ * M t C * jump 0).trace.re := by
  have hprod : M t A * M t B * (jump 0)ᴴ * M t C * jump 0 =
      (M t A * M t B) * ((jump 0)ᴴ * M t C * jump 0) := by noncomm_ring
  rw [hprod, trace_blocks, map_mul blocks (M t A * M t B) ((jump 0)ᴴ * M t C * jump 0),
    cold_gain_adj, map_mul blocks (M t A) (M t B)]
  have h01 : (0 : Q) ≠ 1 := by decide
  have h10 : (1 : Q) ≠ 0 := by decide
  simp only [Matrix.mul_diagonal (α := Block) (m := Q) (n := Q),
    Fin.sum_univ_two, ite_true, if_neg h01, Matrix.mul_zero, Matrix.trace_zero, zero_add]
  rw [(Matrix.two_mul_expl (blocks (M t A)) (blocks (M t B))).2.2.2]
  simp only [block_M, block_M', scaleEntry, ite_true, if_neg h10, mul_one, one_mul,
    Real.mul_self_sqrt ht, Complex.ofReal_one, one_smul]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt ht, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, coldBackward, Matrix.mul_assoc] <;> ring

def g₀ (t : ℝ) : ℝ := 9 / (4 * (1 + t ^ 3))

/-- The rates of the bridge, at `R=1/t`, give the normalized powers
`(t³,t²)` and `(t³,t⁴)` for the two physical jumps. -/
theorem directed_overlaps {t : ℝ} (ht : 0 < t) (X : Mat) :
    gamma (1 / t) * (1 / t) ^ 2 *
        ((M t X) ^ 2 * jump 0 * M t X * (jump 0)ᴴ).trace.re = g₀ t * coldForward t X X X ∧
    gamma (1 / t) * (1 / t) *
        ((M t X) ^ 2 * (jump 0)ᴴ * M t X * jump 0).trace.re = g₀ t * coldBackward t X X X := by
  have hden : 1 + t ^ 3 ≠ 0 := ne_of_gt (by positivity)
  have hden' : 1 + (1 / t) ^ 3 ≠ 0 := ne_of_gt (by positivity)
  have hU : gamma (1 / t) * (1 / t) ^ 2 = g₀ t * t := by
    unfold gamma g₀
    field_simp [ht.ne', hden, hden'] <;> ring
  have hV : gamma (1 / t) * (1 / t) = g₀ t * t ^ 2 := by
    unfold gamma g₀
    field_simp [ht.ne', hden, hden'] <;> ring
  rw [hU, hV, coldForward_eq ht.le, coldBackward_eq ht.le]
  simp [pow_two, mul_assoc]

private theorem norm_Z_le : ‖qubitZ‖ ≤ 1 := by
  have hz : qubitZ = diagonal (![1, -1] : Q → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [qubitZ, Matrix.diagonal_apply]
  rw [hz, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by fin_cases i <;> norm_num

private theorem norm_e_le : ‖e‖ ≤ 1 := by
  have he : eᴴ * e = diagonal (![0, 1] : Q → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [e, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  have h : ‖(diagonal (![0, 1] : Q → ℂ))‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by fin_cases i <;> norm_num
  rw [← he, Matrix.l2_opNorm_conjTranspose_mul_self] at h
  exact (sq_le_sq₀ (norm_nonneg e) zero_le_one).mp
    (by simpa only [pow_two, one_mul] using h)

private theorem projection_weight_le (i : Q) : |projWeight i| ≤ 1 := by
  fin_cases i <;> norm_num [projWeight]

private theorem one_weight_le (_ : Q) : |(1 : ℝ)| ≤ 1 := by norm_num

private theorem ThreeBounds.add {F G : Form} {H Y : Mat} {d d' : ℝ}
    (h : ThreeBounds F H Y d) (h' : ThreeBounds G H Y d') :
    ThreeBounds (fun A B C => F A B C + G A B C) H Y (d + d') :=
  ⟨(abs_add_le _ _).trans (add_le_add h.1 h'.1),
    (abs_add_le _ _).trans (add_le_add h.2.1 h'.2.1),
    (abs_add_le _ _).trans (add_le_add h.2.2 h'.2.2)⟩

private theorem ThreeBounds.sub {F G : Form} {H Y : Mat} {d d' : ℝ}
    (h : ThreeBounds F H Y d) (h' : ThreeBounds G H Y d') :
    ThreeBounds (fun A B C => F A B C - G A B C) H Y (d + d') := by
  have hneg : ThreeBounds (fun A B C => -G A B C) H Y d' := by
    simpa only [ThreeBounds, abs_neg] using h'
  simpa only [sub_eq_add_neg] using h.add hneg

private theorem ThreeBounds.scale {F : Form} {H Y : Mat} {d : ℝ}
    (h : ThreeBounds F H Y d) (c : ℝ) :
    ThreeBounds (fun A B C => c * F A B C) H Y (|c| * d) := by
  rcases h with ⟨h₁, h₂, h₃⟩
  unfold ThreeBounds
  simp only [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left h₁ (abs_nonneg _),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg _),
    mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)⟩

private theorem coldForward_bounds {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (H Y : Mat) :
    ThreeBounds (coldForward t) H Y (4 * (‖H‖ * weightedSq t Y)) := by
  have h₁ := traceTerm_bounds ht ht1 (2 * 3) 0 0 0 0 1 1 qubitZ qubitZ norm_Z_le norm_Z_le
    (by decide) (by decide) (by decide) H Y
  have h₂ := traceTerm_bounds ht ht1 (2 * 2) 0 1 1 0 1 1 qubitZ qubitZ norm_Z_le norm_Z_le
    (by decide) (by decide) (by decide) H Y
  have hb : 2 * (‖H‖ * weightedSq t Y) + 2 * (‖H‖ * weightedSq t Y) =
      4 * (‖H‖ * weightedSq t Y) := by ring
  delta coldForward
  simpa only [traceTerm, sqrt_pow_even ht, hb] using h₁.add h₂

private theorem coldBackward_bounds {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (H Y : Mat) :
    ThreeBounds (coldBackward t) H Y (4 * (‖H‖ * weightedSq t Y)) := by
  have h₁ := traceTerm_bounds ht ht1 (2 * 3) 1 1 1 1 0 0 qubitZ qubitZ norm_Z_le norm_Z_le
    (by decide) (by decide) (by decide) H Y
  have h₂ := traceTerm_bounds ht ht1 (2 * 4) 1 0 0 1 0 0 qubitZ qubitZ norm_Z_le norm_Z_le
    (by decide) (by decide) (by decide) H Y
  have hb : 2 * (‖H‖ * weightedSq t Y) + 2 * (‖H‖ * weightedSq t Y) =
      4 * (‖H‖ * weightedSq t Y) := by ring
  delta coldBackward
  simpa only [traceTerm, sqrt_pow_even ht, hb] using h₁.add h₂

/-- The tracial energy, cubic mass and cold mass terms, and both directed cold overlaps.
The mass coefficients are explicit to permit reuse of the bound. -/
def cubicForm (t c₀ q : ℝ) : Form := fun A B C =>
  (9 / 8 : ℝ) * (massForm t A B C - spectatorForm t A B C - spectatorAdjForm t A B C) +
    c₀ * massForm t A B C + q * coldMassForm t A B C -
    g₀ t * coldForward t A B C - g₀ t * coldBackward t A B C

def cubic (t c₀ q : ℝ) (X : Mat) : ℝ := cubicForm t c₀ q X X X

def cubicQuadratic (t c₀ q : ℝ) (X Y : Mat) : ℝ := quadratic (cubicForm t c₀ q) X Y

private theorem g₀_abs_le {t : ℝ} (ht : 0 ≤ t) : |g₀ t| ≤ 9 / 4 := by
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have hd : 0 < 4 * (1 + t ^ 3) := by positivity
  rw [g₀, abs_of_nonneg (div_nonneg (by norm_num) hd.le), div_le_iff₀ hd]
  linarith

theorem abs_cubicQuadratic {t c₀ q : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : |c₀| ≤ 3) (hq : |q| ≤ 3) (H Y : Mat) :
    |2 * cubicQuadratic t c₀ q H Y| ≤ 2000 * (‖H‖ * weightedSq t Y) := by
  have hone : ‖(1 : Block)‖ ≤ 1 := norm_one.le
  have he' : ‖eᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using norm_e_le
  have hmass := cycleForm_bounds ht ht1 (fun _ => 1) one_weight_le 1 1 hone hone H Y
  have hproj := cycleForm_bounds ht ht1 projWeight projection_weight_le 1 1 hone hone H Y
  have hspec := cycleForm_bounds ht ht1 (fun _ => 1) one_weight_le e eᴴ norm_e_le he' H Y
  have hspec' := cycleForm_bounds ht ht1 (fun _ => 1) one_weight_le eᴴ e he' norm_e_le H Y
  have hE := ((hmass.sub hspec).sub hspec').scale (9 / 8)
  have hM := hE.add (hmass.scale c₀)
  have hP := hM.add (hproj.scale q)
  have hF := hP.sub ((coldForward_bounds ht ht1 H Y).scale (g₀ t))
  have hQ := (hF.sub ((coldBackward_bounds ht ht1 H Y).scale (g₀ t))).quadratic_le
  change |cubicQuadratic t c₀ q H Y| ≤ _ at hQ
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left hQ (by norm_num)).trans ?_
  have hw : 0 ≤ ‖H‖ * weightedSq t Y := mul_nonneg (norm_nonneg _) (weightedSq_nonneg ht _)
  have hg := g₀_abs_le ht
  nlinarith only [mul_le_mul_of_nonneg_right hc hw, mul_le_mul_of_nonneg_right hq hw,
    mul_le_mul_of_nonneg_right hg hw, hw, show |(9 / 8 : ℝ)| = 9 / 8 by norm_num]

private theorem block_add (A B : Mat) (i j : Q) :
    block (A + B) i j = block A i j + block B i j := rfl

private theorem block_smul (s : ℝ) (A : Mat) (i j : Q) :
    block (s • A) i j = s • block A i j := rfl

private theorem cubicForm_add (t c₀ q : ℝ) (A B C D : Mat) :
    cubicForm t c₀ q (A + B) C D = cubicForm t c₀ q A C D + cubicForm t c₀ q B C D ∧
    cubicForm t c₀ q C (A + B) D = cubicForm t c₀ q C A D + cubicForm t c₀ q C B D ∧
    cubicForm t c₀ q C D (A + B) = cubicForm t c₀ q C D A + cubicForm t c₀ q C D B := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [cubicForm, massForm, coldMassForm, spectatorForm, spectatorAdjForm,
      coldForward, coldBackward, cycleForm, traceTerm, block_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add, Complex.add_re, mul_add, Finset.sum_add_distrib] <;> ring

private theorem cubicForm_smul (t c₀ q s : ℝ) (A B C : Mat) :
    cubicForm t c₀ q (s • A) B C = s * cubicForm t c₀ q A B C ∧
    cubicForm t c₀ q B (s • A) C = s * cubicForm t c₀ q B A C ∧
    cubicForm t c₀ q B C (s • A) = s * cubicForm t c₀ q B C A := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [cubicForm, massForm, coldMassForm, spectatorForm, spectatorAdjForm,
      coldForward, coldBackward, cycleForm, traceTerm, block_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_left_comm _ s, ← Finset.mul_sum] <;> ring

/-- For all real line parameters, the centered second difference is exactly
twice the quadratic coefficient times the squared line parameter. -/
theorem cubic_centered_difference (t c₀ q s : ℝ) (X Y : Mat) :
    cubic t c₀ q (X + s • Y) + cubic t c₀ q (X - s • Y) - 2 * cubic t c₀ q X =
      s ^ 2 * (2 * cubicQuadratic t c₀ q X Y) := by
  have add₁ := fun A B C D => (cubicForm_add t c₀ q A B C D).1
  have add₂ := fun A B C D => (cubicForm_add t c₀ q A B C D).2.1
  have add₃ := fun A B C D => (cubicForm_add t c₀ q A B C D).2.2
  have smul₁ := fun r A B C => (cubicForm_smul t c₀ q r A B C).1
  have smul₂ := fun r A B C => (cubicForm_smul t c₀ q r A B C).2.1
  have smul₃ := fun r A B C => (cubicForm_smul t c₀ q r A B C).2.2
  simp only [cubic, cubicQuadratic, quadratic, sub_eq_add_neg, ← neg_smul,
    add₁, add₂, add₃, smul₁, smul₂, smul₃]
  ring

/-- The variation of the exact quadratic coefficient between any two centers.
This applies to the Gibbs center by setting `X = 1`. -/
theorem cubic_directional_quadratic_variation {t c₀ q : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : |c₀| ≤ 3) (hq : |q| ≤ 3) (X H Y : Mat) :
    |2 * cubicQuadratic t c₀ q (X + H) Y - 2 * cubicQuadratic t c₀ q X Y| ≤
      2000 * ‖H‖ * weightedSq t Y := by
  have h : cubicQuadratic t c₀ q (X + H) Y =
      cubicQuadratic t c₀ q X Y + cubicQuadratic t c₀ q H Y := by
    unfold cubicQuadratic quadratic
    rw [(cubicForm_add t c₀ q X H Y Y).1, (cubicForm_add t c₀ q X H Y Y).2.1,
      (cubicForm_add t c₀ q X H Y Y).2.2]
    ring
  rw [h, mul_add, add_sub_cancel_left, mul_assoc]
  exact abs_cubicQuadratic ht ht1 hc hq H Y

/-- A bound on the exact centered directional remainder, including at zero
line parameter, in terms of the operator norm and the squared block weight. -/
theorem cubic_centered_remainder {t c₀ q : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : |c₀| ≤ 3) (hq : |q| ≤ 3) (X H Y : Mat) (s : ℝ) :
    |(cubic t c₀ q (X + H + s • Y) + cubic t c₀ q (X + H - s • Y) -
        2 * cubic t c₀ q (X + H)) -
      (cubic t c₀ q (X + s • Y) + cubic t c₀ q (X - s • Y) - 2 * cubic t c₀ q X)| ≤
      s ^ 2 * (2000 * ‖H‖ * weightedSq t Y) := by
  rw [cubic_centered_difference, cubic_centered_difference, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_left
    (cubic_directional_quadratic_variation ht ht1 hc hq X H Y) (sq_nonneg s)

end D5.S3.Quantum.Semigroups.WuUniformGibbsWeightedCubic
