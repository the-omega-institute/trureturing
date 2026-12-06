/- GID: D5/S3/Geometry/Lorentz/TimelikeRicciDesign4D
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/TimelikeRicciDesign4D
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sixteen rational timelike sectional readings determine four-dimensional Ricci curvature. -/
import D5.S3.Geometry.Lorentz.WeylNullScreen
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.TimelikeRicciDesign4D

open Matrix

/-! Omega original.

The prescribed bivectors give a finite integer measurement matrix. Its minor has
a left inverse modulo nineteen. Four integral kernel vectors account for the
coordinates outside the minor and have vanishing Ricci contraction.
-/

/-- The electric coordinates of the sixteen prescribed bivectors. -/
def electric : Fin 16 → Fin 3 → ℤ :=
  ![![2, 9, 14],
    ![2, 9, -14],
    ![2, -9, 14],
    ![2, -9, -14],
    ![32, 81, 154],
    ![-48, -6, 15],
    ![-48, -6, -15],
    ![-48, 6, 15],
    ![-48, 6, -15],
    ![-312, -66, 105],
    ![24, -4, 0],
    ![24, 4, 0],
    ![24, 0, 6],
    ![24, 0, -6],
    ![0, 9, 6],
    ![0, 9, -6]]

/-- The magnetic coordinates of the sixteen prescribed bivectors. -/
def magnetic : Fin 16 → Fin 3 → ℤ :=
  ![![8, 6, -5],
    ![8, 6, 5],
    ![8, -6, -5],
    ![8, -6, 5],
    ![128, 54, -55],
    ![12, 9, 42],
    ![12, 9, -42],
    ![12, -9, 42],
    ![12, -9, -42],
    ![78, 99, 294],
    ![3, 18, 0],
    ![3, -18, 0],
    ![-3, 0, 12],
    ![-3, 0, -12],
    ![0, -2, 3],
    ![0, -2, -3]]

private abbrev Modulus := 19

private def columns : Fin 16 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16]

private def inverseMod : Matrix (Fin 16) (Fin 16) (ZMod Modulus) :=
  !![17, 4, 8, 15, 14, 3, 9, 5, 4, 7, 17, 17, 7, 7, 9, 9;
  4, 4, 15, 15, 0, 16, 16, 3, 3, 0, 7, 12, 0, 0, 0, 0;
  11, 8, 11, 8, 0, 5, 14, 5, 14, 0, 0, 0, 10, 9, 0, 0;
  0, 5, 2, 11, 18, 17, 17, 17, 17, 0, 18, 18, 14, 14, 18, 18;
  6, 13, 13, 6, 0, 13, 6, 6, 13, 0, 0, 0, 0, 0, 1, 18;
  14, 14, 14, 14, 0, 8, 4, 13, 1, 8, 0, 0, 7, 7, 15, 15;
  5, 13, 12, 15, 6, 10, 17, 6, 8, 5, 17, 17, 6, 6, 5, 5;
  12, 12, 7, 7, 0, 2, 2, 17, 17, 0, 7, 12, 0, 0, 0, 0;
  3, 16, 3, 16, 0, 16, 3, 16, 3, 0, 0, 0, 10, 9, 0, 0;
  5, 11, 15, 3, 14, 10, 11, 4, 7, 17, 18, 18, 2, 2, 8, 8;
  3, 16, 16, 3, 0, 14, 5, 5, 14, 0, 0, 0, 0, 0, 1, 18;
  3, 8, 5, 14, 18, 14, 12, 7, 1, 4, 1, 1, 4, 4, 10, 10;
  0, 10, 4, 3, 17, 6, 9, 7, 16, 13, 0, 0, 7, 7, 9, 9;
  6, 6, 13, 13, 0, 9, 9, 10, 10, 0, 4, 15, 0, 0, 0, 0;
  6, 13, 6, 13, 0, 8, 11, 8, 11, 0, 0, 0, 8, 11, 0, 0;
  15, 4, 4, 15, 0, 18, 1, 1, 18, 0, 0, 0, 0, 0, 9, 10]

private def coefficients {K : Type*} [CommRing K] (x y : Fin 3 → K) : Fin 20 → K :=
  ![x 0 ^ 2, 2 * x 0 * x 1, 2 * x 0 * x 2, x 1 ^ 2, 2 * x 1 * x 2, x 2 ^ 2,
    y 0 ^ 2, 2 * y 0 * y 1, 2 * y 0 * y 2, y 1 ^ 2, 2 * y 1 * y 2, y 2 ^ 2,
    2 * (x 0 * y 0 - x 2 * y 2), 2 * (x 1 * y 1 - x 2 * y 2),
    x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 1 * y 2 - x 2 * y 1,
    2 * (x 0 * y 1 + x 1 * y 0), 2 * (x 0 * y 2 + x 2 * y 0),
    2 * (x 1 * y 2 + x 2 * y 1)]

private def readingMatrix : Matrix (Fin 16) (Fin 20) ℤ :=
  fun i => coefficients (electric i) (magnetic i)

private def minor : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j => readingMatrix i (columns j)

private def minorMod : Matrix (Fin 16) (Fin 16) (ZMod Modulus) :=
  minor.map (Int.castRingHom (ZMod Modulus))

private instance : Fact (1 < Modulus) := ⟨by decide⟩

instance (i j : Fin 16) : Decidable
    ((inverseMod * minorMod) i j = (1 : Matrix (Fin 16) (Fin 16) (ZMod Modulus)) i j) :=
  ZMod.decidableEq _ _ _

set_option maxHeartbeats 800000 in
private theorem modularInverse : ∀ i j : Fin 16,
    (inverseMod * minorMod) i j = (1 : Matrix (Fin 16) (Fin 16) (ZMod Modulus)) i j := by
  decide +kernel

private theorem minorDet : minor.det ≠ 0 := by
  intro h
  have hmod : minorMod.det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse (funext fun i => funext (modularInverse i))
  apply hmod
  change ((Int.castRingHom _).mapMatrix minor).det = 0
  rw [← RingHom.map_det]
  simp [h]

private theorem minorDetReal : (minor.map (Int.castRingHom ℝ)).det ≠ 0 := by
  change ((Int.castRingHom ℝ).mapMatrix minor).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr minorDet

private def nullFrame : Fin 4 → Fin 20 → ℤ :=
  ![![32, 0, 0, 108, 0, -140, -32, 0, 0, -108, 0, 140, 112, 7, 0, 0, 0, 0, 0, 0],
    ![0, 14, 0, 0, 0, 0, 0, -14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0],
    ![0, 0, -3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4]]

set_option maxHeartbeats 400000 in
private theorem nullFrameKilled : ∀ i : Fin 16, ∀ j : Fin 4,
    (readingMatrix *ᵥ nullFrame j) i = 0 := by decide +kernel


private def contract {K : Type*} [CommRing K] (v : Fin 20 → K) : Matrix (Fin 4) (Fin 4) K :=
  !![v 0+v 3+v 5, v 16, -v 15, v 14;
     v 16, -v 0+v 9+v 11, -v 1-v 7, -v 2-v 8;
     -v 15, -v 1-v 7, -v 3+v 6+v 11, -v 4-v 10;
     v 14, -v 2-v 8, -v 4-v 10, -v 5+v 6+v 9]

private noncomputable def readingReal : Matrix (Fin 16) (Fin 20) ℝ :=
  readingMatrix.map (Int.castRingHom ℝ)

private noncomputable def minorReal : Matrix (Fin 16) (Fin 16) ℝ :=
  minor.map (Int.castRingHom ℝ)

private noncomputable def nullReal (i : Fin 4) : Fin 20 → ℝ :=
  Int.castRingHom ℝ ∘ nullFrame i

private theorem nullRealKilled (j : Fin 4) : readingReal *ᵥ nullReal j = 0 := by
  funext i
  have h := congrArg (Int.castRingHom ℝ) (nullFrameKilled i j)
  rw [map_zero] at h
  rw [RingHom.map_mulVec] at h
  simpa only [Pi.zero_apply, readingReal, nullReal] using h

private theorem minorInjective : Function.Injective (minorReal.mulVec) := by
  have h := Matrix.nonsing_inv_mul (A := minorReal) (isUnit_iff_ne_zero.mpr minorDetReal)
  intro u v huv
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using
    congrArg (minorReal⁻¹).mulVec huv

private theorem read_restrict (v : Fin 20 → ℝ)
    (h : v 13 = 0) (h' : v 17 = 0) (h'' : v 18 = 0) (h''' : v 19 = 0) :
    readingReal *ᵥ v = minorReal *ᵥ (v ∘ columns) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
    minorReal, readingReal, minor, columns, Matrix.map_apply, Function.comp_apply]
  simp [h, h', h'', h''']


private theorem kernelRicci (v : Fin 20 → ℝ) (h : readingReal *ᵥ v = 0) :
    contract v = 0 := by
  let a := v 13 / 7
  let b := v 17 / 5
  let c := v 18 / 2
  let d := v 19 / 4
  let z := v - (a • nullReal 0 + b • nullReal 1 + c • nullReal 2 + d • nullReal 3)
  have hz13 : z 13 = 0 := by simp [z, a, b, c, d, nullReal, nullFrame]
  have hz17 : z 17 = 0 := by simp [z, a, b, c, d, nullReal, nullFrame]
  have hz18 : z 18 = 0 := by simp [z, a, b, c, d, nullReal, nullFrame]
  have hz19 : z 19 = 0 := by simp [z, a, b, c, d, nullReal, nullFrame]
  have hz : readingReal *ᵥ z = 0 := by
    simp [z, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, nullRealKilled, h]
  have hs : z ∘ columns = 0 := by
    apply minorInjective
    rw [← read_restrict z hz13 hz17 hz18 hz19, hz, Matrix.mulVec_zero]
  have hz0 : z = 0 := by
    funext i
    fin_cases i
    all_goals first
      | exact hz13 | exact hz17 | exact hz18 | exact hz19
      | exact congrFun hs 0 | exact congrFun hs 1 | exact congrFun hs 2 | exact congrFun hs 3
      | exact congrFun hs 4 | exact congrFun hs 5 | exact congrFun hs 6 | exact congrFun hs 7
      | exact congrFun hs 8 | exact congrFun hs 9 | exact congrFun hs 10 | exact congrFun hs 11
      | exact congrFun hs 12 | exact congrFun hs 13 | exact congrFun hs 14 | exact congrFun hs 15
  have cv (i : Fin 20) : v i = (a • nullReal 0 + b • nullReal 1 + c • nullReal 2 + d • nullReal 3) i :=
    sub_eq_zero.mp (congrFun hz0 i)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [contract, cv, nullReal, nullFrame] <;> ring


open D5.S3.Geometry.Lorentz.WeylNullScreen

private noncomputable def coordinates (R : AlgebraicCurvature4) : Fin 20 → ℝ :=
  let E := fun i j => R.val (.inl i) (.inl j)
  let V := fun i j => R.val (.inr i) (.inr j)
  let B := fun i j => R.val (.inl i) (.inr j)
  ![E 0 0, E 0 1, E 0 2, E 1 1, E 1 2, E 2 2, V 0 0, V 0 1, V 0 2, V 1 1, V 1 2, V 2 2,
    B 0 0, B 1 1, B 0 1 - B 1 0, B 0 2 - B 2 0, B 1 2 - B 2 1,
    (B 0 1 + B 1 0)/2, (B 0 2 + B 2 0)/2, (B 1 2 + B 2 1)/2]

private theorem coordinates_contract (R : AlgebraicCurvature4) : contract (coordinates R) = ricci R := by
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals change (-(R.val (.inl 0) (.inr 2) - R.val (.inl 2) (.inr 0)) =
    R.val (.inl 2) (.inr 0) - R.val (.inl 0) (.inr 2))
  all_goals ring

private theorem symm (R : AlgebraicCurvature4) (i j : PairIndex) : R.val i j = R.val j i :=
  R.property.1 i j

private theorem bianchiTrace (R : AlgebraicCurvature4) :
    R.val (.inl 0) (.inr 0) + R.val (.inl 1) (.inr 1) + R.val (.inl 2) (.inr 2) = 0 := by
  have h := R.property.2
  change Matrix.trace (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 0 * R.val) = 0 at h
  simp [Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.mul_apply, symm R,
    Matrix.fromBlocks, Matrix.one_apply] at h
  linarith

private theorem castCoefficients (i : Fin 16) (j : Fin 20) :
    (readingReal i j) =
      coefficients (fun k => (electric i k : ℝ)) (fun k => (magnetic i k : ℝ)) j := by
  fin_cases j <;> simp [readingReal, readingMatrix, coefficients]

private noncomputable def pairEval (A : Matrix PairIndex PairIndex ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  ∑ i : PairIndex, ∑ j : PairIndex, A i j * Sum.elim x y i * Sum.elim x y j

private theorem pairEval_coordinates (A : Matrix PairIndex PairIndex ℝ)
    (hs : ∀ i j, A i j = A j i)
    (hb : A (.inl 2) (.inr 2) = -A (.inl 0) (.inr 0) - A (.inl 1) (.inr 1))
    (x y : Fin 3 → ℝ) :
    pairEval A x y =
      dotProduct (coefficients x y)
        ![A (.inl 0) (.inl 0), A (.inl 0) (.inl 1), A (.inl 0) (.inl 2),
          A (.inl 1) (.inl 1), A (.inl 1) (.inl 2), A (.inl 2) (.inl 2),
          A (.inr 0) (.inr 0), A (.inr 0) (.inr 1), A (.inr 0) (.inr 2),
          A (.inr 1) (.inr 1), A (.inr 1) (.inr 2), A (.inr 2) (.inr 2),
          A (.inl 0) (.inr 0), A (.inl 1) (.inr 1),
          A (.inl 0) (.inr 1) - A (.inl 1) (.inr 0),
          A (.inl 0) (.inr 2) - A (.inl 2) (.inr 0),
          A (.inl 1) (.inr 2) - A (.inl 2) (.inr 1),
          (A (.inl 0) (.inr 1) + A (.inl 1) (.inr 0))/2,
          (A (.inl 0) (.inr 2) + A (.inl 2) (.inr 0))/2,
          (A (.inl 1) (.inr 2) + A (.inl 2) (.inr 1))/2] := by
  simp only [pairEval, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero, Sum.elim_inl,
    Sum.elim_inr, dotProduct, coefficients, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero]
  have h1 : ((0 : Fin 2).succ : Fin 3) = 1 := rfl
  have h2 : ((0 : Fin 1).succ.succ : Fin 3) = 2 := rfl
  simp only [h1, h2, hs (.inl 1) (.inl 0), hs (.inl 2) (.inl 0), hs (.inl 2) (.inl 1),
    hs (.inr 1) (.inr 0), hs (.inr 2) (.inr 0), hs (.inr 2) (.inr 1),
    hs (.inr _) (.inl _), hb]
  ring

private theorem evaluate_coordinates (R : AlgebraicCurvature4) (x y : Fin 3 → ℝ) :
    pairEval R.val x y = dotProduct (coefficients x y) (coordinates R) :=
  pairEval_coordinates R.val (symm R) (by linarith [bianchiTrace R]) x y

private noncomputable def readings (R : AlgebraicCurvature4) (i : Fin 16) : ℝ :=
  pairEval R.val (fun j => electric i j) (fun j => magnetic i j)

private theorem readings_coordinates (R : AlgebraicCurvature4) :
    readings R = readingReal *ᵥ coordinates R := by
  funext i
  rw [readings, evaluate_coordinates]
  apply congrArg (fun row => dotProduct row (coordinates R))
  exact funext fun j => (castCoefficients i j).symm

private theorem sixteenRecover (R S : AlgebraicCurvature4) (h : readings R = readings S) :
    ricci R = ricci S := by
  rw [readings_coordinates, readings_coordinates] at h
  have kernel : readingReal *ᵥ (coordinates R - coordinates S) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have equal := kernelRicci _ kernel
  rw [← coordinates_contract R, ← coordinates_contract S]
  ext i j
  have eqij := congrFun (congrFun equal i) j
  fin_cases i <;> fin_cases j <;> simp [contract] at eqij ⊢ <;> linarith


private def xRat (n : Fin 16) (i : Fin 3) : ℚ := electric n i

private def yRat (n : Fin 16) (i : Fin 3) : ℚ := magnetic n i

private def uRat (n : Fin 16) : Fin 3 → ℚ :=
  let x := xRat n
  let y := yRat n
  let radius := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  ![(x 1 * y 2 - x 2 * y 1) / radius,
    (x 2 * y 0 - x 0 * y 2) / radius,
    (x 0 * y 1 - x 1 * y 0) / radius]

/-- The first rational normal-coordinate direction for each pair. -/
def firstEndpoint (n : Fin 16) : Fin 4 → ℚ :=
  Fin.cons 1 (uRat n)

private def endpointDifference (n : Fin 16) : Fin 4 → ℚ :=
  let x := xRat n
  let u := uRat n
  let t := 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2))
  Fin.cons t (fun i => t * u i + x i)

/-- The second rational normal-coordinate direction for each pair. -/
def secondEndpoint (n : Fin 16) : Fin 4 → ℚ :=
  firstEndpoint n + endpointDifference n

private def futureTimelikeRational (v : Fin 4 → ℚ) : Prop := 0 < v 0 ∧ minkowski v v < 0

private instance (v : Fin 4 → ℚ) : Decidable (futureTimelikeRational v) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem endpointTimelike : ∀ n : Fin 16,
    futureTimelikeRational (firstEndpoint n) ∧ futureTimelikeRational (secondEndpoint n) ∧
      futureTimelikeRational (secondEndpoint n - firstEndpoint n) := by decide +kernel

private def orientedPair (v w : Fin 4 → ℚ) : PairIndex → ℚ
  | .inl i => v 0 * w i.succ - v i.succ * w 0
  | .inr i => let a := ![2, 3, 1] i; let b := ![3, 1, 2] i; v a * w b - v b * w a

private instance (n : Fin 16) (i : PairIndex) : Decidable
    (orientedPair (firstEndpoint n) (secondEndpoint n) i = Sum.elim (xRat n) (yRat n) i) :=
  inferInstanceAs (Decidable (_ = (_ : ℚ)))

private theorem endpointBivector : ∀ n : Fin 16, ∀ i : PairIndex,
    orientedPair (firstEndpoint n) (secondEndpoint n) i = Sum.elim (xRat n) (yRat n) i := by
  decide +kernel

/-- The sectional curvature profile on the sixteen rational pairs. -/
noncomputable def sectionalCoefficient (R : AlgebraicCurvature4) (n : Fin 16) : ℝ :=
  tidal R (fun i => (firstEndpoint n i : ℝ))
    (fun i => (secondEndpoint n i : ℝ)) (fun i => (secondEndpoint n i : ℝ))

private theorem sectionalCoefficient_eq_readings (R : AlgebraicCurvature4) :
    sectionalCoefficient R = readings R := by
  funext n
  rw [sectionalCoefficient, readings, pairEval]
  let f := fun i => (firstEndpoint n i : ℝ)
  let g := fun i => (secondEndpoint n i : ℝ)
  let b := Sum.elim (fun i => (electric n i : ℝ)) (fun i => (magnetic n i : ℝ))
  let p : PairIndex → Fin 4 := Sum.elim (fun _ => 0) (fun i => ![2, 3, 1] i)
  let q : PairIndex → Fin 4 := Sum.elim Fin.succ (fun i => ![3, 1, 2] i)
  change ∑ i : PairIndex, ∑ j : PairIndex,
      R.val i j * (g (p i) * f (q i) - g (q i) * f (p i)) *
        (g (p j) * f (q j) - g (q j) * f (p j)) = ∑ i, ∑ j, R.val i j * b i * b j
  have hw (i : PairIndex) : g (p i) * f (q i) - g (q i) * f (p i) = -b i := by
    cases i with
    | inl i =>
      have hi := congrArg (Rat.cast : ℚ → ℝ) (endpointBivector n (.inl i))
      simp only [orientedPair, Sum.elim_inl, xRat] at hi
      push_cast at hi
      change g 0 * f i.succ - g i.succ * f 0 = -b (.inl i)
      simp only [b, Sum.elim_inl]
      dsimp [f, g]
      rw [← hi]
      ring
    | inr i =>
      have hi := congrArg (Rat.cast : ℚ → ℝ) (endpointBivector n (.inr i))
      simp only [orientedPair, Sum.elim_inr, yRat] at hi
      push_cast at hi
      simp only [p, q, b, Sum.elim_inr]
      dsimp [f, g]
      rw [← hi]
      ring
  simp only [hw, mul_neg, neg_mul, neg_neg]

private theorem sixteenTimelikeSectionalsRecover (R S : AlgebraicCurvature4)
    (h : sectionalCoefficient R = sectionalCoefficient S) : ricci R = ricci S := by
  rw [sectionalCoefficient_eq_readings, sectionalCoefficient_eq_readings] at h
  exact sixteenRecover R S h


/-- Future timelikeness in the marked Minkowski frame. -/
def futureTimelike (v : Fin 4 → ℝ) : Prop := 0 < v 0 ∧ minkowski v v < 0

private theorem futureTimelike_cast (v : Fin 4 → ℚ) (h : futureTimelikeRational v) :
    futureTimelike (fun i => (v i : ℝ)) := by
  refine ⟨Rat.cast_pos.mpr h.1, ?_⟩
  simpa only [minkowski, Rat.cast_add, Rat.cast_mul, Rat.cast_neg] using
    (Rat.cast_lt_zero.mpr h.2 : (↑(minkowski v v) : ℝ) < 0)

/-- For the sixteen fixed rational endpoint pairs, each endpoint and each forward
difference are future timelike. Equality of the sectional profiles on these pairs
determines equality of the Ricci contractions of two algebraic curvature tensors. -/
theorem sixteen_timelike_ricci_design (R S : AlgebraicCurvature4) :
    (∀ n : Fin 16,
      futureTimelike (fun i => (firstEndpoint n i : ℝ)) ∧
      futureTimelike (fun i => (secondEndpoint n i : ℝ)) ∧
      futureTimelike (fun i => (secondEndpoint n i : ℝ) - (firstEndpoint n i : ℝ))) ∧
    (sectionalCoefficient R = sectionalCoefficient S → ricci R = ricci S) := by
  refine ⟨?_, sixteenTimelikeSectionalsRecover R S⟩
  intro n
  obtain ⟨hf, hg, hd⟩ := endpointTimelike n
  refine ⟨futureTimelike_cast _ hf, futureTimelike_cast _ hg, ?_⟩
  simpa only [Pi.sub_apply, Rat.cast_sub] using futureTimelike_cast _ hd

end D5.S3.Geometry.Lorentz.TimelikeRicciDesign4D
