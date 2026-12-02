/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pNormImageCertificate
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pNormImageCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pNormImageCertificate.p48pOrderThree_fixed_is_norm_image; instance=D5/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pNormImageCertificate.adjugateData; result=D5/S3/VertexAlgebra/Lattice/Orbifold/Paley/P48pNormImageCertificate.p48pOrderThree_fixed_is_norm_image
   digest: The integral fixed rows of the P48p Paley action are exactly the integral cyclic norms. -/

import D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pFrameProjectiveAction
import D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pSyndromeFrame
import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qFixedRankCertificate
import Mathlib.Tactic.Abel

/-!
# The integral norm image of the P48p Paley action

Rows in the catalogue basis are paired with the norm-twelve frame by
right multiplication by the pairing matrix. The signed frame action of
`(t * u)^2` has sixteen three-cycles. The adjugate of the indicated minor of
the catalogue norm gives a splitting after adding a scalar identity.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pNormImageCertificate

open scoped Matrix
open P48pSyndromeFrame
open P48pSymmetricCommutantCertificate (signedFrameMatrix tFrameMatrix uFrameMatrix)
open P48pFrameProjectiveAction (frameAction frameAction_t frameAction_u t u)
open P48qFixedRankCertificate (dotOfFn_eq)
open private tIndex tSign uIndex uSign from
  D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pFrameData
open private dotProductRow mul_eq_of_dotProductRows from
  D5.S3.VertexAlgebra.Lattice.Orbifold.P48qGramCertificate

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ
local notation "F" => p48pFrameRows
local notation "P" => p48pPairingFrame
local notation "G" => p48pGram

private def tuIndex (i : Fin 48) : Fin 48 := uIndex (tIndex i)
private def tuSign (i : Fin 48) : ℤ := tSign i * uSign (tIndex i)
private def step (i : Fin 48) : Fin 48 := tuIndex (tuIndex i)
private def sign (i : Fin 48) : ℤ := tuSign i * tuSign (tuIndex i)
private def signedAction : Mat 48 48 := signedFrameMatrix step sign
local notation "S" => signedAction

private theorem signed_mul (f g : Fin 48 → Fin 48) (a b : Fin 48 → ℤ) :
    signedFrameMatrix f a * signedFrameMatrix g b =
      signedFrameMatrix (g ∘ f) (fun i => a i * b (f i)) := by
  ext i j
  simp only [Matrix.mul_apply, signedFrameMatrix, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Function.comp_apply]
  rw [mul_ite, mul_zero]

private theorem signedAction_eq : S = (tFrameMatrix * uFrameMatrix) ^ 2 := by
  rw [pow_two, tFrameMatrix, uFrameMatrix, signed_mul, signed_mul]
  rfl

private theorem signedAction_sq :
    S * S = signedFrameMatrix (step ∘ step) (fun i => sign i * sign (step i)) :=
  signed_mul step step sign sign

private theorem signedCycle (i : Fin 48) :
    step (step (step i)) = i ∧ sign i * sign (step i) * sign (step (step i)) = 1 := by
  fin_cases i <;> decide +kernel

private theorem signedAction_cube : S ^ 3 = 1 := by
  rw [pow_succ, pow_two, signedAction_sq, signedAction, signed_mul]
  ext i j
  obtain ⟨hi, hs⟩ := signedCycle i
  simp only [signedFrameMatrix, Function.comp_apply, hi, hs, Matrix.one_apply]

set_option maxHeartbeats 2000000 in
-- Unfold the signed entries under the finite sum.
private theorem signedAction_orthogonal : S * Sᵀ = 1 := by
  have hinj : Function.Injective step :=
    (show Function.LeftInverse (step ∘ step) step from fun i => (signedCycle i).1).injective
  have hs (i : Fin 48) : sign i * sign i = 1 := by
    fin_cases i <;> decide +kernel
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedAction, signedFrameMatrix, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hinj.eq_iff, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simpa only [ite_self, ite_true] using hs i
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

private def signedFrameRows : Mat 48 48 :=
  fun i j => sign i * F (step i) j

private theorem signedAction_mul_frame : S * F = signedFrameRows := by
  ext i j
  simp [signedAction, signedFrameMatrix, signedFrameRows, Matrix.mul_apply, ite_mul]

private def numerator (i j : Fin 48) : ℤ :=
  (List.zipWith (· * ·) (List.ofFn (P i))
    (List.ofFn fun k : Fin 48 => signedFrameRows k j)).sum

private theorem numerator_eq : numerator = P * S * F := by
  rw [Matrix.mul_assoc, signedAction_mul_frame]
  exact Matrix.ext fun i j => dotOfFn_eq _ _

/-- The action of the signed Paley element in the catalogue row basis. -/
def p48pOrderThree : Mat 48 48 := fun i j => numerator i j / 12

local notation "A" => p48pOrderThree

set_option maxHeartbeats 8000000 in
-- Check the twelve divisibility identity for every catalogue row.
private theorem action_scale : (12 : ℤ) • A = P * S * F := by
  rw [← numerator_eq]
  have h (i : Fin 48) : List.ofFn (fun j : Fin 48 => 12 * (numerator i j / 12)) =
      List.ofFn (numerator i) := by
    fin_cases i <;> decide +kernel
  exact Matrix.ext fun i j => congrFun (List.ofFn_injective (h i)) j

private theorem frame_pairing : F * P = (12 : ℤ) • 1 := by
  rw [p48pPairingFrame_eq, ← Matrix.mul_assoc, p48pFrameRows_orthogonal]

private theorem pairing_frame : P * F = (12 : ℤ) • 1 := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have castScale : (((12 : ℤ) • 1 : Mat 48 48).map f) =
      (12 : ℚ) • 1 := by
    rw [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_one _ (map_zero f) (map_one f)]
    norm_num [f]
  have h := congrArg (fun X : Mat 48 48 => X.map f) frame_pairing
  rw [Matrix.map_mul, castScale] at h
  have hinv : (((12 : ℚ)⁻¹) • (F).map f) * (P).map f = 1 := by
    rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ (by norm_num : (12 : ℚ) ≠ 0), one_smul]
  have h' := mul_eq_one_comm.mp hinv
  apply Matrix.map_injective (f := (f : ℤ → ℚ)) Int.cast_injective
  change (P * F).map f = ((12 : ℤ) • (1 : Mat 48 48)).map f
  rw [Matrix.map_mul, castScale]
  rw [Matrix.mul_smul] at h'
  have he := congrArg ((12 : ℚ) • ·) h'
  simpa only [smul_smul, mul_inv_cancel₀ (by norm_num : (12 : ℚ) ≠ 0), one_smul] using he

private theorem action_pairing : A * P = P * S := by
  have h := congrArg (· * P) action_scale
  rw [Matrix.smul_mul, Matrix.mul_assoc (P * S), frame_pairing, Matrix.mul_smul, mul_one] at h
  exact smul_right_injective _ (by decide : (12 : ℤ) ≠ 0) h

/-- The catalogue row action intertwines with the established signed Paley chart. -/
theorem p48pOrderThree_chart :
    A * P = P * frameAction ((t * u) ^ 2) := by
  rw [map_pow, map_mul, frameAction_t, frameAction_u, ← signedAction_eq]
  exact action_pairing

theorem p48pOrderThree_cube : A ^ 3 = 1 := by
  have hPow (n : ℕ) : A ^ n * P = P * S ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ, Matrix.mul_assoc, action_pairing]
      rw [← Matrix.mul_assoc (A ^ n) P S, ih, Matrix.mul_assoc]
  have h : A ^ 3 * P = P := by rw [hPow, signedAction_cube, mul_one]
  have h' := congrArg (· * F) h
  rw [Matrix.mul_assoc, pairing_frame, Matrix.mul_smul, mul_one] at h'
  exact smul_right_injective _ (by decide : (12 : ℤ) ≠ 0) h'

theorem p48pOrderThree_ne_one : A ≠ 1 := by
  intro h
  have he := congrFun (congrFun h 0) 0
  have hv : A 0 0 ≠ (1 : Mat 48 48) 0 0 := by decide +kernel
  exact hv he

/-- Right multiplication by the catalogue matrix preserves the P48p Gram form. -/
theorem p48pOrderThree_isometry : A * G * Aᵀ = G := by
  apply smul_right_injective (Mat 48 48) (by decide : (12 : ℤ) ≠ 0)
  calc
    _ = (A * P) * (A * P)ᵀ := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc (A * P) Pᵀ,
        Matrix.mul_assoc A P Pᵀ, p48pPairingFrame_mul_transpose, Matrix.mul_smul,
        Matrix.smul_mul]
    _ = (P * S) * (P * S)ᵀ := by rw [action_pairing]
    _ = _ := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc (P * S) Sᵀ,
        Matrix.mul_assoc P S Sᵀ, signedAction_orthogonal, mul_one,
        p48pPairingFrame_mul_transpose]

private def normMatrix : Mat 48 48 := 1 + A + A ^ 2
local notation "N" => normMatrix

private def frameNorm : Mat 48 48 :=
  fun i j => (if i = j then 1 else 0) +
    (if step i = j then sign i else 0) +
    (if step (step i) = j then sign i * sign (step i) else 0)

private theorem frameNorm_eq : frameNorm = 1 + S + S * S := by
  rw [signedAction_sq]
  ext i j
  simp [frameNorm, signedAction, signedFrameMatrix, Matrix.one_apply]

private def orbitRep : Fin 16 → Fin 48 :=
  ![0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 15, 18, 20, 21, 22, 29]

private def orbitRows : Mat 16 48 := fun i j => frameNorm (orbitRep i) j

set_option maxHeartbeats 8000000 in
-- Check the signed orbit factorization row by row.
private theorem frameNorm_factor : orbitRowsᵀ * orbitRows = frameNorm := by
  apply mul_eq_of_dotProductRows
  intro i
  fin_cases i <;> decide +kernel

private theorem norm_scale : (12 : ℤ) • N = P * orbitRowsᵀ * (orbitRows * F) := by
  rw [Matrix.mul_assoc P orbitRowsᵀ, ← Matrix.mul_assoc orbitRowsᵀ,
    frameNorm_factor, frameNorm_eq]
  have hs := congrArg (A * ·) action_scale
  rw [Matrix.mul_smul, ← Matrix.mul_assoc A (P * S), ← Matrix.mul_assoc A P,
    action_pairing, Matrix.mul_assoc P S] at hs
  rw [normMatrix, smul_add, smul_add, pow_two, action_scale, hs, ← pairing_frame]
  simp only [mul_add, add_mul, one_mul, Matrix.mul_assoc]

private theorem norm00_ne_zero : N 0 0 ≠ 0 := by
  have h : (12 : ℤ) * N 0 0 = 96 := by
    change ((12 : ℤ) • N) 0 0 = 96
    rw [norm_scale, Matrix.mul_assoc, ← Matrix.mul_assoc orbitRowsᵀ, frameNorm_factor,
      Matrix.mul_apply, ← dotOfFn_eq]
    have hm (i j : Fin 48) : (frameNorm * F) i j =
        (List.zipWith (· * ·) (List.ofFn (frameNorm i))
          (List.ofFn fun k : Fin 48 => F k j)).sum :=
      (dotOfFn_eq _ _).symm
    simp only [hm]
    decide +kernel
  intro hz
  rw [hz, mul_zero] at h
  exact (by decide : (0 : ℤ) ≠ 96) h

private def minorColumn (i : Fin 16) : Fin 48 :=
  if i.val < 15 then i.castLE (by decide) else 16

private def minorRow (i : Fin 16) : Fin 48 := i.castLE (by decide)

private def adjugateData : Array (Array ℤ) := #[
  #[1797144, 304492, 1460116, -1670568, -551820, 128776, 256704, 55628,
    1042828, 760320, -430616, -551316, 653088, 166780, 1186684, 414632],
  #[-306702, -117086, -419278, 173944, 354210, 119542, 34468, 60726,
    -100924, -274710, -151072, -236922, 89396, 19860, -622, -4806],
  #[-1206552, -186536, -478728, 1029944, -306340, 86792, -235832, 20876,
    -735424, -368060, 464628, 657928, -978004, -143240, -974672, -341556],
  #[47904, 150972, 702706, -208788, -1015220, 332266, -196986, 104098,
    -77652, 182820, 263794, 360094, -835292, -85220, -288656, -119738],
  #[-3562070, -669810, -3353980, 3296240, 1940650, -575580, -192970, -41240,
    -1787840, -1647550, 630230, 724980, -671140, -257100, -2019570, -797460],
  #[-1966258, -197394, -1500662, 1724776, 445890, -107882, -314628, 60454,
    -1083496, -829990, 557112, 598862, -909816, -213760, -1321638, -554774],
  #[2071460, 476980, 1895240, -2031320, -1191400, 427740, -78640, 77720,
    1034920, 959100, -373540, -501040, 464220, 225100, 1328760, 437380],
  #[-779012, -308516, -1871818, 807664, 2271360, -434798, 423358, 8606,
    -159744, -903760, -501982, -816582, 1132976, -29640, 65468, -5486],
  #[-2582502, -151086, -631878, 2384044, -1336790, -87958, -778232, 10426,
    -1729624, -476710, 1578928, 2128178, -2739204, -423540, -2627222, -948506],
  #[-2373060, -506880, -3082140, 2206820, 2533000, -383540, 68240, -15320,
    -1111620, -1545400, -110060, -355660, 415880, -177000, -947860, -390580],
  #[-1329328, -149604, -792792, 1243216, -69160, -116012, -366548, -67236,
    -813436, -346840, 527592, 717392, -776256, -105560, -976508, -412984],
  #[-2272558, -503094, -2389262, 2282576, 1837190, -744382, 33572, -8046,
    -1124896, -1177590, 365712, 436762, -186816, -191760, -1336538, -535174],
  #[-1667914, -458702, -2143046, 1638408, 1917970, -411906, 162776, -22418,
    -807368, -1094170, -73504, -181954, 298672, -138780, -726054, -273242],
  #[3310406, 577358, 2910434, -3028832, -1432330, 315674, 296896, 54622,
    1787472, 1516130, -630484, -764534, 978612, 262120, 2076366, 743118],
  #[-3565338, -589234, -2863782, 3182736, 1227090, -231202, -352608, 34494,
    -1885056, -1582090, 756632, 946782, -1320076, -309060, -2325818, -876514],
  #[-2492150, -366450, -2491250, 2174500, 1335850, -140450, -237100, -38650,
    -1216300, -1219350, 339200, 298050, -311500, -141300, -1263150, -502850]
]

private def adjugate : Mat 16 16 :=
  fun i j => (adjugateData.getD i.val #[]).getD j.val 0

private def columnSelector : Mat 48 16 :=
  fun i j => if minorColumn j = i then 1 else 0

private def rowSelector : Mat 16 48 :=
  fun i j => if minorRow i = j then 1 else 0

private def paddedAdjugate : Mat 48 48 := columnSelector * adjugate * rowSelector

private def leftFrame : Mat 16 16 := fun i j =>
  let r := orbitRep i
  F r (minorColumn j) + sign r * F (step r) (minorColumn j) +
    (sign r * sign (step r)) * F (step (step r)) (minorColumn j)

private def rightFrame : Mat 16 16 := fun i j =>
  let r := orbitRep j
  P (minorRow i) r + P (minorRow i) (step r) * sign r +
    P (minorRow i) (step (step r)) * (sign r * sign (step r))

set_option maxHeartbeats 8000000 in
-- Compare the finite frame products with their three-term formulas.
private theorem leftFrame_eq : (orbitRows * F) * columnSelector = leftFrame := by
  have h : (orbitRows * F).submatrix id minorColumn = leftFrame := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, ← dotOfFn_eq]
    have hr (k : Fin 16) : List.ofFn (fun l : Fin 16 =>
        (List.zipWith (· * ·) (List.ofFn (orbitRows k))
          (List.ofFn fun n : Fin 48 => F n (minorColumn l))).sum) =
        List.ofFn (leftFrame k) := by
      fin_cases k <;> decide +kernel
    exact congrFun (List.ofFn_injective (hr i)) j
  rw [← h]
  ext i j
  simp [Matrix.mul_apply, Matrix.submatrix_apply, columnSelector, mul_ite]

set_option maxHeartbeats 8000000 in
-- Compare the finite pairing products with their three-term formulas.
private theorem rightFrame_eq : rowSelector * (P * orbitRowsᵀ) = rightFrame := by
  have h : (P * orbitRowsᵀ).submatrix minorRow id = rightFrame := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, ← dotOfFn_eq]
    have hr (k : Fin 16) : List.ofFn (fun l : Fin 16 =>
        (List.zipWith (· * ·) (List.ofFn (P (minorRow k)))
          (List.ofFn fun n : Fin 48 => orbitRows l n)).sum) =
        List.ofFn (rightFrame k) := by
      fin_cases k <;> decide +kernel
    exact congrFun (List.ofFn_injective (hr i)) j
  rw [← h]
  ext i j
  simp [Matrix.mul_apply, Matrix.submatrix_apply, rowSelector, ite_mul]

private def leftProduct : Mat 16 16 := fun i j =>
  (List.zipWith (· * ·) (List.ofFn (leftFrame i))
    (List.ofFn fun k : Fin 16 => adjugate k j)).sum

private theorem leftProduct_eq : leftFrame * adjugate = leftProduct :=
  Matrix.ext fun _ _ => (dotOfFn_eq _ _).symm

set_option maxHeartbeats 8000000 in
-- Reduce the 16-by-16 integer sandwich independently in each row.
private theorem small_sandwich :
    (orbitRows * F) * paddedAdjugate * (P * orbitRowsᵀ) =
      ((12 * (-217100) : ℤ) • (1 : Mat 16 16)) := by
  have h : leftProduct * rightFrame = ((12 * (-217100) : ℤ) • (1 : Mat 16 16)) := by
    apply mul_eq_of_dotProductRows
    intro i
    fin_cases i <;> decide +kernel
  rw [← leftProduct_eq, ← leftFrame_eq, ← rightFrame_eq] at h
  simpa only [paddedAdjugate, Matrix.mul_assoc] using h

private theorem adjugate_sandwich : N * paddedAdjugate * N = (-217100 : ℤ) • N := by
  have h : (12 : ℤ) • ((12 : ℤ) • (N * paddedAdjugate * N)) =
      (12 : ℤ) • ((12 : ℤ) • ((-217100 : ℤ) • N)) := by
    calc
      _ = ((12 : ℤ) • N) * paddedAdjugate * ((12 : ℤ) • N) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul]
      _ = (P * orbitRowsᵀ) *
          ((orbitRows * F) * paddedAdjugate * (P * orbitRowsᵀ)) * (orbitRows * F) := by
        rw [norm_scale]
        simp only [Matrix.mul_assoc]
      _ = ((12 * (-217100) : ℤ) • (P * orbitRowsᵀ * (orbitRows * F))) := by
        simp only [small_sandwich, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = _ := by
        rw [← norm_scale]
        simp only [smul_smul] <;> rfl
  exact (smul_right_injective _ (by decide : (12 : ℤ) ≠ 0))
    ((smul_right_injective _ (by decide : (12 : ℤ) ≠ 0)) h)

private theorem normMatrix_sq : N * N = (3 : ℤ) • N := by
  have h2 : A * A = A ^ 2 := (pow_two A).symm
  have h12 : A * A ^ 2 = 1 := by
    rw [← pow_succ', p48pOrderThree_cube]
  have h21 : A ^ 2 * A = 1 := by
    rw [← pow_succ, p48pOrderThree_cube]
  have h22 : A ^ 2 * A ^ 2 = A := by
    rw [← pow_add, show (2 + 2 : ℕ) = 4 by decide, pow_succ, p48pOrderThree_cube, one_mul]
  simp only [normMatrix, add_mul, mul_add, one_mul, mul_one, h2, h12, h21, h22]
  rw [show (3 : ℤ) = 1 + 1 + 1 by decide, add_smul, add_smul, one_smul]
  abel

private def splittingMatrix : Mat 48 48 := paddedAdjugate + (72367 : ℤ) • 1

private theorem norm_split : N * splittingMatrix * N = N := by
  simp only [splittingMatrix, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    adjugate_sandwich, normMatrix_sq, smul_smul, ← add_smul]
  rw [show (-217100 : ℤ) + 72367 * 3 = 1 by decide, one_smul]

/-- The integral rows fixed by the catalogue action are exactly the integral cyclic norms. -/
theorem p48pOrderThree_fixed_is_norm_image (v : Fin 48 → ℤ) :
    v ᵥ* A = v ↔ ∃ x : Fin 48 → ℤ, x ᵥ* (1 + A + A ^ 2) = v := by
  constructor
  · intro hv
    have hvSquare : v ᵥ* (A ^ 2) = v := by
      simp only [pow_two, ← Matrix.vecMul_vecMul, hv]
    have hvNorm : v ᵥ* N = (3 : ℤ) • v := by
      simp only [show (3 : ℤ) = 1 + 1 + 1 by decide, normMatrix, Matrix.vecMul_add,
        Matrix.vecMul_one, hv, hvSquare, add_smul, one_smul]
    have h := congrArg (Matrix.vecMul v) norm_split
    simp only [← Matrix.vecMul_vecMul, hvNorm, Matrix.smul_vecMul] at h
    exact ⟨v ᵥ* splittingMatrix, smul_right_injective _ (by decide : (3 : ℤ) ≠ 0) h⟩
  · rintro ⟨x, hx⟩
    have hCube : A ^ 2 * A = 1 := by
      rw [← pow_succ, p48pOrderThree_cube]
    have hNorm : N * A = N := by
      simp only [normMatrix, add_mul, one_mul, ← pow_two, hCube]
      abel
    change x ᵥ* N = v at hx
    rw [← hx, Matrix.vecMul_vecMul, hNorm]

#print axioms p48pOrderThree_chart
#print axioms p48pOrderThree_cube
#print axioms p48pOrderThree_ne_one
#print axioms p48pOrderThree_isometry
#print axioms p48pOrderThree_fixed_is_norm_image

end D5.S3.VertexAlgebra.Lattice.Orbifold.Paley.P48pNormImageCertificate
