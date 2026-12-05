/- GID: D5/S3/Quantum/AURICOmega/OutputPlane/Klein64OutputPlaneNormalizer
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/OutputPlane/Klein64OutputPlaneNormalizer
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The rational orthogonal normalizer of the Klein64 output plane is a split extension of O(2,Q) by O(4,Q). -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
import D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer

open Klein64TwoSheetPurity Klein64PayloadRotationLift
open private J J_orthogonal intertwine_of_conj radius_eq_of_intertwine
  from D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
open scoped Kronecker Matrix

abbrev PlaneMatrix := Matrix Bool Bool ℚ
abbrev PlaneOrthogonal := Matrix.orthogonalGroup Bool ℚ
abbrev StateOrthogonal := Matrix.orthogonalGroup Index ℚ
abbrev PayloadOrthogonal := Matrix.orthogonalGroup Axis ℚ

/-! ### Coordinates of the output plane

The sheet coordinates are ordered `false, true`. The registered output is the comparison
family of `Klein64PayloadRotationLift` with four payload coordinates; its centered sheet block
at the point `(x, z)` is `sheetBlock z x`. -/

/-- The registered `output x z` is `sheetOutput z x` with four payload coordinates. -/
private theorem output_eq_sheetOutput (x z : ℚ) : output x z = sheetOutput (ι := Axis) z x := by
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases hij : i = j <;> cases s <;> cases t <;>
    simp [output, sheet, sheetOutput, sheetBlock, hij] <;> ring

/-- The first Boolean selects the diagonal payload block and the second its coordinate. -/
private def payloadIndex : Bool × Bool ≃ Axis :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

/-- Two copies of a sheet matrix on the payload diagonal. -/
private def payload (A : PlaneMatrix) : Mat :=
  Matrix.reindexAlgEquiv ℚ ℚ payloadIndex ((1 : PlaneMatrix) ⊗ₖ A)

/-- The coordinate column is `(z, x)`, with `z` at `false`. -/
private def planeCoordinates (z x : ℚ) : Bool → ℚ := fun s => if s then x else z

/-- The registered `output` takes its arguments in the order `x, z`. -/
def planeOutput (v : Bool → ℚ) : State := output (v true) (v false)

/-- The rotation with first column `(c, s)`. -/
private def rotation (c s : ℚ) : PlaneMatrix := c • 1 + s • J

/-- The coordinate reflection `(z, x) ↦ (z, -x)`. -/
private def reflection : PlaneMatrix := sheetBlock 1 0

private theorem rotation_one : rotation 1 0 = 1 := by simp [rotation]

private theorem rotation_mul (c s d t : ℚ) :
    rotation c s * rotation d t = rotation (c*d - s*t) (s*d + c*t) := by
  ext i j
  cases i <;> cases j <;>
    simp [rotation, J, Matrix.mul_apply, Fintype.univ_bool] <;> ring

private theorem rotation_transpose (c s : ℚ) : (rotation c s)ᵀ = rotation c (-s) := by
  ext i j
  cases i <;> cases j <;> simp [rotation, J]

private theorem reflection_sq : reflection * reflection = 1 := by
  ext i j
  cases i <;> cases j <;> norm_num [reflection, sheetBlock, Matrix.mul_apply, Fintype.univ_bool]

private theorem reflection_transpose : reflectionᵀ = reflection := by
  ext i j
  cases i <;> cases j <;> rfl

private theorem reflection_rotation (c s : ℚ) :
    reflection * rotation c s = rotation c (-s) * reflection := by
  ext i j
  cases i <;> cases j <;>
    simp [reflection, rotation, J, sheetBlock, Matrix.mul_apply, Fintype.univ_bool]

private theorem rotation_J (c s : ℚ) :
    rotation c s * J = J * rotation c s := by
  simp [rotation, add_mul, mul_add]

private theorem J_transpose : Jᵀ = -J := by
  ext i j
  cases i <;> cases j <;> norm_num [J]

private theorem J_sq : J * J = -1 := by
  have h := J_orthogonal
  rw [J_transpose, neg_mul] at h
  simpa using congrArg Neg.neg h

private theorem reflection_J :
    reflection * J = -J * reflection := by
  simpa [rotation] using reflection_rotation 0 1

private theorem payload_mul (A C : PlaneMatrix) : payload (A * C) = payload A * payload C := by
  simp only [payload, ← map_mul, ← Matrix.mul_kronecker_mul, one_mul]

private theorem payload_one : payload 1 = 1 := by
  simp [payload]

private theorem neg_kronecker {m n : Type*} (A : Matrix m m ℚ) (C : Matrix n n ℚ) :
    (-A) ⊗ₖ C = -(A ⊗ₖ C) := by
  ext i j
  simp

private theorem kronecker_neg {m n : Type*} (A : Matrix m m ℚ) (C : Matrix n n ℚ) :
    A ⊗ₖ (-C) = -(A ⊗ₖ C) := by
  ext i j
  simp

private theorem payload_neg (A : PlaneMatrix) : payload (-A) = -payload A := by
  simp only [payload, kronecker_neg, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_neg]
  rfl

private theorem payload_transpose (A : PlaneMatrix) : (payload A)ᵀ = payload Aᵀ := by
  simp only [payload, Matrix.coe_reindexAlgEquiv, Matrix.transpose_reindex,
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

/-- A sheet matrix acting identically on every payload coordinate. -/
private def blockLift (A : PlaneMatrix) : State := A ⊗ₖ (1 : Mat)

private theorem blockLift_one : blockLift 1 = 1 := Matrix.one_kronecker_one

private theorem blockLift_mul (A C : PlaneMatrix) :
    blockLift A * blockLift C = blockLift (A * C) := by
  simp only [blockLift, ← Matrix.mul_kronecker_mul, mul_one]

private theorem blockLift_transpose (A : PlaneMatrix) : (blockLift A)ᵀ = blockLift Aᵀ := by
  simp only [blockLift, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

/-! ### The rational section

The symmetric involution `K = J ⊗ (J ⊕ J)` anticommutes with every centered output and
commutes with every lifted rotation, so its two projectors split each rotation lift. -/

private def involution : State := J ⊗ₖ payload J

private theorem involution_transpose : involutionᵀ = involution := by
  simp [involution, ← Matrix.kroneckerMap_transpose, payload_transpose,
    J_transpose, payload_neg, neg_kronecker, kronecker_neg]

private theorem involution_sq : involution * involution = 1 := by
  simp only [involution, ← Matrix.mul_kronecker_mul, ← payload_mul,
    J_sq, payload_neg, payload_one, neg_kronecker, kronecker_neg,
    neg_neg, Matrix.one_kronecker_one]

private def plusProjector : State := (1 / 2 : ℚ) • (1 + involution)
private def minusProjector : State := (1 / 2 : ℚ) • (1 - involution)

private theorem projector_sum : plusProjector + minusProjector = 1 := by
  rw [plusProjector, minusProjector, ← smul_add,
    show (1 + involution) + (1 - involution) = (2 : ℚ) • (1 : State) by
      rw [two_smul]; abel, smul_smul]
  norm_num

private theorem projector_transposes :
    plusProjectorᵀ = plusProjector ∧ minusProjectorᵀ = minusProjector := by
  simp [plusProjector, minusProjector, involution_transpose]

private theorem projector_products :
    plusProjector * plusProjector = plusProjector ∧
    minusProjector * minusProjector = minusProjector ∧
    plusProjector * minusProjector = 0 ∧ minusProjector * plusProjector = 0 := by
  have hpp : (1 + involution) * (1 + involution) = (2 : ℚ) • (1 + involution) := by
    rw [two_smul]
    simp only [add_mul, mul_add, one_mul, mul_one, involution_sq]
    abel
  have hmm : (1 - involution) * (1 - involution) = (2 : ℚ) • (1 - involution) := by
    rw [two_smul]
    simp only [sub_mul, mul_sub, one_mul, mul_one, involution_sq]
    abel
  have hpm : (1 + involution) * (1 - involution) = 0 := by
    simp only [add_mul, mul_sub, one_mul, mul_one, involution_sq]
    abel
  have hmp : (1 - involution) * (1 + involution) = 0 := by
    simp [sub_mul, mul_add, involution_sq, add_comm]
  unfold plusProjector minusProjector
  simp only [smul_mul_assoc, mul_smul_comm, hpp, hmm, hpm, hmp, smul_zero, smul_smul]
  norm_num

private theorem commute_projectors {Q : State} (h : Q * involution = involution * Q) :
    Q * plusProjector = plusProjector * Q ∧ Q * minusProjector = minusProjector * Q := by
  simp [plusProjector, minusProjector,
    mul_add, add_mul, mul_sub, sub_mul, h]

private theorem rotation_commutes (c s : ℚ) :
    blockLift (rotation c s) * involution = involution * blockLift (rotation c s) := by
  simp [blockLift, involution, ← Matrix.mul_kronecker_mul, rotation_J]

/-- The rational lift `P₊ + (R ⊗ I₄) P₋` of a rotation. -/
private def liftRotation (c s : ℚ) : State :=
  plusProjector + blockLift (rotation c s) * minusProjector

/-- The rational lift `F ⊗ (F ⊕ F)` of the coordinate reflection. -/
private def liftReflection : State := reflection ⊗ₖ payload reflection

private theorem liftRotation_one : liftRotation 1 0 = 1 := by
  rw [liftRotation, rotation_one, blockLift_one, one_mul, projector_sum]

private theorem liftRotation_mul (c s d t : ℚ) :
    liftRotation c s * liftRotation d t = liftRotation (c*d - s*t) (s*d + c*t) := by
  obtain ⟨hpp, hmm, hpm, hmp⟩ := projector_products
  obtain ⟨hp, hm⟩ := commute_projectors (rotation_commutes d t)
  unfold liftRotation
  rw [add_mul, mul_add, mul_add]
  simp only [← mul_assoc]
  rw [hpp, ← hp, mul_assoc (blockLift (rotation c s)) minusProjector
    (blockLift (rotation d t)), ← hm]
  simp only [mul_assoc, hpm, hmp, hmm, mul_zero, add_zero, zero_add]
  rw [← mul_assoc, blockLift_mul, rotation_mul]

private theorem liftRotation_transpose (c s : ℚ) :
    (liftRotation c s)ᵀ = liftRotation c (-s) := by
  simp only [liftRotation, Matrix.transpose_add, Matrix.transpose_mul, projector_transposes.1,
    projector_transposes.2, blockLift_transpose, rotation_transpose]
  rw [(commute_projectors (rotation_commutes c (-s))).2]

private theorem liftRotation_orthogonal (c s : ℚ) (h : c ^ 2 + s ^ 2 = 1) :
    (liftRotation c s)ᵀ * liftRotation c s = 1 := by
  rw [liftRotation_transpose, liftRotation_mul, show c*c - -s*s = 1 by nlinarith only [h],
    show -s*c + c*s = 0 by ring, liftRotation_one]

private theorem liftReflection_transpose : liftReflectionᵀ = liftReflection := by
  simp [liftReflection, ← Matrix.kroneckerMap_transpose, payload_transpose,
    reflection_transpose]

private theorem liftReflection_sq : liftReflection * liftReflection = 1 := by
  simp only [liftReflection, ← Matrix.mul_kronecker_mul, ← payload_mul, reflection_sq,
    payload_one, Matrix.one_kronecker_one]

private theorem liftReflection_commutes :
    liftReflection * involution = involution * liftReflection := by
  simp only [liftReflection, involution, ← Matrix.mul_kronecker_mul, ← payload_mul]
  conv_lhs => rw [reflection_J, neg_mul, payload_neg, neg_kronecker,
    kronecker_neg, neg_neg]

private theorem liftReflection_rotation (c s : ℚ) :
    liftReflection * liftRotation c s = liftRotation c (-s) * liftReflection := by
  obtain ⟨hp, hm⟩ := commute_projectors liftReflection_commutes
  have hr : liftReflection * blockLift (rotation c s) =
      blockLift (rotation c (-s)) * liftReflection := by
    simp [liftReflection, blockLift, ← Matrix.mul_kronecker_mul, reflection_rotation]
  simp only [liftRotation, mul_add, add_mul, hp, ← mul_assoc]
  rw [hr, mul_assoc _ liftReflection, hm, mul_assoc]

/-- Conjugation of a state by a rational orthogonal matrix. -/
def conjugate (Q : StateOrthogonal) (M : State) : State := (Q : State) * M * (Q : State)ᵀ

private theorem conjugate_mul (Q T : StateOrthogonal) (M : State) :
    conjugate (Q * T) M = conjugate Q (conjugate T M) := by
  simp [conjugate, Matrix.transpose_mul, mul_assoc]

private theorem conjugate_one (M : State) : conjugate 1 M = M := by
  simp [conjugate]

private theorem output_decompose (x z : ℚ) :
    output x z = (1 / 8 : ℚ) • (1 + blockLift (sheetBlock z x)) := by
  rw [output_eq_sheetOutput, sheetOutput, Matrix.add_kronecker, Matrix.one_kronecker_one,
    blockLift]
  congr 1
  norm_num

private theorem output_intertwine {Q : State} {x z x' z' : ℚ}
    (h : Q * blockLift (sheetBlock z x) = blockLift (sheetBlock z' x') * Q) :
    Q * output x z = output x' z' * Q := by
  simp [output_decompose, mul_add, add_mul, h]

private theorem B_anticommutes (x z : ℚ) :
    blockLift (sheetBlock z x) * involution = -(involution * blockLift (sheetBlock z x)) := by
  have hj : sheetBlock z x * J = -(J * sheetBlock z x) := by
    ext i j
    cases i <;> cases j <;>
      simp [sheetBlock, J, Matrix.mul_apply, Fintype.univ_bool]
  simp [blockLift, involution, ← Matrix.mul_kronecker_mul, hj, neg_kronecker]

private theorem B_swaps_projectors (x z : ℚ) :
    plusProjector * blockLift (sheetBlock z x) = blockLift (sheetBlock z x) * minusProjector ∧
    minusProjector * blockLift (sheetBlock z x) = blockLift (sheetBlock z x) * plusProjector := by
  have h := B_anticommutes x z
  simp [plusProjector, minusProjector,
    add_mul, mul_add, h, sub_eq_add_neg]

private theorem liftRotation_output (c s x z : ℚ) (h : c ^ 2 + s ^ 2 = 1) :
    liftRotation c s * output x z * (liftRotation c s)ᵀ =
      output (s*z + c*x) (c*z - s*x) := by
  have hleft : rotation c s * sheetBlock z x = sheetBlock (c*z - s*x) (s*z + c*x) := by
    ext i j
    cases i <;> cases j <;>
      simp [rotation, sheetBlock, J, Matrix.mul_apply, Fintype.univ_bool] <;> ring
  have hright : sheetBlock (c*z - s*x) (s*z + c*x) * rotation c s = sheetBlock z x := by
    ext i j
    cases i <;> cases j <;>
      simp [rotation, sheetBlock, J, Matrix.mul_apply, Fintype.univ_bool] <;>
      first | linear_combination x * h | linear_combination -z * h | linear_combination z * h
  have hi : liftRotation c s * blockLift (sheetBlock z x) =
      blockLift (sheetBlock (c*z - s*x) (s*z + c*x)) * liftRotation c s := by
    obtain ⟨hp, hm⟩ := B_swaps_projectors x z
    rw [liftRotation, add_mul, mul_add, hp, mul_assoc, hm,
      ← mul_assoc, blockLift_mul, hleft, ← mul_assoc, blockLift_mul, hright, add_comm]
  rw [output_intertwine hi, mul_assoc, mul_eq_one_comm.mp (liftRotation_orthogonal c s h),
    mul_one]

private theorem liftReflection_output (x z : ℚ) :
    liftReflection * output x z * liftReflectionᵀ = output (-x) z := by
  have hF : reflection * sheetBlock z x = sheetBlock z (-x) * reflection := by
    ext i j
    cases i <;> cases j <;>
      simp [reflection, sheetBlock, Matrix.mul_apply, Fintype.univ_bool]
  have hi : liftReflection * blockLift (sheetBlock z x) =
      blockLift (sheetBlock z (-x)) * liftReflection := by
    simp [liftReflection, blockLift, ← Matrix.mul_kronecker_mul, hF]
  rw [output_intertwine hi, mul_assoc, liftReflection_transpose, liftReflection_sq, mul_one]

private theorem rotation_orthogonal (c s : ℚ) (h : c ^ 2 + s ^ 2 = 1) :
    (rotation c s)ᵀ * rotation c s = 1 := by
  rw [rotation_transpose, rotation_mul, show c*c - -s*s = 1 by nlinarith only [h],
    show -s*c + c*s = 0 by ring, rotation_one]

/-- Every rational orthogonal two-by-two matrix is a rotation or a rotation after the
reflection. -/
private theorem plane_decomposition (A : PlaneMatrix) (hA : Aᵀ * A = 1) :
    ∃ c s : ℚ, c ^ 2 + s ^ 2 = 1 ∧
      (A = rotation c s ∨ A = rotation c s * reflection) := by
  let c := A false false
  let s := A true false
  let b := A false true
  let d := A true true
  have column (i j : Bool) := congrArg (fun M : PlaneMatrix => M i j) hA
  have hc : c ^ 2 + s ^ 2 = 1 := by
    simpa [c, s, Matrix.mul_apply, Fintype.univ_bool, pow_two, add_comm] using column false false
  have hd : b ^ 2 + d ^ 2 = 1 := by
    simpa [b, d, Matrix.mul_apply, Fintype.univ_bool, pow_two, add_comm] using column true true
  have ho : c*b + s*d = 0 := by
    simpa [c, s, b, d, Matrix.mul_apply, Fintype.univ_bool, add_comm] using column false true
  let e := c*d - s*b
  have he : e ^ 2 = 1 := by
    calc
      e ^ 2 = (c ^ 2 + s ^ 2)*(b ^ 2 + d ^ 2) - (c*b + s*d) ^ 2 := by dsimp [e]; ring
      _ = 1 := by rw [hc, hd, ho]; norm_num
  have hb : b = -s*e := by
    change b = -s * (c*d - s*b)
    linear_combination -b * hc + c * ho
  have hd' : d = c*e := by
    change d = c * (c*d - s*b)
    linear_combination -d * hc + s * ho
  refine ⟨c, s, hc, ?_⟩
  have hsign : e = 1 ∨ e = -1 := by
    apply mul_eq_zero.mp (show (e - 1)*(e + 1) = 0 by nlinarith only [he])
      |>.imp (fun h => sub_eq_zero.mp h) (fun h => eq_neg_of_add_eq_zero_left h)
  have matrix_eq (b' d' : ℚ) (hb' : b = b') (hd'' : d = d') :
      A = (fun i j => if j then (if i then d' else b') else (if i then s else c)) := by
    ext i j
    cases i <;> cases j <;> first | rfl | exact hb' | exact hd''
  rcases hsign with hn | hn
  · left
    rw [matrix_eq (-s) c (by simpa [hn] using hb) (by simpa [hn] using hd')]
    ext i j
    cases i <;> cases j <;> simp [rotation, J]
  · right
    rw [matrix_eq s (-c) (by simpa [hn] using hb) (by simpa [hn] using hd')]
    ext i j
    cases i <;> cases j <;>
      simp [rotation, J, reflection, sheetBlock, Matrix.mul_apply, Fintype.univ_bool]

private def liftMatrix (A : PlaneMatrix) : State :=
  let c := A false false
  let s := A true false
  if A = rotation c s then liftRotation c s else liftRotation c s * liftReflection

private theorem liftMatrix_rotation (c s : ℚ) :
    liftMatrix (rotation c s) = liftRotation c s := by
  have hc : rotation c s false false = c := by simp [rotation, J]
  have hs : rotation c s true false = s := by simp [rotation, J]
  simp [liftMatrix, hc, hs]

private theorem liftMatrix_reflected (c s : ℚ) (h : c ^ 2 + s ^ 2 = 1) :
    liftMatrix (rotation c s * reflection) = liftRotation c s * liftReflection := by
  have hc : (rotation c s * reflection) false false = c := by
    simp [rotation, J, reflection, sheetBlock, Matrix.mul_apply, Fintype.univ_bool]
  have hs : (rotation c s * reflection) true false = s := by
    simp [rotation, J, reflection, sheetBlock, Matrix.mul_apply, Fintype.univ_bool]
  have hne : rotation c s * reflection ≠ rotation c s := by
    intro he
    have hf := congrArg ((rotation c s)ᵀ * ·) he
    rw [← mul_assoc, rotation_orthogonal c s h, one_mul] at hf
    have hentry := congrArg (fun M : PlaneMatrix => M true true) hf
    norm_num [reflection, sheetBlock] at hentry
  simp [liftMatrix, hc, hs, hne]

private theorem circle_mul (c s d t : ℚ) (h : c ^ 2 + s ^ 2 = 1) (k : d ^ 2 + t ^ 2 = 1) :
    (c*d - s*t) ^ 2 + (s*d+c*t) ^ 2 = 1 := by
  calc
    _ = (c ^ 2+s ^ 2)*(d ^ 2+t ^ 2) := by ring
    _ = 1 := by rw [h, k, mul_one]

private theorem liftMatrix_mul (A C : PlaneOrthogonal) :
    liftMatrix ((A : PlaneMatrix) * (C : PlaneMatrix)) =
      liftMatrix A * liftMatrix C := by
  obtain ⟨c, s, hc, hA⟩ :=
    plane_decomposition A ((Matrix.mem_orthogonalGroup_iff' _ _).mp A.property)
  obtain ⟨d, t, hd, hC⟩ :=
    plane_decomposition C ((Matrix.mem_orthogonalGroup_iff' _ _).mp C.property)
  have hn : d ^ 2 + (-t) ^ 2 = 1 := by simpa using hd
  rcases hA with hA | hA <;> rcases hC with hC | hC
  · rw [hA, hC, rotation_mul, liftMatrix_rotation, liftMatrix_rotation,
      liftMatrix_rotation, liftRotation_mul]
  · simp only [hA, hC, ← mul_assoc, rotation_mul, liftMatrix_rotation,
      liftMatrix_reflected _ _ hd, liftMatrix_reflected _ _ (circle_mul c s d t hc hd),
      liftRotation_mul]
  · rw [hA, hC, mul_assoc, reflection_rotation, ← mul_assoc, rotation_mul,
      liftMatrix_reflected _ _ (circle_mul c s d (-t) hc hn), liftMatrix_reflected _ _ hc,
      liftMatrix_rotation, mul_assoc, liftReflection_rotation, ← mul_assoc, liftRotation_mul]
  · rw [hA, hC, liftMatrix_reflected _ _ hc, liftMatrix_reflected _ _ hd]
    have planeCancel : reflection * (rotation d t * reflection) = rotation d (-t) := by
      rw [← mul_assoc, reflection_rotation, mul_assoc, reflection_sq, mul_one]
    have liftCancel : liftReflection * (liftRotation d t * liftReflection) =
        liftRotation d (-t) := by
      rw [← mul_assoc, liftReflection_rotation, mul_assoc, liftReflection_sq, mul_one]
    rw [mul_assoc, planeCancel, mul_assoc, liftCancel,
      rotation_mul, liftMatrix_rotation, liftRotation_mul]

/-- The rational group homomorphism lifting the full orthogonal coordinate group. -/
private def sectionLift : PlaneOrthogonal →* StateOrthogonal where
  toFun A := ⟨liftMatrix A, (Matrix.mem_orthogonalGroup_iff' _ _).mpr (by
    obtain ⟨c, s, hc, hA | hA⟩ :=
      plane_decomposition A ((Matrix.mem_orthogonalGroup_iff' _ _).mp A.property)
    · rw [hA, liftMatrix_rotation, liftRotation_orthogonal c s hc]
    · rw [hA, liftMatrix_reflected _ _ hc, Matrix.transpose_mul, mul_assoc,
        ← mul_assoc (liftRotation c s)ᵀ, liftRotation_orthogonal c s hc, one_mul,
        liftReflection_transpose, liftReflection_sq])⟩
  map_one' := Subtype.ext (by
    change liftMatrix 1 = 1
    rw [← rotation_one, liftMatrix_rotation, liftRotation_one])
  map_mul' A C := Subtype.ext (liftMatrix_mul A C)

private theorem rotation_mulVec (c s : ℚ) (v : Bool → ℚ) :
    rotation c s *ᵥ v = planeCoordinates (c*v false - s*v true) (s*v false + c*v true) := by
  funext i
  cases i <;>
    simp [rotation, J, planeCoordinates, Matrix.mulVec, dotProduct,
      Fintype.univ_bool] <;> ring

private theorem reflection_mulVec (v : Bool → ℚ) :
    reflection *ᵥ v = planeCoordinates (v false) (-v true) := by
  funext i
  cases i <;>
    simp [reflection, sheetBlock, planeCoordinates, Matrix.mulVec, dotProduct, Fintype.univ_bool]

/-- Conjugation by the section acts on every output by the given coordinate matrix. -/
private theorem sectionLift_output (A : PlaneOrthogonal) (v : Bool → ℚ) :
    conjugate (sectionLift A) (planeOutput v) = planeOutput ((A : PlaneMatrix) *ᵥ v) := by
  obtain ⟨c, s, h, hA | hA⟩ :=
    plane_decomposition A ((Matrix.mem_orthogonalGroup_iff' _ _).mp A.property)
  · change liftMatrix A * planeOutput v * (liftMatrix A)ᵀ = _
    rw [hA, liftMatrix_rotation, rotation_mulVec]
    exact liftRotation_output c s (v true) (v false) h
  · change liftMatrix A * planeOutput v * (liftMatrix A)ᵀ = _
    rw [hA, liftMatrix_reflected _ _ h, Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec, reflection_mulVec, rotation_mulVec]
    calc
      _ = liftRotation c s * (liftReflection * planeOutput v * liftReflectionᵀ) *
          (liftRotation c s)ᵀ := by simp only [mul_assoc]
      _ = _ := by
        rw [planeOutput, liftReflection_output, liftRotation_output _ _ _ _ h]
        rfl

/-! ### The induced coordinate action -/

private def translation (v : Bool → ℚ) : State := blockLift (sheetBlock (v false) (v true))

private def basisVector (j : Bool) : Bool → ℚ := Pi.single j 1

private theorem translation_basis (v : Bool → ℚ) :
    translation v = v false • translation (basisVector false) +
      v true • translation (basisVector true) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  cases i <;> cases j <;>
    simp [translation, basisVector, blockLift, sheetBlock]

private def readCoordinate (M : State) (i : Bool) : ℚ := M (false, 0) (i, 0)

private theorem read_translation (v : Bool → ℚ) : readCoordinate (translation v) = v := by
  funext i
  cases i <;> simp [readCoordinate, translation, blockLift, sheetBlock]

private theorem planeOutput_decompose (v : Bool → ℚ) :
    planeOutput v = (1 / 8 : ℚ) • (1 + translation v) :=
  output_decompose (v true) (v false)

private theorem planeOutput_injective : Function.Injective planeOutput := by
  intro v w h
  have ht : translation v = translation w := by
    simp only [planeOutput_decompose] at h
    exact add_left_cancel (smul_right_injective State (by norm_num : (1 / 8 : ℚ) ≠ 0) h)
  simpa only [read_translation] using congrArg readCoordinate ht

private theorem conjugate_translation_iff (Q : StateOrthogonal) (v w : Bool → ℚ) :
    conjugate Q (planeOutput v) = planeOutput w ↔
      conjugate Q (translation v) = translation w := by
  have hQ := (Matrix.mem_orthogonalGroup_iff _ _).mp Q.property
  simp only [planeOutput_decompose]
  rw [show conjugate Q ((1 / 8 : ℚ) • (1 + translation v)) =
      (1 / 8 : ℚ) • (1 + conjugate Q (translation v)) by
    simp only [conjugate, mul_smul_comm, smul_mul_assoc, add_mul, mul_add, mul_one, hQ]]
  exact ⟨fun h => add_left_cancel (smul_right_injective State (by norm_num : (1 / 8 : ℚ) ≠ 0) h),
    fun h => by rw [h]⟩

private def coordinateMatrix (Q : StateOrthogonal) : PlaneMatrix :=
  fun i j => readCoordinate (conjugate Q (translation (basisVector j))) i

private theorem coordinateMatrix_mulVec (Q : StateOrthogonal) (v : Bool → ℚ) :
    coordinateMatrix Q *ᵥ v = readCoordinate (conjugate Q (translation v)) := by
  rw [translation_basis]
  funext i
  simp [coordinateMatrix, readCoordinate, conjugate, Matrix.mulVec, dotProduct,
    Fintype.univ_bool, mul_add, add_mul]
  ring

private theorem coordinateMatrix_action (Q : StateOrthogonal)
    (h : ∀ v, ∃ w, conjugate Q (planeOutput v) = planeOutput w) (v : Bool → ℚ) :
    conjugate Q (planeOutput v) = planeOutput (coordinateMatrix Q *ᵥ v) := by
  obtain ⟨w, hw⟩ := h v
  rw [coordinateMatrix_mulVec, (conjugate_translation_iff Q v w).mp hw, read_translation]
  exact hw

private theorem coordinateMatrix_orthogonal (Q : StateOrthogonal)
    (h : ∀ v, ∃ w, conjugate Q (planeOutput v) = planeOutput w) :
    (coordinateMatrix Q)ᵀ * coordinateMatrix Q = 1 := by
  let A := coordinateMatrix Q
  have norm_eq (v : Bool → ℚ) :
      (A *ᵥ v) false ^ 2 + (A *ᵥ v) true ^ 2 = v false ^ 2 + v true ^ 2 := by
    have hQ := (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.property
    have hconj : (Q : State) * sheetOutput (ι := Axis) (v false) (v true) * (Q : State)ᵀ =
        sheetOutput (ι := Axis) ((A *ᵥ v) false) ((A *ᵥ v) true) := by
      simpa only [conjugate, planeOutput, output_eq_sheetOutput] using
        coordinateMatrix_action Q h v
    have hpos : 0 < Fintype.card Axis := by decide
    exact radius_eq_of_intertwine (ι := Axis) hpos hQ
      (intertwine_of_conj (ι := Axis) hpos hQ hconj)
  have col₀ := norm_eq (planeCoordinates 1 0)
  have col₁ := norm_eq (planeCoordinates 0 1)
  have addCols := norm_eq (planeCoordinates 1 1)
  simp [Matrix.mulVec, dotProduct, Fintype.univ_bool, planeCoordinates] at col₀ col₁ addCols
  change Aᵀ * A = 1
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, Fintype.univ_bool] <;>
    nlinarith only [col₀, col₁, addCols]

/-- The rational orthogonal matrices whose conjugation maps the affine output plane
into itself. -/
def normalizer : Subgroup StateOrthogonal where
  carrier := {Q | ∀ v, ∃ w, conjugate Q (planeOutput v) = planeOutput w}
  one_mem' v := ⟨v, conjugate_one _⟩
  mul_mem' {Q T} hQ hT v := by
    obtain ⟨w, hw⟩ := hT v
    obtain ⟨u, hu⟩ := hQ w
    exact ⟨u, by rw [conjugate_mul, hw, hu]⟩
  inv_mem' {Q} hQ v := by
    let A : PlaneOrthogonal :=
      ⟨coordinateMatrix Q, (Matrix.mem_orthogonalGroup_iff' _ _).mpr
        (coordinateMatrix_orthogonal Q hQ)⟩
    refine ⟨(A⁻¹ : PlaneOrthogonal).val *ᵥ v, ?_⟩
    have hAv : (A : PlaneMatrix) *ᵥ ((A⁻¹ : PlaneOrthogonal).val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← show ((A * A⁻¹ : PlaneOrthogonal) : PlaneMatrix) =
        (A : PlaneMatrix) * (A⁻¹ : PlaneOrthogonal).val from rfl, mul_inv_cancel,
        Matrix.UnitaryGroup.one_val, Matrix.one_mulVec]
    have hAct := coordinateMatrix_action Q hQ ((A⁻¹ : PlaneOrthogonal).val *ᵥ v)
    rw [hAv] at hAct
    rw [← hAct, ← conjugate_mul, inv_mul_cancel, conjugate_one]

private theorem mem_normalizer_iff_image (Q : StateOrthogonal) :
    Q ∈ normalizer ↔ conjugate Q '' Set.range planeOutput = Set.range planeOutput := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      obtain ⟨w, hw⟩ := h v
      exact ⟨w, hw.symm⟩
    · rintro _ ⟨v, rfl⟩
      have hInv := normalizer.inv_mem h
      obtain ⟨w, hw⟩ := hInv v
      exact ⟨_, ⟨w, rfl⟩, by rw [← hw, ← conjugate_mul, mul_inv_cancel, conjugate_one]⟩
  · intro h v
    have hi : conjugate Q (planeOutput v) ∈ conjugate Q '' Set.range planeOutput :=
      ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [h] at hi
    obtain ⟨w, hw⟩ := hi
    exact ⟨w, hw.symm⟩

/-- The action of a normalizer element on the coordinate column `(z, x)`. -/
def planeAction : normalizer →* PlaneOrthogonal where
  toFun Q := ⟨coordinateMatrix Q.val, (Matrix.mem_orthogonalGroup_iff' _ _).mpr
    (coordinateMatrix_orthogonal Q.val Q.property)⟩
  map_one' := by
    apply Subtype.ext (Matrix.ext_iff_mulVec.mpr fun v => ?_)
    apply planeOutput_injective
    change planeOutput (coordinateMatrix 1 *ᵥ v) = planeOutput ((1 : PlaneMatrix) *ᵥ v)
    rw [← coordinateMatrix_action _ normalizer.one_mem v,
      Matrix.one_mulVec, conjugate_one]
  map_mul' Q T := by
    apply Subtype.ext (Matrix.ext_iff_mulVec.mpr fun v => ?_)
    apply planeOutput_injective
    change planeOutput (coordinateMatrix (Q.val * T.val) *ᵥ v) =
      planeOutput ((coordinateMatrix Q.val * coordinateMatrix T.val) *ᵥ v)
    rw [← coordinateMatrix_action _ (normalizer.mul_mem Q.property T.property) v,
      conjugate_mul, coordinateMatrix_action _ T.property,
      coordinateMatrix_action _ Q.property, Matrix.mulVec_mulVec]

private theorem planeAction_output (Q : normalizer) (v : Bool → ℚ) :
    conjugate Q.val (planeOutput v) = planeOutput ((planeAction Q : PlaneMatrix) *ᵥ v) :=
  coordinateMatrix_action Q.val Q.property v

/-- The projector construction lands in the output-plane normalizer. -/
def normalizerSection : PlaneOrthogonal →* normalizer where
  toFun A := ⟨sectionLift A, fun v => ⟨_, sectionLift_output A v⟩⟩
  map_one' := Subtype.ext (map_one sectionLift)
  map_mul' A C := Subtype.ext (map_mul sectionLift A C)

private theorem planeAction_section :
    planeAction.comp normalizerSection = MonoidHom.id PlaneOrthogonal := by
  ext A : 1
  apply Subtype.ext (Matrix.ext_iff_mulVec.mpr fun v => ?_)
  apply planeOutput_injective
  change planeOutput ((planeAction (normalizerSection A) : PlaneMatrix) *ᵥ v) =
    planeOutput ((A : PlaneMatrix) *ᵥ v)
  rw [← planeAction_output]
  exact sectionLift_output A v

private theorem samePayload_injective :
    Function.Injective (fun V : Mat => (1 : PlaneMatrix) ⊗ₖ V) := by
  intro V W h
  ext i j
  simpa using congrArg (fun M : State => M (false, i) (false, j)) h

private theorem commute_translation_of_fixes (Q : StateOrthogonal) (v : Bool → ℚ)
    (h : conjugate Q (planeOutput v) = planeOutput v) :
    (Q : State) * translation v = translation v * Q := by
  have ht := (conjugate_translation_iff Q v v).mp h
  have hQ := (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.property
  have hmul := congrArg (· * (Q : State)) ht
  simpa [conjugate, mul_assoc, hQ] using hmul

private theorem mul_blockLift_apply (Q : State) (A : PlaneMatrix) (i j : Bool) (k l : Axis) :
    (Q * blockLift A) (i, k) (j, l) = ∑ b : Bool, Q (i, k) (b, l) * A b j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, blockLift, Matrix.one_apply,
    mul_ite, Finset.sum_ite_eq']

private theorem blockLift_mul_apply (A : PlaneMatrix) (Q : State) (i j : Bool) (k l : Axis) :
    (blockLift A * Q) (i, k) (j, l) = ∑ b : Bool, A i b * Q (b, k) (j, l) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, blockLift, Matrix.one_apply,
    ite_mul, Finset.sum_ite_eq]

private theorem equal_payload_of_fixes (Q : StateOrthogonal)
    (h : ∀ v, conjugate Q (planeOutput v) = planeOutput v) :
    ∃ V : Mat, (Q : State) = (1 : PlaneMatrix) ⊗ₖ V := by
  have hz := commute_translation_of_fixes Q (planeCoordinates 1 0) (h _)
  have hx := commute_translation_of_fixes Q (planeCoordinates 0 1) (h _)
  change (Q : State) * blockLift (sheetBlock 1 0) = blockLift (sheetBlock 1 0) * Q at hz
  change (Q : State) * blockLift (sheetBlock 0 1) = blockLift (sheetBlock 0 1) * Q at hx
  let V : Mat := fun k l => Q (false, k) (false, l)
  refine ⟨V, ?_⟩
  ext ⟨i, k⟩ ⟨j, l⟩
  have upper := congrArg (fun M : State => M (false, k) (true, l)) hz
  have lower := congrArg (fun M : State => M (true, k) (false, l)) hz
  have diagonal := congrArg (fun M : State => M (false, k) (true, l)) hx
  simp [mul_blockLift_apply, blockLift_mul_apply, Fintype.univ_bool, sheetBlock]
    at upper lower diagonal
  have upperZero : Q (false, k) (true, l) = 0 := by linarith only [upper]
  have lowerZero : Q (true, k) (false, l) = 0 := by linarith only [lower]
  change (Q : State) (i, k) (j, l) = (1 : PlaneMatrix) i j * V k l
  cases i <;> cases j <;> simp [V, upperZero, lowerZero, ← diagonal]

/-- The embedding `V ↦ I₂ ⊗ V` of the payload orthogonal group. -/
def payloadEmbedding : PayloadOrthogonal →* normalizer where
  toFun V := by
    let Q : State := (1 : PlaneMatrix) ⊗ₖ (V : Mat)
    have hQ : Qᵀ * Q = 1 := by
      simp only [Q, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
        ← Matrix.mul_kronecker_mul, one_mul,
        (Matrix.mem_orthogonalGroup_iff' _ _).mp V.property, Matrix.one_kronecker_one]
    let U : StateOrthogonal := ⟨Q, (Matrix.mem_orthogonalGroup_iff' _ _).mpr hQ⟩
    refine ⟨U, fun v => ⟨v, (conjugate_translation_iff U v v).mpr ?_⟩⟩
    have commute : Q * translation v = translation v * Q := by
      simp [Q, translation, blockLift, ← Matrix.mul_kronecker_mul]
    change Q * translation v * Qᵀ = translation v
    rw [commute, mul_assoc, mul_eq_one_comm.mp hQ, mul_one]
  map_one' := Subtype.ext (Subtype.ext Matrix.one_kronecker_one)
  map_mul' V W := Subtype.ext (Subtype.ext (by
    change (1 : PlaneMatrix) ⊗ₖ ((V : Mat) * (W : Mat)) =
      ((1 : PlaneMatrix) ⊗ₖ (V : Mat)) * ((1 : PlaneMatrix) ⊗ₖ (W : Mat))
    simp only [← Matrix.mul_kronecker_mul, one_mul]))

private theorem payloadEmbedding_injective : Function.Injective payloadEmbedding := by
  intro V W h
  apply Subtype.ext
  exact samePayload_injective (congrArg (fun Q : normalizer => (Q.val : State)) h)

private theorem planeAction_eq_one_iff (Q : normalizer) :
    planeAction Q = 1 ↔ ∃ V : PayloadOrthogonal, payloadEmbedding V = Q := by
  constructor
  · intro h
    have fixes (v : Bool → ℚ) : conjugate Q.val (planeOutput v) = planeOutput v := by
      rw [planeAction_output, h, Matrix.UnitaryGroup.one_val, Matrix.one_mulVec]
    obtain ⟨V, hV⟩ := equal_payload_of_fixes Q.val fixes
    have hQ := (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.val.property
    rw [hV, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.one_kronecker_one] at hQ
    refine ⟨⟨V, (Matrix.mem_orthogonalGroup_iff' _ _).mpr (samePayload_injective hQ)⟩,
      Subtype.ext (Subtype.ext hV.symm)⟩
  · rintro ⟨V, rfl⟩
    apply Subtype.ext (Matrix.ext_iff_mulVec.mpr fun v => ?_)
    apply planeOutput_injective
    rw [← planeAction_output, Matrix.UnitaryGroup.one_val, Matrix.one_mulVec]
    apply (conjugate_translation_iff _ v v).mpr
    change (((1 : PlaneMatrix) ⊗ₖ (V : Mat)) * translation v) *
      ((1 : PlaneMatrix) ⊗ₖ (V : Mat))ᵀ = translation v
    simp [translation, blockLift, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
      (Matrix.mem_orthogonalGroup_iff _ _).mp V.property]

/-- The normalizer of the affine output plane is its setwise stabilizer, it acts on the
coordinate column `(z, x)` through `planeAction`, and this action is a split surjection onto
the rational orthogonal group of the plane whose kernel is the image of the injective
payload embedding `V ↦ I₂ ⊗ V`. -/
theorem output_plane_split :
    (∀ Q : StateOrthogonal,
      Q ∈ normalizer ↔ conjugate Q '' Set.range planeOutput = Set.range planeOutput) ∧
    (∀ (Q : normalizer) (v : Bool → ℚ),
      conjugate Q.val (planeOutput v) = planeOutput ((planeAction Q : PlaneMatrix) *ᵥ v)) ∧
    Function.Injective payloadEmbedding ∧
    planeAction.ker = payloadEmbedding.range ∧
    planeAction.comp normalizerSection = MonoidHom.id PlaneOrthogonal := by
  refine ⟨mem_normalizer_iff_image, planeAction_output, payloadEmbedding_injective, ?_,
    planeAction_section⟩
  ext Q
  exact planeAction_eq_one_iff Q

end D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer
