import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-!
# Registration of aligned frame existence

The readout measures the factor's real covariance matrix. The law preserves the
spectral, covariance, lower-bound and unit-cap hypotheses and the full frame conclusion.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance
  (Frame exists_frame)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (gramSlice)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance

noncomputable section

private abbrev Factor := Matrix (Fin 5) (Fin 5 × Fin 5) ℝ
private abbrev Spectrum := Fin 5 → ℝ

/-- The first two quaternion directions act as the same planar rotation block twice. -/
private def rotation (a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![a, -b, 0, 0, 0;
     b, a, 0, 0, 0;
     0, 0, a, -b, 0;
     0, 0, b, a, 0;
     0, 0, 0, 0, 0]

private def witness : Factor := fun i p =>
  (![rotation 1 0, rotation 0 1, 0, 0, 0] : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) i p.1 p.2

private def spectrum : Spectrum := ![4, 4, 0, 0, 0]

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Factor)
    (fun _ => Matrix (Fin 5) (Fin 5) ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ G => G * Gᵀ) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => diagonal spectrum) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (G : Factor) (l : Spectrum), Antitone l → R.readout () () G = diagonal l →
    (63 : ℝ) / 16 ≤ l 1 →
    (∀ z : EuclideanSpace ℝ (Fin 5), ‖z‖ = 1 → ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (gramSlice G z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)) → Nonempty (Frame G l)

private theorem witness_antitone : Antitone spectrum := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [spectrum]

private theorem witness_gram : witness * witnessᵀ = diagonal spectrum := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_five, witness, rotation,
      spectrum, Matrix.diagonal_apply]

private theorem witness_lower : (63 : ℝ) / 16 ≤ spectrum 1 := by
  norm_num [spectrum]

private theorem zero_slice (z : EuclideanSpace ℝ (Fin 5)) :
    gramSlice (0 : Factor) z = 0 := by
  ext i j
  change (∑ k : Fin 5, z k * (0 : Factor) k (i, j)) = _
  simp

private theorem zero_no_frame : ¬ Nonempty (Frame 0 spectrum) := by
  rintro ⟨F⟩
  let z : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single 0 1
  have hz : F.pencil z = 0 := by simp [F.aligned z, zero_slice]
  have h := F.energy_eq z
  rw [hz] at h
  norm_num [z, spectrum, Fin.sum_univ_five] at h

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  apply zero_no_frame
  apply h 0 spectrum witness_antitone rfl witness_lower
  intro z _ x y
  rw [zero_slice]
  simp only [zero_mulVec, dotProduct_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), witness, 0, ?_⟩
  change witness * witnessᵀ ≠ (0 : Factor) * (0 : Factor)ᵀ
  simp only [witness_gram, Matrix.transpose_zero, Matrix.mul_zero]
  intro h
  have h₀ := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 0) h
  norm_num [spectrum] at h₀

private abbrev statement : Prop := type_of% @exists_frame

def source : Registration arena statement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_frame, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_frame) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance.exists_frame.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => G * Gᵀ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance

#print axioms Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance.audit

/-!
# Registration of the top-four coefficient window

The observation is the zero extension from the first four coefficient modes
into the five-mode pencil. The reference defect and both conclusions are kept
at their source expressions.
-/

open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance (pad)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (slice_pairing)
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance.TopFour

noncomputable section

private abbrev Factor := Matrix (Fin 5) (Fin 5 × Fin 5) ℝ
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)
private abbrev E₅ := EuclideanSpace ℝ (Fin 5)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => E₄) (fun _ => E₅)

private def actual : Realization signature :=
  realize signature (fun _ _ z => pad z) (fun e => nomatch e)

private def shiftedWindow (z : E₄) : E₅ :=
  WithLp.toLp 2 (Fin.cons 0 z.ofLp)

private def rejected : Realization signature :=
  realize signature (fun _ _ z => shiftedWindow z) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Factor} {l : Fin 5 → ℝ} (F : Frame G l)
    (_hl : Antitone l) (_htop : l 0 ≤ 4)
    (_hbudget : (4 - l 1) + (4 - l 2) + (4 - l 3) ≤ 3 / 16)
    (z : E₄) (_hz : ‖z‖ = 1),
    let B := F.pencil (R.readout () () z)
    let u : ℝ := ∑ i, (1 - F.d i ^ 2)
    let v := 4 - (Bᵀ * B).trace
    0 ≤ v ∧ v ≤ 3 / 16 - 2 * u

/-- The same padded quaternion factor used by the strict fifth-bound audit. -/
private def quaternionSlices : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ := ![
  !![1,  0,  0,  0, 0;
     0, -1,  0,  0, 0;
     0,  0, -1,  0, 0;
     0,  0,  0, -1, 0;
     0,  0,  0,  0, 0],
  !![0,  1,  0,  0, 0;
     1,  0,  0,  0, 0;
     0,  0,  0,  1, 0;
     0,  0, -1,  0, 0;
     0,  0,  0,  0, 0],
  !![0,  0,  1,  0, 0;
     0,  0,  0, -1, 0;
     1,  0,  0,  0, 0;
     0,  1,  0,  0, 0;
     0,  0,  0,  0, 0],
  !![0,  0,  0,  1, 0;
     0,  0,  1,  0, 0;
     0, -1,  0,  0, 0;
     1,  0,  0,  0, 0;
     0,  0,  0,  0, 0],
  0]

private def witnessFactor : Factor := fun k ij => quaternionSlices k ij.1 ij.2

private def witnessSpectrum (i : Fin 5) : ℝ := if i < 4 then 4 else 0

private theorem witness_antitone : Antitone witnessSpectrum := by
  intro i j hij
  by_cases hj : j < 4
  · have hi := hij.trans_lt hj
    simp [witnessSpectrum, hi, hj]
  · simp only [witnessSpectrum, ite_eq_right hj]
    split <;> norm_num

private theorem witness_gram :
    witnessFactor * witnessFactorᵀ = diagonal witnessSpectrum := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessFactor, quaternionSlices, witnessSpectrum, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_five]

private theorem witness_product_sq (x y : Fin 5 → ℝ) :
    (∑ k, (witnessFactor *ᵥ productVector x y) k ^ 2) =
      (∑ i : Fin 4, x i.castSucc ^ 2) * (∑ j : Fin 4, y j.castSucc ^ 2) := by
  simp [mulVec, dotProduct, witnessFactor, quaternionSlices, productVector,
    Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_four]
  ring

private theorem witness_cap (z : E₅) (hz : ‖z‖ = 1) (x y : Fin 5 → ℝ) :
    (x ⬝ᵥ (gramSlice witnessFactor z *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [slice_pairing]
  let v : E₅ := WithLp.toLp 2 (witnessFactor *ᵥ productVector x y)
  have h := abs_real_inner_le_norm z v
  rw [hz, one_mul] at h
  have hsq : (inner ℝ z v) ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h
  apply hsq.trans
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ k, (witnessFactor *ᵥ productVector x y) k ^ 2) ≤ _
  rw [witness_product_sq]
  calc
    _ ≤ ((∑ i : Fin 4, x i.castSucc ^ 2) + x (Fin.last 4) ^ 2) *
        ((∑ j : Fin 4, y j.castSucc ^ 2) + y (Fin.last 4) ^ 2) :=
      mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
        (le_add_of_nonneg_right (sq_nonneg _))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
    _ = _ := by simp only [dotProduct, ← pow_two, Fin.sum_univ_castSucc]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hlower : (63 : ℝ) / 16 ≤ witnessSpectrum 1 := by norm_num [witnessSpectrum]
  obtain ⟨F⟩ := exists_frame witnessFactor witnessSpectrum witness_antitone witness_gram
    hlower witness_cap
  have htop : witnessSpectrum 0 ≤ 4 := by norm_num [witnessSpectrum]
  have hbudget : (4 - witnessSpectrum 1) + (4 - witnessSpectrum 2) +
      (4 - witnessSpectrum 3) ≤ 3 / 16 := by norm_num [witnessSpectrum]
  let z : E₄ := EuclideanSpace.single 3 1
  have hz : ‖z‖ = 1 := by simp [z]
  have hshift : shiftedWindow z = EuclideanSpace.single 4 1 := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : ℝ) = (EuclideanSpace.single 4 1 : E₅) 0
      norm_num
    · change z j = (EuclideanSpace.single 4 1 : E₅) j.succ
      fin_cases j <;> norm_num [z]
  have hzero :
      (∑ i : Fin 5, witnessSpectrum i * ((EuclideanSpace.single 4 1 : E₅) i) ^ 2) = 0 := by
    norm_num [witnessSpectrum, Fin.sum_univ_five]
  have hbad := (h F witness_antitone htop hbudget z hz).2
  change 4 - ((F.pencil (shiftedWindow z))ᵀ * F.pencil (shiftedWindow z)).trace ≤
    3 / 16 - 2 * (∑ i, (1 - F.d i ^ 2)) at hbad
  rw [F.energy_eq (shiftedWindow z), hshift, hzero, sub_zero] at hbad
  linarith only [hbad, F.defect.1]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), EuclideanSpace.single 0 1, 0, ?_⟩
  intro he
  change pad (EuclideanSpace.single 0 (1 : ℝ)) = pad 0 at he
  have h0 := congrArg (fun y : E₅ => y 0) he
  change ((EuclideanSpace.single 0 (1 : ℝ) : E₄) 0) = (0 : E₄) 0 at h0
  simp at h0

private abbrev statement : Prop := type_of% @Frame.transverse_defect

def source : Registration arena statement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Frame.transverse_defect, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Frame.transverse_defect) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance.Frame.transverse_defect.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance.TopFour.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => pad z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance.TopFour

#print axioms Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveAlignedCovariance.TopFour.audit
