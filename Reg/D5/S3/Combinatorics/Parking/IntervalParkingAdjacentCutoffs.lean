import D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs
import Reg.Support.UniverseSingleReadout
import LeanInformationAuditInterface.Contract.Registration

/-! A source readout for the derivative in the adjacent-cutoff reconstruction. -/
open PowerSeries
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs
noncomputable section

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Series) (fun _ => Series)

private def actual : Realization signature :=
  realize signature (fun _ _ H => derivative H) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ limit : Nat,
    let F := egf (count limit)
    let G := egf (count (limit+1))
    (∃! H : Series,
      (constantCoeff H = 0 ∧
        R.readout () () H = correction (limit+1) F * H +
          ((correction (limit+1) F - correction limit F) * F⁻¹ - 1)) ∧
      G = (F⁻¹ + H)⁻¹) ∧
    (∃! H : Series,
      (constantCoeff H = 0 ∧
        derivative H = correction limit G * H +
          ((correction (limit+1) G - correction limit G) * G⁻¹ - 1)) ∧
      F = (G⁻¹ - H)⁻¹)

private theorem constant_egf (limit : Nat) : constantCoeff (egf (count limit)) = 1 := by
  simp [egf, ← coeff_zero_eq_constantCoeff_apply, (actual_last_car limit).1]

private theorem constant_correction (j : Nat) (F : Series) :
    constantCoeff (correction j F) = (j : ℚ) * constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [correction]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨H, held, _⟩ := (h 0).1
  have fact := congrArg constantCoeff held.1.2
  simp [rejected, realize, constant_correction, constant_egf, constantCoeff_inv, held.1.1] at fact

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, X, ?_⟩
    change derivative (0 : Series) ≠ derivative X
    simp

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := .str ``result "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => derivative H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs
