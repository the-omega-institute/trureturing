import D5.S3.Geometry.Lorentz.RadialWardTide
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Erasing the wave-radius dependence erases the exact incoming sign boundary. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.RadialWardTide
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.RadialWardTide

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ R => 2 * R) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (M : Realization signature) : Prop :=
  ∀ R cutoff : ℝ, 0 < R →
    let boundary := M.readout () () R
    kernelLaw R cutoff ↔ cutoff = boundary

private abbrev arena : Arena := ⟨signature, law⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have erasedLaw := bad 1 0 (by norm_num)
  change kernelLaw 1 0 ↔ (0 : ℝ) = 0 at erasedLaw
  have contradiction := (radial_ward_tide_enclosure 1 0 (by norm_num)).mp
    (erasedLaw.mpr rfl)
  norm_num at contradiction

def source : Registration arena (type_of% @radial_ward_tide_enclosure) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radial_ward_tide_enclosure, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 1, 2, ?_⟩
    change (2 : ℝ) * 1 ≠ 2 * 2
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radial_ward_tide_enclosure) (Realization signature) Unit Unit where
  unitName := `RadialWardTide.radial_ward_tide_enclosure.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.RadialWardTide.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ R => 2 * R) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.RadialWardTide
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.RadialWardTide
