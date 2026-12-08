import D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationAngular
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration for the ordered angular coefficient of the scalar trace row. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationAngular
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationAngular

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Vec)
    (fun _ => Vec → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ b => rawAngular b) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let readout : Vec → Vec → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ := R.readout () ()
    ∀ (b c : Vec), lengthSq b ≠ 0 → lengthSq c ≠ 0 → lengthSq (-(b + c)) ≠ 0 →
      (∀ H speedSq x y z : ℂ, readout b c H speedSq x y z =
        angularSymbol b c H speedSq x y z) ∧
      (∀ (H speedSq x y z : ℂ) (μ : ℝ), 0 < μ →
        μ ≤ ‖x‖ → μ ≤ ‖y‖ → μ ≤ ‖z‖ →
        ‖x‖ ≤ ‖y‖ + ‖z‖ → ‖y‖ ≤ ‖z‖ + ‖x‖ → ‖z‖ ≤ ‖x‖ + ‖y‖ →
        ‖readout b c H speedSq x y z‖ ≤ angularEnvelope b c H speedSq x y z μ)

/-- Orthogonal and parallel same-length inputs distinguish the angular coefficient. -/
private theorem angular_witness :
    rawAngular ![3, 0, 0] ![0, 4, 0] 1 (1 / 3) 0 0 0 = 1152 ∧
      rawAngular ![0, 3, 0] ![0, 4, 0] 1 (1 / 3) 0 0 0 = 0 := by
  have sound := marked_radiation_angular
  dsimp only at sound
  constructor
  · rw [(sound _ _ (by norm_num [lengthSq, Matrix.vec3_dotProduct])
      (by norm_num [lengthSq, Matrix.vec3_dotProduct])
      (by norm_num [lengthSq, Matrix.vec3_dotProduct, Pi.add_apply, Pi.neg_apply])).1]
    norm_num [angularSymbol, areaSq, cross_apply, Matrix.vec3_dotProduct, traceSymbol]
  · rw [(sound _ _ (by norm_num [lengthSq, Matrix.vec3_dotProduct])
      (by norm_num [lengthSq, Matrix.vec3_dotProduct])
      (by norm_num [lengthSq, Matrix.vec3_dotProduct, Pi.add_apply, Pi.neg_apply])).1]
    norm_num [angularSymbol, areaSq, cross_apply, Matrix.vec3_dotProduct, traceSymbol]

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let b : Vec := ![3, 0, 0]
  let c : Vec := ![0, 4, 0]
  have hb : lengthSq b ≠ 0 := by norm_num [lengthSq, b, Matrix.vec3_dotProduct]
  have hc : lengthSq c ≠ 0 := by norm_num [lengthSq, c, Matrix.vec3_dotProduct]
  have ha : lengthSq (-(b + c)) ≠ 0 := by
    norm_num [lengthSq, b, c, Matrix.vec3_dotProduct, Pi.add_apply, Pi.neg_apply]
  have h := (law b c hb hc ha).1 1 (1 / 3) 0 0 0
  change (0 : ℂ) = angularSymbol b c 1 (1 / 3) 0 0 0 at h
  have actualLaw := marked_radiation_angular
  dsimp only at actualLaw
  rw [← (actualLaw b c hb hc ha).1, show rawAngular b c 1 (1 / 3) 0 0 0 = 1152
    from angular_witness.1] at h
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ![3, 0, 0], ![0, 3, 0], ?_⟩
  intro hs
  have h := congrArg (fun f : Vec → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ =>
    f ![0, 4, 0] 1 (1 / 3) 0 0 0) hs
  change rawAngular ![3, 0, 0] ![0, 4, 0] 1 (1 / 3) 0 0 0 =
    rawAngular ![0, 3, 0] ![0, 4, 0] 1 (1 / 3) 0 0 0 at h
  rw [angular_witness.1, angular_witness.2] at h
  norm_num at h

def source : Registration arena (type_of% @marked_radiation_angular) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@marked_radiation_angular, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@marked_radiation_angular) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationAngular.marked_radiation_angular.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationAngular.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b => rawAngular b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationAngular
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.MarkedRadiationAngular
