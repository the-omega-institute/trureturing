import D5.S3.Quantum.Analysis.NullConeGravity.HomogeneousArealFlow
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source-equivalent registration for the homogeneous positive radius flow. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.HomogeneousArealFlow

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.HomogeneousArealFlow
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set Filter
open scoped Topology

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature InitialData
    (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ d a => radius d a) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ d : InitialData,
      let observe := R.readout () d
      0 < d.area₀ → 0 < d.radius₀ → 0 < d.reference → 0 < d.coefficient →
        let q := fun a => Real.log (observe a/d.reference)
        let P := fun a => observe a*shape d a
        0 < speed d ∧
        observe d.area₀=d.radius₀ ∧ shape d d.area₀=d.shape₀ ∧
        (∀ a, 0<observe a ↔ threshold d<a) ∧
        (∀ a, 0<a → threshold d<a →
          d.reference*Real.exp (q a)=observe a ∧ P a/observe a=shape d a ∧
          logarithmicCoordinate a (observe a) (shape d a) =
            logarithmicCoordinate d.area₀ d.radius₀ d.shape₀ ∧
          HasDerivAt observe (d.coefficient*a*Real.exp (shape d a)/observe a) a ∧
          HasDerivAt (shape d)
            (d.coefficient*a*Real.exp (shape d a)/(observe a)^2-1/a) a ∧
          HasDerivAt q (d.coefficient*a*Real.exp (shape d a)/(observe a)^2) a ∧
          HasDerivAt P (-(observe a)/a+
            d.coefficient*a*Real.exp (shape d a)*(1+shape d a)/observe a) a) ∧
        (∀ (I : Set ℝ) (q₁ P₁ : ℝ → ℝ),
          IsOpen I → IsPreconnected I → d.area₀∈I →
          (∀ a∈I, 0<a) →
          let R₁ := fun a => d.reference*Real.exp (q₁ a)
          let u₁ := fun a => P₁ a/R₁ a
          R₁ d.area₀=d.radius₀ → u₁ d.area₀=d.shape₀ →
          (∀ a∈I, HasDerivAt q₁ (d.coefficient*a*Real.exp (u₁ a)/(R₁ a)^2) a ∧
            HasDerivAt P₁ (-(R₁ a)/a+
              d.coefficient*a*Real.exp (u₁ a)*(1+u₁ a)/R₁ a) a) →
          ∀ a∈I, logarithmicCoordinate a (R₁ a) (u₁ a) =
            logarithmicCoordinate d.area₀ d.radius₀ d.shape₀ ∧
            R₁ a=observe a ∧ u₁ a=shape d a ∧ threshold d<a) ∧
        observe (threshold d)=0 ∧ ContinuousAt observe (threshold d) ∧
        (∀ extend : ℝ → ℝ, ContinuousAt extend (threshold d) →
          Set.EqOn extend observe (Set.Ioi (threshold d)) →
          extend (threshold d)=0)

private abbrev sample : InitialData := ⟨1,1,0,2,1⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have he := (h sample (by norm_num [sample]) (by norm_num [sample])
    (by norm_num [sample]) (by norm_num [sample])).2.1
  change (0 : ℝ)=1 at he
  norm_num at he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨sample, 1,2,?_⟩
  change radius sample 1 ≠ radius sample 2
  norm_num [sample,radius,speed,logarithmicCoordinate]

def source : Registration arena (type_of% @homogeneous_areal_flow) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨homogeneous_areal_flow, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@homogeneous_areal_flow) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.HomogeneousArealFlow.homogeneous_areal_flow.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.HomogeneousArealFlow.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d a => radius d a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.HomogeneousArealFlow
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.HomogeneousArealFlow
