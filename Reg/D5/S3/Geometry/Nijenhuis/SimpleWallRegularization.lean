import D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

noncomputable section
open Polynomial
open _root_.D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
open LeanInformationAudit
private abbrev Parameters := (Σ _ : ℝ[X], ℝ)
private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Parameters (fun _ => Phase) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ b s =>
    fderiv ℝ (fun z : Phase => liftedIntegral b.1 b.2 z.1.1 z.2.1) s
      (hamiltonianField (liftedHamiltonian b.1 b.2) s)) (fun e => nomatch e)

private def blind : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ (c : ℝ[X]) (E : ℝ) (s : Phase), s.1.1 ≠ 0 → s.1.1 + s.1.2^2 ≠ 0 →
    R.readout () ⟨c,E⟩ s =
      -s.2.1 * liftedHamiltonian c E s / (s.1.1+s.1.2^2)

private abbrev arena : Arena := ⟨signature, law⟩

private theorem blind_fails : ¬ law blind := by
  intro h
  have hbad := h 0 0 ((1,0),(1,1)) (by norm_num) (by norm_num)
  norm_num [blind, realize, liftedHamiltonian, K] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0,0⟩, ((1,0),(1,0)), ((1,0),(1,1)), ?_⟩
  change fderiv ℝ (fun z : Phase => liftedIntegral 0 0 z.1.1 z.2.1) ((1,0),(1,0))
      (hamiltonianField (liftedHamiltonian 0 0) ((1,0),(1,0))) ≠
    fderiv ℝ (fun z : Phase => liftedIntegral 0 0 z.1.1 z.2.1) ((1,0),(1,1))
      (hamiltonianField (liftedHamiltonian 0 0) ((1,0),(1,1)))
  rw [liftedIntegral_field_derivative 0 0 _ (by norm_num) (by norm_num),
    liftedIntegral_field_derivative 0 0 _ (by norm_num) (by norm_num)]
  norm_num [liftedHamiltonian, K]

def source : Registration arena (type_of% @liftedIntegral_field_derivative) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨liftedIntegral_field_derivative, blind, blind_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual blind blind_fails
  dependence := dependence

def directionalRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@liftedIntegral_field_derivative) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Nijenhuis.SimpleWallRegularization.directionalUnit
  realizationName := `Reg.D5.S3.Geometry.Nijenhuis.SimpleWallRegularization.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ b s =>
    fderiv ℝ (fun z : Phase => liftedIntegral b.1 b.2 z.1.1 z.2.1) s
      (hamiltonianField (liftedHamiltonian b.1 b.2) s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
