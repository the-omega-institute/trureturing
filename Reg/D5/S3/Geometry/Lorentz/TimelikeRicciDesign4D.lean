import D5.S3.Geometry.Lorentz.TimelikeRicciDesign4D
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Geometry.Lorentz.WeylNullScreen
open _root_.D5.S3.Geometry.Lorentz.TimelikeRicciDesign4D
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Lorentz.TimelikeRicciDesign4D

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature AlgebraicCurvature4
    (fun _ => AlgebraicCurvature4) (fun _ => Fin 16 → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ S => sectionalCoefficient S) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ R _ => sectionalCoefficient R) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ R S : AlgebraicCurvature4,
    (∀ n : Fin 16,
      futureTimelike (fun i => (firstEndpoint n i : ℝ)) ∧
      futureTimelike (fun i => (secondEndpoint n i : ℝ)) ∧
      futureTimelike (fun i => (secondEndpoint n i : ℝ) - (firstEndpoint n i : ℝ))) ∧
    (sectionalCoefficient R = A.readout () R S → ricci R = ricci S)

private def witnessMatrix : Matrix PairIndex PairIndex ℝ :=
  fun i j => if i = .inl 0 ∧ j = .inl 0 then 1 else 0

private def witness : AlgebraicCurvature4 := by
  refine ⟨witnessMatrix, ?_, ?_⟩
  · intro i j
    simp [witnessMatrix, and_comm]
  · change Matrix.trace
      (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 0 * witnessMatrix) = 0
    simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
      Matrix.fromBlocks, witnessMatrix]

private theorem witness_ricci_ne_zero : ricci witness ≠ ricci 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  change witnessMatrix (.inl 0) (.inl 0) + witnessMatrix (.inl 1) (.inl 1) +
    witnessMatrix (.inl 2) (.inl 2) = (0 : ℝ) + 0 + 0 at h00
  norm_num [witnessMatrix] at h00

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact witness_ricci_ne_zero ((h 0 witness).2 rfl).symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, witness, 0, ?_⟩
  change sectionalCoefficient witness ≠ sectionalCoefficient 0
  intro h
  exact witness_ricci_ne_zero ((sixteen_timelike_ricci_design witness 0).2 h)

def source : Registration arena (type_of% @sixteen_timelike_ricci_design) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sixteen_timelike_ricci_design, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sixteen_timelike_ricci_design) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.TimelikeRicciDesign4D.sixteen_timelike_ricci_design.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.TimelikeRicciDesign4D.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => sectionalCoefficient S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.TimelikeRicciDesign4D
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "domain", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Lorentz.TimelikeRicciDesign4D
