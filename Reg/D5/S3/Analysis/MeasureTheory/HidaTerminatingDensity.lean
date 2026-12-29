import D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit draft for the Euclidean distance in Hida's density theorem. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity (result)
open _root_.D5.S3.Analysis.MeasureTheory.HidaTerminatingMeasure
  (positionDomain irrationalTerminatingPositions)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℝ × ℝ)
    (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun (_ : Unit) (p q : ℝ × ℝ) =>
    dist (WithLp.toLp 2 p) (WithLp.toLp 2 q)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun (_ : Unit) (_ _ : ℝ × ℝ) => (1 : ℝ)) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ p : ℝ × ℝ, p ∈ positionDomain →
    ∀ ε : ℝ, 0 < ε →
      ∃ q : ℝ × ℝ, q ∈ irrationalTerminatingPositions ∧ R.readout () p q < ε

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have hOrigin : ((0, 0) : ℝ × ℝ) ∈ positionDomain := by
    exact ⟨le_rfl, le_rfl, zero_lt_one⟩
  obtain ⟨q, _, hdist⟩ := h (0, 0) hOrigin (1 / 2) (by norm_num)
  change (1 : ℝ) < 1 / 2 at hdist
  norm_num at hdist

private theorem dependence : ObservationalDependence signature actual := by
  let origin : ℝ × ℝ := (0, 0)
  let east : ℝ × ℝ := (1 / 2, 0)
  have hne : WithLp.toLp 2 origin ≠ WithLp.toLp 2 east := by
    intro he
    have hx : (0 : ℝ) = 1 / 2 :=
      congrArg Prod.fst (WithLp.toLp_injective 2 he)
    norm_num at hx
  intro _
  refine ⟨origin, origin, east, ?_⟩
  change dist (WithLp.toLp 2 origin) (WithLp.toLp 2 origin) ≠
    dist (WithLp.toLp 2 origin) (WithLp.toLp 2 east)
  rw [dist_self]
  exact ne_of_lt (dist_pos.mpr hne)

def sourceRegistration : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejectedLaw
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity.result.__information_unit
  realizationName := `Reg.D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun (_ : Unit) (p q : ℝ × ℝ) =>
    dist (WithLp.toLp 2 p) (WithLp.toLp 2 q)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Raw selector proposed from the source syntax. Confirm against the compiled type.
      path := #["body", "body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity
