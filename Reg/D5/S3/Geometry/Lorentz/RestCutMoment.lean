import D5.S3.Geometry.Lorentz.RestCutMoment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.RestCutMoment
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.RestCutMoment

noncomputable section

-- The roles select the two occurrences of the right-radius moment.
private abbrev signature : Signature where
  Params := Doublet
  State _ := ℝ
  Role := Fin 2
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev positivityRole : Fin 2 := ⟨0, by decide⟩
private abbrev comparisonRole : Fin 2 := ⟨1, by decide⟩

private def actual : Realization signature :=
  realize signature (fun _ p r => normalizedMoment p r) (fun e => nomatch e)

private def radialLaw (R : Realization signature) : Prop :=
  ∀ (p : Doublet) {s t : ℝ}
    (_h11 : 0 < p.mass11) (_hdet : 0 < radialDet p 0)
    (_hc1 : 0 < p.rate1) (_hc2 : 0 < p.rate2) (_hK : commutatorEntry p ≠ 0)
    (_hs : 0 ≤ s) (_hst : s < t),
    0 < R.readout positivityRole p t ∧ R.readout comparisonRole p t < normalizedMoment p s

private abbrev arena : Arena := ⟨signature, radialLaw⟩

private def fixture : Doublet :=
  { mass11 := 147 / 64, mass22 := 121 / 64, mass12 := 3 / 2, rate1 := 1 / 4, rate2 := 3 / 4 }

private theorem fixture_law {R : Realization signature} (h : arena.Law R) :
    0 < R.readout positivityRole fixture (13 / 16) ∧
      R.readout comparisonRole fixture (13 / 16) < normalizedMoment fixture (3 / 4) :=
  h fixture (s := 3 / 4) (t := 13 / 16)
    (by norm_num [fixture]) (by norm_num [fixture, radialDet])
    (by norm_num [fixture]) (by norm_num [fixture]) (by norm_num [fixture, commutatorEntry])
    (by norm_num) (by norm_num)

private def altered (i : Fin 2) : Realization signature :=
  realize signature
    (fun j p r =>
      if j = i then
        if i = positivityRole then 0 else normalizedMoment p (3 / 4)
      else normalizedMoment p r)
    (fun e => nomatch e)

private theorem altered_fails (i : Fin 2) : ¬ arena.Law (altered i) := by
  intro h
  have result := fixture_law h
  have hi : i = positivityRole ∨ i = comparisonRole := by
    have hval : i.val = 0 ∨ i.val = 1 := by
      have bound := i.isLt
      omega
    exact hval.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases hi with rfl | rfl
  · have positive := result.1
    change (0 : ℝ) < 0 at positive
    exact (lt_irrefl _ positive)
  · have comparison := result.2
    change normalizedMoment fixture (3 / 4) < normalizedMoment fixture (3 / 4) at comparison
    exact (lt_irrefl _ comparison)

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨altered i, ?_, rfl, altered_fails i⟩
    intro j hj
    funext p r
    change normalizedMoment p r =
      (if j = i then
        if i = positivityRole then 0 else normalizedMoment p (3 / 4)
      else normalizedMoment p r)
    rw [ite_eq_right hj]
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨fixture, 13 / 16, 3 / 4, ?_⟩
  change normalizedMoment fixture (13 / 16) ≠ normalizedMoment fixture (3 / 4)
  exact ne_of_lt (fixture_law (R := actual) @strictly_decreasing_moment).2

def source : Registration arena (type_of% @strictly_decreasing_moment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨strictly_decreasing_moment, altered positivityRole, altered_fails positivityRole⟩
  sensitivity := sensitivity
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@strictly_decreasing_moment) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.RestCutMoment.strictly_decreasing_moment.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.RestCutMoment.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p r => normalizedMoment p r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.RestCutMoment
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Lorentz.RestCutMoment
