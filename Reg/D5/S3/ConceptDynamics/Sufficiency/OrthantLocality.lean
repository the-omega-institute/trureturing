import D5.S3.ConceptDynamics.Sufficiency.OrthantLocality
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The sensing radius of the hole criterion and of the least locality radius. -/

namespace Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocality

open _root_.D5.S3.ConceptDynamics.Sufficiency.OrthantLocality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => r) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

/-- In one dimension with width one, the two holes `0` and `1` are not seen from one cell at
radius `0`. -/
private theorem not_holeRadius_zero : ¬ HoleRadius 1 1 0 := by
  intro h
  obtain ⟨p, hp, -, hd⟩ := h (fun _ => ⟨0, by decide⟩) (fun _ _ => ⟨1, by decide⟩)
    (fun _ => by decide) (fun i => by funext k; simp [blockOf, unitLabel, Subsingleton.elim k i])
  have h0 := hd 0
  have hp0 := hp 0
  simp only [_root_.D5.S3.ConceptDynamics.Sufficiency.OrthantLocality.dist, Fin.sum_univ_one,
    Nat.dist] at h0
  omega

private theorem holeRadius_self : HoleRadius 1 1 (localityRadius 1 1) :=
  (holeRadius_iff_localityRadius_le _).mpr le_rfl

namespace Criterion

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n d : ℕ} (r : ℕ), Realizable n d r ↔ HoleRadius n d (R.readout () () r)

private theorem zero_fails : ¬ arena.Law zero := fun h =>
  not_holeRadius_zero ((h (n := 1) (d := 1) _).mp
    ((realizable_iff_holeRadius _).mpr holeRadius_self))

def family : Registration arena (type_of% @realizable_iff_holeRadius) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@realizable_iff_holeRadius, zero, zero_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_fails
  dependence := depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@realizable_iff_holeRadius) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocality.realizable_iff_holeRadius.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocality.Criterion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Criterion

namespace LeastRadius

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n d : ℕ} (r : ℕ), HoleRadius n d r ↔ localityRadius n d ≤ R.readout () () r

private theorem zero_fails : ¬ arena.Law zero := fun h =>
  not_holeRadius_zero ((holeRadius_iff_localityRadius_le 0).mpr
    ((h (n := 1) (d := 1) _).mp holeRadius_self))

def family : Registration arena (type_of% @holeRadius_iff_localityRadius_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@holeRadius_iff_localityRadius_le, zero, zero_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_fails
  dependence := depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@holeRadius_iff_localityRadius_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocality.holeRadius_iff_localityRadius_le.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocality.LeastRadius.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.OrthantLocality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LeastRadius

end
end Reg.D5.S3.ConceptDynamics.Sufficiency.OrthantLocality
