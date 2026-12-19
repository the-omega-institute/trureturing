import D5.S3.Geometry.Polygons.CompatibleTriangulations.ThroughEight
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Geometry.Polygons.CompatibleTriangulations.ThroughEight

open _root_.CompatibleTriangulations

private def singletonPoint : Fin 1 → CTPoint := fun _ => (0, 0)

private theorem singleton_general : ctGeneral singletonPoint := by
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ hij => (hij (Subsingleton.elim _ _)).elim⟩

private theorem singleton_no_compatibility (q : Fin 1 → CTPoint) :
    ¬ ctCompatible singletonPoint q := by
  rintro ⟨T, h, _⟩
  obtain ⟨S, hS, _⟩ := h.2.2.1 0
  obtain ⟨a, b, c, _, hd⟩ := h.2.1 S hS
  exact hd (by simp [singletonPoint, ctDet])

private theorem replacing_lower_bound_by_three_fails :
    ¬ ∀ (n : ℕ) (p q : Fin n → CTPoint), 3 ≤ (3 : ℕ) →
      ctGeneral p → ctGeneral q →
      (ctBoundary p).ncard = (ctBoundary q).ncard → n ≤ 8 →
      ∃ e : Fin n ≃ Fin n, ctCompatible p (q ∘ e) := by
  intro law
  obtain ⟨e, he⟩ := law 1 singletonPoint singletonPoint (by decide) singleton_general
    singleton_general rfl (by decide)
  exact singleton_no_compatibility _ he

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (p q : Fin n → CTPoint), 3 ≤ R.readout () () n →
    ctGeneral p → ctGeneral q →
    (ctBoundary p).ncard = (ctBoundary q).ncard → n ≤ 8 →
    ∃ e : Fin n ≃ Fin n, ctCompatible p (q ∘ e)

private theorem rejected_law : ¬ arena.Law rejected :=
  replacing_lower_bound_by_three_fails

def evidence : Registration arena (type_of% @compatible_through_eight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨compatible_through_eight, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := fun _ => ⟨(), 1, 3, by change (1 : ℕ) ≠ 3; decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@compatible_through_eight) (Realization signature) Unit Unit where
  unitName := `CompatibleTriangulations.compatible_through_eight.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.CompatibleTriangulations.ThroughEight.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.CompatibleTriangulations.ThroughEight
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Polygons.CompatibleTriangulations.ThroughEight

#print axioms Reg.D5.S3.Geometry.Polygons.CompatibleTriangulations.ThroughEight.registration
