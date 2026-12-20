import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTen
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The ordinary strong index distinguishes the survivor among cubic graphs. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.KnorOrderTen

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Coloring.Knor
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => SimpleGraph (Fin 10)) (fun _ => ℕ∞)

private def actual : Realization signature :=
  realize signature (fun _ _ G => (conflict G).chromaticNumber) (fun e => nomatch e)

private def rejectsAll : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (R.readout () () G = 6 ↔ Nonempty (G ≃g survivor))

private theorem rejectsAll_law : ¬ arena.Law rejectsAll := by
  intro h
  have hbad := (h survivor survivor_connected_cubic.2).mpr ⟨SimpleGraph.Iso.refl⟩
  change (0 : ℕ∞) = 6 at hbad
  exact (by decide : (0 : ℕ∞) ≠ 6) hbad

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), survivor, ⊥, ?_⟩
  have hs := (orderTen_strongIndex_eq_six_iff survivor survivor_connected_cubic.2).mpr
    ⟨SimpleGraph.Iso.refl⟩
  have : IsEmpty ((⊥ : SimpleGraph (Fin 10)).edgeSet) :=
    ⟨fun e => by simpa using e.property⟩
  intro he
  change (conflict survivor).chromaticNumber =
    (conflict (⊥ : SimpleGraph (Fin 10))).chromaticNumber at he
  rw [hs, SimpleGraph.chromaticNumber_eq_zero_of_isEmpty] at he
  exact (by decide : (6 : ℕ∞) ≠ 0) he

def classificationSource :
    Registration arena (type_of% @orderTen_strongIndex_eq_six_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orderTen_strongIndex_eq_six_iff, rejectsAll, rejectsAll_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejectsAll rejectsAll_law
  dependence := actual_dependence

def classificationAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@orderTen_strongIndex_eq_six_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.KnorOrderTen.classificationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.KnorOrderTen.classificationSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨classificationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => (conflict G).chromaticNumber) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.KnorOrderTen
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.KnorOrderTen
