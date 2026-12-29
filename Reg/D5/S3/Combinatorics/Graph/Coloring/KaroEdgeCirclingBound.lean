import D5.S3.Combinatorics.Graph.Coloring.KaroEdgeCirclingBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.KaroEdgeCirclingBound

open _root_.KaroEdgeCirclingBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => 3 * k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ) (E : Finset (Fin k × Fin k)),
    (∀ e ∈ E, e.1 < e.2) →
    ∀ missing : Fin k × Fin k → Fin 3,
      ∃ C : Finset ((Fin k × Fin k) × Fin 3),
        karoValid E missing C ∧ 2 * C.card ≤ R.readout () () k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let e : Fin 2 × Fin 2 := (0, 1)
  have hord : ∀ f ∈ ({e} : Finset (Fin 2 × Fin 2)), f.1 < f.2 := by
    intro f hf
    rw [Finset.mem_singleton.mp hf]
    decide
  obtain ⟨C, hvalid, hbound⟩ := h 2 {e} hord (fun _ => 2)
  change 2 * C.card ≤ 0 at hbound
  have hempty : C = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨v, _, hvisible⟩ := hvalid.2 e (Finset.mem_singleton_self e)
  obtain ⟨f, _, _, hmark⟩ := hvisible 0 (by decide)
  simpa [hempty] using hmark

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  exact ⟨(), 1, 2, by decide⟩

def sourceRegistration : Registration arena (type_of% @_root_.KaroEdgeCirclingBound.result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.KaroEdgeCirclingBound.result, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.KaroEdgeCirclingBound.result) (Realization signature) Unit Unit where
  unitName := `KaroEdgeCirclingBound.result.informationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.KaroEdgeCirclingBound.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => 3 * k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.KaroEdgeCirclingBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Reg.D5.S3.Combinatorics.Graph.Coloring.KaroEdgeCirclingBound
