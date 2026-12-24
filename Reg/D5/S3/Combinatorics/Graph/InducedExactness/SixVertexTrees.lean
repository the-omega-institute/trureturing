import D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees

open _root_.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees
open _root_.D5.S3.Combinatorics.Graph.InducedExactness.CaroTuzaZarbRamseyRefutation (Exact)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Pattern) (fun _ => SimpleGraph (Fin 6))

def actual : Realization signature :=
  realize signature (fun _ _ p => p.graph) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊥) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ p : Pattern, Exact (R.readout () () p) host

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let e : Fin 6 ↪ Fin 15 := Fin.castLEEmb (by decide)
  have hedge : (host.comap e).Adj 0 1 := by
    let b : Fin 15 → Fin 3 := fun i => (finProdFinEquiv.symm i : Fin 3 × Fin 5).1
    change (0 : Fin 15) ≠ 1 ∧ b 0 = b 1
    decide
  have hexact : Exact (⊥ : SimpleGraph (Fin 6)) host := h .broom
  rcases hexact.2 e with hi | ⟨hno, _⟩
  · obtain ⟨iso⟩ := hi
    exact (show (⊥ : SimpleGraph (Fin 6)).Adj (iso.symm 0) (iso.symm 1) from
      iso.symm.map_rel_iff.mpr hedge).elim
  · exact hno (.of_le bot_le)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), .broom, .doubleStar, ?_⟩
  intro h
  have heq := congrArg (fun G : SimpleGraph (Fin 6) => G.Adj 0 4) h
  exact (show ¬ (Pattern.graph .doubleStar).Adj 0 4 by decide)
    (heq ▸ (show (Pattern.graph .broom).Adj 0 4 by decide))

def source_registration : Registration arena (type_of% (@exact_host)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exact_host, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exact_host) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p.graph) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees
