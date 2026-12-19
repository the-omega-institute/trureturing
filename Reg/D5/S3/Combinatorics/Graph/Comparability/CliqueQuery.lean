import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.Comparability.CliqueQuery

/-! A source-bound readout of the deterministic clique query. -/

namespace Reg.D5.S3.Combinatorics.Graph.Comparability.CliqueQuery

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Comparability.Fast
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout

abbrev Params := Σ n : Nat, Σ _ : Nat, ComparisonTable n

abbrev querySignature : Signature :=
  signature Params (fun p => Vector Bool p.1) (fun p => Option (QueryResult p.1))

def actual : Realization querySignature :=
  realize querySignature (fun _ ⟨_, p, table⟩ input => query table p input) (fun e => nomatch e)

def rejected : Realization querySignature :=
  realize querySignature (fun _ _ _ => none) (fun e => nomatch e)

abbrev arena : Arena where
  signature := querySignature
  Law R := ∀ {n p : Nat} (table : ComparisonTable n) (input : Vector Bool n),
    table.IsStrictOrder → 0 < p →
    (inputVertices input).Pairwise (fun u v => table.adjacent u v = true) →
    ∃ result, R.readout () ⟨n, p, table⟩ input = some result ∧
      result.extension.Certifies table input ∧ result.extension.clique ⊆ result.vertices ∧
      (result.extension.clique.length ≤ shortLimit p →
        result.recovery = none ∧ result.vertices = result.extension.clique) ∧
      (shortLimit p < result.extension.clique.length →
        ∃ rec : Recovery n, result.recovery = some rec ∧ rec.Valid table p result.vertices)

private def antichain : ComparisonTable 2 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => false

private theorem antichain_order : antichain.IsStrictOrder := by
  constructor
  · intro u
    simp [antichain, ComparisonTable.before]
  · intro u v w h
    simp [antichain, ComparisonTable.before] at h

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨r, found, _⟩ := law antichain (#v[false, false]) antichain_order (p := 1)
    (by decide) (by decide)
  change (none : Option (QueryResult 2)) = some r at found
  cases found

private theorem actual_dependence : ObservationalDependence querySignature actual := by
  rintro ⟨⟩
  refine ⟨⟨2, 1, antichain⟩, #v[true, false], #v[false, true], ?_⟩
  intro same
  have image := congrArg (Option.map (fun r : QueryResult 2 => r.vertices)) same
  change some [0] = some [1] at image
  exact (by decide : (some [0] : Option (List (Fin 2))) ≠ some [1]) image

def family : Registration arena (type_of% (@query_correct)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@query_correct, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@query_correct) (Realization querySignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Comparability.Fast.query_correct.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Comparability.CliqueQuery.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize querySignature (fun _ ⟨_, p, table⟩ input => query table p input)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Comparability.CliqueQuery
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Comparability.CliqueQuery
