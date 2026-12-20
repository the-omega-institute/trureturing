import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Lower
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Upper
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the host order passed to the ordinary forcing predicate. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Lower

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Coloring

open YoshidaSeven.ChainWitness YoshidaTargetRamsey YoshidaTwelve.Census.NineVertices

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Nat)

private def actual : Realization signature :=
  realize signature
    (fun _ _ n => n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature
    (fun _ _ _ => (12 : Nat)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Edges 9} (hne : ∀ i, (E i).1 ≠ (E i).2)
    (incident : ∀ v, ∃ i, (E i).1 = v ∨ (E i).2 = v)
    (matching : Fin 4 → Fin 6),
    (Function.Injective fun x : Fin 4 × Bool =>
      if x.2 then (E (matching x.1)).1 else (E (matching x.1)).2) →
    ∀ {m}, m ≤ 11 → ¬ OrdinaryForces (graph E hne) (R.readout () () m)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨matching, disjoint⟩ :
      ∃ matching : Fin 4 → Fin 6, Function.Injective fun x : Fin 4 × Bool =>
        if x.2 then (Target55.edges (matching x.1)).1 else (Target55.edges (matching x.1)).2 := by
    decide
  exact @h Target55.edges Target55.edges_ne (by decide) matching disjoint
    11 (by decide) Target55.forces_twelve.ordinary

noncomputable def sourceRegistration :
    Registration arena (type_of% (@lower_of_clique_and_matching)) where
  actual := actual
  bridge := by simp [arena, actual, realize]
  variation := ⟨by simpa [arena, actual, realize] using @lower_of_clique_and_matching,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), 11, 12, ?_⟩
    simp [actual, realize]

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@lower_of_clique_and_matching) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Lower.lower_of_clique_and_matching.informationUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Lower.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Lower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Lower
