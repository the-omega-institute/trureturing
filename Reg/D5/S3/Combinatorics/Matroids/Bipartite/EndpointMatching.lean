import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Matroids.Bipartite.EndpointMatching

/-! Observe the rank of the left endpoint matroid on the selected edges. -/

namespace Reg.D5.S3.Combinatorics.Matroids.Bipartite.EndpointMatching

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Matroids.Bipartite.EndpointMatching
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

universe u v w

abbrev signature : Signature where
  Params := Type u
  State E := Matroid E
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ E := Set E → ℕ∞
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ M => M.eRk) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law O := ∀ {E : Type u} {L : Type v} {R : Type w} [Finite L] [Finite R]
      (left : E → L) (right : E → R),
    (∀ S, (O.readout () E (endpointMatroid left) S).toNat = (left '' S).ncard ∧
      ((endpointMatroid right).eRk S).toNat = (right '' S).ncard ∧
      ((endpointMatroid left).Indep S ↔ Set.InjOn left S) ∧
      ((endpointMatroid right).Indep S ↔ Set.InjOn right S) ∧
      ((endpointMatroid left).Indep S ∧ (endpointMatroid right).Indep S ↔
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → left x ≠ left y ∧ right x ≠ right y)) ∧
    (∀ U, Covers left right (left '' U) (right '' Uᶜ) ∧
      splitCost left right U = (left '' U).ncard + (right '' Uᶜ).ncard) ∧
    (∀ A B, Covers left right A B → ∃ U, splitCost left right U ≤ A.ncard + B.ncard)

private theorem rejected_law : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  let left (_ : ULift.{u} Unit) : ULift.{v} Unit := ULift.up ()
  let right (_ : ULift.{u} Unit) : ULift.{w} Unit := ULift.up ()
  have emptyRank := ((h left right).1 ∅).1
  simp [rejected, realize] at emptyRank

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let e : ULift.{u} Unit := ULift.up ()
  refine ⟨ULift.{u} Unit, Matroid.loopyOn {e}, Matroid.freeOn {e}, ?_⟩
  intro h
  have hb := congrFun h ({e} : Set (ULift.{u} Unit))
  change (Matroid.loopyOn {e}).eRk {e} = (Matroid.freeOn {e}).eRk {e} at hb
  rw [Matroid.eRk_loopyOn, Matroid.eRk_freeOn Set.Subset.rfl, Set.encard_singleton] at hb
  exact zero_ne_one hb

def source_registration : Registration arena.{u,v,w} (type_of% (@reduction.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reduction.{u,v,w}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@reduction.{u,v,w}) (Realization signature.{u}) Type Unit where
  unitName := `D5.S3.Combinatorics.Matroids.Bipartite.EndpointMatching.reduction.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Matroids.Bipartite.EndpointMatching.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source_registration.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Matroids.Bipartite.EndpointMatching
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "fn", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end

end Reg.D5.S3.Combinatorics.Matroids.Bipartite.EndpointMatching
