import D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment
open _root_.Reg.Support

universe u v w

noncomputable section

private theorem raw_identity {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] : FlatRaw (1 : State ι α) := by
  intro u v
  dsimp only
  rw [Matrix.one_mulVec]
  simp only [dotProduct, productVector, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring


namespace Sum

set_option linter.checkUnivs false in
private abbrev Params := Σ ι : Type u, Σ α : Type v, Σ _β : Type w, State ι α

set_option linter.checkUnivs false in
private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u,v,w}
    (fun p => State p.1 p.2.2.1) (fun p => State p.1 (p.2.1 ⊕ p.2.2.1))

private def readout (p : Params.{u,v,w})
    (D : State p.1 p.2.2.1) : State p.1 (p.2.1 ⊕ p.2.2.1) :=
  sumState p.2.2.2 D

private def actual : Realization signature.{u,v,w} :=
  realize signature (fun _ => readout) (fun e => nomatch e)

private def rejected : Realization signature.{u,v,w} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law model := ∀ {ι : Type u} {α : Type v} {β : Type w} [Fintype ι] [Fintype α] [Fintype β]
    (A : State ι α) (D : State ι β),
    let B := model.readout () ⟨ι,α,β,A⟩ D
    A.PosSemidef → D.PosSemidef → FlatRaw A → FlatRaw D →
    B.PosSemidef ∧ FlatRaw B ∧ (B*B).trace = (A*A).trace + (D*D).trace ∧
      B.rank = A.rank + D.rank

private abbrev leftIdentity : State PUnit.{u+1} PUnit.{v+1} := 1

private abbrev rightIdentity : State PUnit.{u+1} PUnit.{w+1} := 1

private theorem rejects_zero : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  have ht := (h leftIdentity.{u,v} rightIdentity.{u,w} Matrix.PosSemidef.one
    Matrix.PosSemidef.one raw_identity raw_identity).2.2.1
  change ((0 : State PUnit.{u+1} (PUnit.{v+1} ⊕ PUnit.{w+1})) * 0).trace =
    (leftIdentity.{u,v} * leftIdentity.{u,v}).trace +
      (rightIdentity.{u,w} * rightIdentity.{u,w}).trace at ht
  norm_num [leftIdentity, rightIdentity, Matrix.trace_one, Fintype.card_prod] at ht

private theorem dependence : ObservationalDependence signature.{u,v,w} actual := by
  intro role
  cases role
  refine ⟨⟨PUnit.{u+1}, PUnit.{v+1}, PUnit.{w+1}, leftIdentity⟩, 0, rightIdentity, ?_⟩
  intro h
  change sumState leftIdentity.{u,v} (0 : State PUnit.{u+1} PUnit.{w+1}) =
    sumState leftIdentity.{u,v} rightIdentity.{u,w} at h
  let i : PUnit.{u+1} × (PUnit.{v+1} ⊕ PUnit.{w+1}) := (PUnit.unit, .inr PUnit.unit)
  have hi := congrFun (congrFun h i) i
  change (0 : ℝ) = rightIdentity.{u,w} (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit) at hi
  simp [rightIdentity] at hi


def source : Registration arena.{u,v,w} (type_of% @sum_attainment.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_attainment.{u,v,w}, rejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.{u,v,w}.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_attainment.{u,v,w}) (Realization signature.{u,v,w}) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment.sum_attainment.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment.Sum.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => readout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment
    definition := none
    coordinates := #[0, 1, 2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sum

namespace Reindex

set_option linter.checkUnivs false in
private abbrev Params := Σ _ι : Type u, Σ α : Type v, Σ β : Type w, α ≃ β

set_option linter.checkUnivs false in
private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u,v,w}
    (fun p => State p.1 p.2.2.1) (fun p => State p.1 p.2.1)

private def readout (p : Params.{u,v,w})
    (B : State p.1 p.2.2.1) : State p.1 p.2.1 :=
  reindexState p.2.2.2 B

private def actual : Realization signature.{u,v,w} :=
  realize signature (fun _ => readout) (fun e => nomatch e)

private def rejected : Realization signature.{u,v,w} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law model := ∀ {ι : Type u} {α : Type v} {β : Type w} [Fintype ι] [Fintype α] [Fintype β]
    (e : α ≃ β) (B : State ι β),
    let A := model.readout () ⟨ι,α,β,e⟩ B
    B.PosSemidef → FlatRaw B →
    A.PosSemidef ∧ FlatRaw A ∧ (A*A).trace = (B*B).trace ∧ A.rank = B.rank

private abbrev singleEquiv : PUnit.{v+1} ≃ PUnit.{w+1} := Equiv.punitEquivPUnit

private abbrev identity : State PUnit.{u+1} PUnit.{w+1} := 1

private theorem rejects_zero : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  have ht := (h singleEquiv identity.{u,w} Matrix.PosSemidef.one raw_identity).2.2.1
  change ((0 : State PUnit.{u+1} PUnit.{v+1}) * 0).trace = (identity.{u,w} * identity.{u,w}).trace at ht
  norm_num [identity, Matrix.trace_one, Fintype.card_prod] at ht

private theorem dependence : ObservationalDependence signature.{u,v,w} actual := by
  intro role
  cases role
  refine ⟨⟨PUnit.{u+1}, PUnit.{v+1}, PUnit.{w+1}, singleEquiv⟩, 0, identity, ?_⟩
  intro h
  change reindexState singleEquiv.{v,w} (0 : State PUnit.{u+1} PUnit.{w+1}) =
    reindexState singleEquiv.{v,w} identity.{u,w} at h
  let i : PUnit.{u+1} × PUnit.{v+1} := (PUnit.unit,PUnit.unit)
  have hi := congrFun (congrFun h i) i
  change (0 : ℝ) = identity.{u,w} (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit) at hi
  simp [identity] at hi


def source : Registration arena.{u,v,w} (type_of% @reindex_attainment.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reindex_attainment.{u,v,w}, rejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.{u,v,w}.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reindex_attainment.{u,v,w}) (Realization signature.{u,v,w}) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment.reindex_attainment.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment.Reindex.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => readout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment
    definition := none
    coordinates := #[0, 1, 2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reindex

end
end Reg.D5.S3.Quantum.Information.GramGeometry.FlatProductAttainment
