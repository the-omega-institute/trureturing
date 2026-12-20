import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110

noncomputable section


private theorem validEmpty : Valid [] := by
  constructor
  · trivial
  · intro a b hab h
    simp at h

private theorem validOne : Valid [0] :=
  valid_cons_iff.mpr ⟨rfl, validEmpty, by decide⟩

private def twoZeros : Sequences 2 :=
  ⟨[0, 0], valid_cons_iff.mpr ⟨rfl, validOne, by decide⟩, rfl⟩

private def oneZero : Sequences 2 :=
  ⟨[0, 1], valid_cons_iff.mpr ⟨rfl, validOne, by decide⟩, rfl⟩

private abbrev encodingNextSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => Op)

private def encodingNextActual : Realization encodingNextSignature :=
  realize encodingNextSignature (fun _ _ ms => promotionOp ms) (fun e => nomatch e)

private def encodingNextRejected : Realization encodingNextSignature :=
  realize encodingNextSignature (fun _ _ _ => F) (fun e => nomatch e)

private abbrev encodingNextArena : Arena where
  signature := encodingNextSignature
  Law r := ∀ (ys : List Nat),
          next (((0 :: ys).count 0 : Nat) : Int) (r.readout () () (low ys)) =
            (((collapse ys).count 0 : Nat) : Int)

private theorem encodingNextRejects : ¬ encodingNextArena.Law encodingNextRejected := by
  intro h
  have he : (0 : Int) = 1 := h [1]
  cases he

def encodingNextFamily : Registration encodingNextArena (type_of% @encode_next) where
  actual := encodingNextActual
  bridge := Iff.rfl
  variation := ⟨@encode_next, encodingNextRejected, encodingNextRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    encodingNextArena.Law encodingNextActual encodingNextRejected encodingNextRejects
  dependence := by
    intro role
    cases role
    exact ⟨(), [], [1], by decide⟩

private abbrev encodingSpecificationSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit)
    (fun _ => List Nat) (fun _ => List Op)

private def encodingSpecificationActual : Realization encodingSpecificationSignature :=
  realize encodingSpecificationSignature (fun _ _ xs => encodeOps xs) (fun e => nomatch e)

private def encodingSpecificationRejected : Realization encodingSpecificationSignature :=
  realize encodingSpecificationSignature (fun _ _ _ => []) (fun e => nomatch e)

private abbrev encodingSpecificationArena : Arena where
  signature := encodingSpecificationSignature
  Law r := ∀ (xs : List Nat), Valid xs →
          Legal ⟨xs.count 0, r.readout () () xs⟩ ∧ (encodeOps xs).length = xs.length

private theorem encodingSpecificationRejects : ¬ encodingSpecificationArena.Law encodingSpecificationRejected := by
  intro h
  have he : (1 : Int) = 0 := (h [0] validOne).1.2
  cases he

def encodingSpecificationFamily : Registration encodingSpecificationArena (type_of% @encodeOps_spec) where
  actual := encodingSpecificationActual
  bridge := Iff.rfl
  variation := ⟨@encodeOps_spec, encodingSpecificationRejected, encodingSpecificationRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    encodingSpecificationArena.Law encodingSpecificationActual encodingSpecificationRejected encodingSpecificationRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), [], [0], ?_⟩
    intro he
    change encodeOps [] = encodeOps [0] at he
    have hl := congrArg List.length he
    rw [(encodeOps_spec [] validEmpty).2, (encodeOps_spec [0] validOne).2] at hl
    contradiction

private abbrev treeRootDegreeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Nat)
    (fun s => Sequences s) (fun _ => Nat)

private def treeRootDegreeActual : Realization treeRootDegreeSignature :=
  realize treeRootDegreeSignature (fun _ n x => ((treeEquiv n x).val.children).length) (fun e => nomatch e)

private def treeRootDegreeRejected : Realization treeRootDegreeSignature :=
  realize treeRootDegreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev treeRootDegreeArena : Arena where
  signature := treeRootDegreeSignature
  Law r := ∀ {n : Nat} (x : Sequences n), r.readout () n x = x.val.count 0

private theorem treeRootDegreeRejects : ¬ treeRootDegreeArena.Law treeRootDegreeRejected := by
  intro h
  have he : 0 = 2 := h twoZeros
  cases he

def treeRootDegreeFamily : Registration treeRootDegreeArena (type_of% @treeEquiv_root_degree) where
  actual := treeRootDegreeActual
  bridge := Iff.rfl
  variation := ⟨@treeEquiv_root_degree, treeRootDegreeRejected, treeRootDegreeRejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    treeRootDegreeArena.Law treeRootDegreeActual treeRootDegreeRejected treeRootDegreeRejects
  dependence := by
    intro role
    cases role
    refine ⟨2, twoZeros, oneZero, ?_⟩
    change ((treeEquiv 2 twoZeros).val.children).length ≠ ((treeEquiv 2 oneZero).val.children).length
    rw [treeEquiv_root_degree, treeEquiv_root_degree]
    decide

def encodingNextRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@encode_next) (Realization encodingNextSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.encode_next.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence.encodingNextFamily
  realizationSource := none
  generated := false
  arena := .source ⟨encodingNextArena⟩
  objectArena := .source ⟨encodingNextArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source encodingNextArena ⟨encodingNextFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize encodingNextSignature (fun _ _ ms => promotionOp ms) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def encodingSpecificationRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@encodeOps_spec) (Realization encodingSpecificationSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.encodeOps_spec.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence.encodingSpecificationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨encodingSpecificationArena⟩
  objectArena := .source ⟨encodingSpecificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source encodingSpecificationArena ⟨encodingSpecificationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize encodingSpecificationSignature (fun _ _ xs => encodeOps xs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def treeRootDegreeRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@treeEquiv_root_degree) (Realization treeRootDegreeSignature) Type Unit where
  unitName := `D5.S3.Combinatorics.Permutation.LinFu.treeEquiv_root_degree.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence.treeRootDegreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨treeRootDegreeArena⟩
  objectArena := .source ⟨treeRootDegreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source treeRootDegreeArena ⟨treeRootDegreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize treeRootDegreeSignature (fun _ n x => ((treeEquiv n x).val.children).length) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.TreeEquivalence
