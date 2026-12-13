import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Observations of both forcing predicates as the host order varies. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven

open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law r := IsLeast {n | 0 < n ∧ r.readout false () n} 7 ∧
    IsLeast {n | 0 < n ∧ r.readout true () n} 7

private def ordinaryOrTarget {U : Type} (G : SimpleGraph U) (role : Bool) (n : ℕ) : Prop :=
  if role then TargetForces G n else OrdinaryForces G n

private def varied {U : Type} (G : SimpleGraph U) (role : Bool) : Realization signature :=
  realize signature (fun j _ n => j ≠ role ∧ ordinaryOrTarget G j n) (fun e => nomatch e)

private theorem varied_fails {U : Type} (G : SimpleGraph U) (role : Bool) :
    ¬ arena.Law (varied G role) := by
  intro h
  cases role with
  | false => exact h.1.1.2.1 rfl
  | true => exact h.2.1.2.1 rfl

private def bindForcing {U : Type} {G : SimpleGraph U}
    (h : IsLeast {n | 0 < n ∧ OrdinaryForces G n} 7 ∧
      IsLeast {n | 0 < n ∧ TargetForces G n} 7) :
    Registration arena (IsLeast {n | 0 < n ∧ OrdinaryForces G n} 7 ∧
      IsLeast {n | 0 < n ∧ TargetForces G n} 7) where
  actual := realize signature (fun j _ n => ordinaryOrTarget G j n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨h, varied G false, varied_fails G false⟩
  sensitivity := by
    refine ⟨?_, fun e => nomatch e⟩
    intro i
    refine ⟨varied G i, ?_, rfl, varied_fails G i⟩
    intro j hj
    funext p n
    exact propext ⟨fun hn => ⟨hj, hn⟩, And.right⟩
  dependence := by
    intro i
    refine ⟨(), 7, 1, ?_⟩
    intro he
    cases i with
    | false =>
      change OrdinaryForces G 7 = OrdinaryForces G 1 at he
      have hmem : 1 ∈ {n | 0 < n ∧ OrdinaryForces G n} := ⟨by decide, he ▸ h.1.1.2⟩
      exact (by decide : ¬ (7 : ℕ) ≤ 1) (h.1.2 hmem)
    | true =>
      change TargetForces G 7 = TargetForces G 1 at he
      have hmem : 1 ∈ {n | 0 < n ∧ TargetForces G n} := ⟨by decide, he ▸ h.2.1.2⟩
      exact (by decide : ¬ (7 : ℕ) ≤ 1) (h.2.2 hmem)

def eroFamily : Registration arena (type_of% ero_exact) := bindForcing ero_exact

def enoFamily : Registration arena (type_of% eno_exact) := bindForcing eno_exact

def eroRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    ero_exact (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ero_exact.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.eroFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨eroFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun j _ n =>
    if j then TargetForces ero n else OrdinaryForces ero n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def enoRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    eno_exact (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.eno_exact.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.enoFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨enoFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun j _ n =>
    if j then TargetForces eno n else OrdinaryForces eno n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven
