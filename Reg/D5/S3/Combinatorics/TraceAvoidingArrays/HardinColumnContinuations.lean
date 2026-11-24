import D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (stripGraph)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def columnCount (twoRows : Bool) (k : ℕ) : ℕ :=
  Bool.rec (Nat.card ((stripGraph true 2 k).Coloring (Fin 3)))
    (Nat.card ((stripGraph true 1 k).Coloring (Fin 3))) twoRows

def actual : Realization signature :=
  realize signature (fun twoRows _ k => columnCount twoRows k) (fun e => nomatch e)

def rejected (selected : Bool) : Realization signature :=
  realize signature (fun role _ k => if role = selected then 0 else columnCount role k)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ k, R.readout true () k = 3*vB k 0 + 6*vB k 1 ∧
    R.readout false () k = 3*hV k 0 + 12*hV k 1 + 6*hV k 2 + (if k=0 then 6 else 0)

private theorem rejected_law (selected : Bool) : ¬ arena.Law (rejected selected) := by
  intro h
  cases selected
  · have h0 := (h 0).2
    change 0 = 3*hV 0 0 + 12*hV 0 1 + 6*hV 0 2 + (if (0 : ℕ) = 0 then 6 else 0) at h0
    norm_num [hV] at h0
  · have h0 := (h 0).1
    change 0 = 3*vB 0 0 + 6*vB 0 1 at h0
    norm_num [vB] at h0

def family : Registration arena (type_of% @column_result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨column_result, rejected true, rejected_law true⟩
  sensitivity := by
    constructor
    · intro selected
      refine ⟨rejected selected, ?_, ?_, rejected_law selected⟩
      · intro role h
        funext parameter k
        change columnCount role k = if role = selected then 0 else columnCount role k
        exact (if_neg h).symm
      · funext anchor
        exact nomatch anchor
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    intro h
    cases role
    · change Nat.card ((stripGraph true 2 0).Coloring (Fin 3)) =
        Nat.card ((stripGraph true 2 1).Coloring (Fin 3)) at h
      rw [(column_result 0).2, (column_result 1).2] at h
      norm_num [hV, H, Fin.sum_univ_succ] at h
    · change Nat.card ((stripGraph true 1 0).Coloring (Fin 3)) =
        Nat.card ((stripGraph true 1 1).Coloring (Fin 3)) at h
      rw [(column_result 0).1, (column_result 1).1] at h
      norm_num [vB, B, Fin.sum_univ_succ] at h

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@column_result) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations.auditUnit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun twoRows _ k => columnCount twoRows k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
    definition := none
    coordinates := #[]
    -- The Bool dictionary enumerates true before false, matching the two-row count first.
    readouts := #[
      { path := #["body", "fn", "arg", "fn", "arg"], stateBinder := 0,
        functionOperand := false, stateOperand := none, booleanPredicate := false },
      { path := #["body", "arg", "fn", "arg"], stateBinder := 0,
        functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations

open _root_.D5.S3.ConceptDynamics.InformationEscape
open scoped BigOperators

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (stripGraph)

namespace TailCount

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun hk => Column hk.1) (fun _ => Nat)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ hk p => columnV hk.2 p)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ {h : ℕ} (k : ℕ) (p : Column h),
    (∑ f : Fin k → Column h, if tailGood p f then 1 else 0) =
      R.readout () ⟨h, k⟩ p

abbrev sourceScope := type_of% (@tail_count)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := h (h := 0) 0 (fun _ => 0)
  have actualEq := tail_count 0 (fun _ : Fin 1 => (0 : Fin 3))
  rw [actualEq] at eq
  simp [altered, DependentFamily.realize, columnV] at eq

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1, 1⟩, (fun _ => 0), (fun i => if i.val = 0 then 0 else 1), ?_⟩
  change columnV 1 (fun _ : Fin 2 => (0 : Fin 3)) ≠
    columnV 1 (fun i : Fin 2 => if i.val = 0 then (0 : Fin 3) else 1)
  decide +kernel

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@tail_count), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@tail_count) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations.tail_count.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations.TailCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ hk p => columnV hk.2 p)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TailCount

namespace GraphCount

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun hk => Column hk.1) (fun _ => Nat)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ hk p => columnV hk.2 p)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ h k : ℕ,
    Nat.card ((stripGraph true h k).Coloring (Fin 3)) =
      ∑ p : Column h, R.readout () ⟨h, k⟩ p

abbrev sourceScope := type_of% (@graph_count)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := (graph_count 0 0).symm.trans (h 0 0)
  change (∑ p : Column 0, columnV 0 p) = ∑ _ : Column 0, (0 : ℕ) at eq
  simp [columnV] at eq

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  exact TailCount.actual_dependence ()

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@graph_count), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@graph_count) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations.graph_count.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations.GraphCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ hk p => columnV hk.2 p)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GraphCount

namespace TailLocal

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun hk => Fin (hk.2 + 1) → Column hk.1) (fun hk => Fin hk.2 → Column hk.1)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ f => Fin.tail f)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ {h : ℕ} (k : ℕ) (f : Fin (k + 1) → Column h),
    tailGood (f 0) (R.readout () ⟨h, k⟩ f) ↔
      ∀ j : Fin k, cross (f j.castSucc) (f j.succ)

abbrev sourceScope := type_of% (@tail_local)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ _ _ => 0)
    (fun anchor => nomatch anchor)

private def distinctColumns : Fin 2 → Column 0 := ![fun _ => 0, fun _ => 1]

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have legal : ∀ j : Fin 1, cross (distinctColumns j.castSucc) (distinctColumns j.succ) := by
    decide +kernel
  have tailLegal := (h (h := 0) 1 distinctColumns).mpr legal
  change tailGood (distinctColumns 0) (fun _ _ => 0) at tailLegal
  exact (by decide +kernel : ¬ tailGood (distinctColumns 0) (fun _ _ => 0)) tailLegal

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨0, 1⟩, (fun _ _ => 0), distinctColumns, ?_⟩
  intro h
  have sameCell := congrFun (congrFun h 0) 0
  change (0 : Fin 3) = 1 at sameCell
  exact (by decide : (0 : Fin 3) ≠ 1) sameCell

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@tail_local), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@tail_local) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations.tail_local.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations.TailLocal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ _ f => Fin.tail f)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TailLocal

end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
