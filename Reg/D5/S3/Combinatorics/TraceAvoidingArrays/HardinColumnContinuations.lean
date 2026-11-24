import D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators
noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ × ℕ)
def actual : Realization signature :=
  realize signature (fun _ _ k =>
    (Nat.card ((_root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.stripGraph true 1 k).Coloring (Fin 3)),
     Nat.card ((_root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.stripGraph true 2 k).Coloring (Fin 3))))
    (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0,0)) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ k, (R.readout () () k).1 = 3*vB k 0 + 6*vB k 1 ∧
    (R.readout () () k).2 = 3*hV k 0 + 12*hV k 1 + 6*hV k 2 + (if k=0 then 6 else 0)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro hh
  have h0 := (hh 0).1
  change 0 = 3*vB 0 0 + 6*vB 0 1 at h0
  norm_num [vB] at h0

def family : Registration arena (type_of% @column_result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨column_result,rejected,rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(),0,1,?_⟩
    intro he
    have hh := congrArg (fun x : ℕ × ℕ => x.1) he
    change Nat.card ((_root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.stripGraph true 1 0).Coloring (Fin 3)) =
      Nat.card ((_root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.stripGraph true 1 1).Coloring (Fin 3)) at hh
    rw [(column_result 0).1,(column_result 1).1] at hh
    norm_num [vB,B,Fin.sum_univ_succ] at hh

/-- Exact source occurrence selection remains unresolved; no validated registration is asserted. -/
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
  readout := some (realize signature (fun _ _ k =>
    (Nat.card ((_root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.stripGraph true 1 k).Coloring (Fin 3)),
     Nat.card ((_root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport.stripGraph true 2 k).Coloring (Fin 3))))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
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
  _root_.Reg.Support.SingleDependentReadout.signature (Σ h : ℕ, Σ k : ℕ, Fin (k + 1) → Column h)
    (fun p => Fin p.2.1 → Column p.1) (fun _ => Bool)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ p f => decide (tailGood (p.2.2 0) f))
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ {h : ℕ} (k : ℕ) (f : Fin (k + 1) → Column h),
    (R.readout () ⟨h, k, f⟩ (Fin.tail f) = true) ↔
      ∀ j : Fin k, cross (f j.castSucc) (f j.succ)

abbrev sourceScope := type_of% (@tail_local)

theorem source_bridge : sourceScope ↔ arena.Law actual := by
  change (∀ {h : ℕ} (k : ℕ) (f : Fin (k + 1) → Column h),
    tailGood (f 0) (Fin.tail f) ↔ ∀ j : Fin k, cross (f j.castSucc) (f j.succ)) ↔ _
  simp [arena, actual, DependentFamily.realize]

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => false)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := (h (h := 0) 0 (fun _ _ => 0)).mpr (fun j => Fin.elim0 j)
  change false = true at eq
  contradiction

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨0, 1, fun _ _ => 0⟩, (fun _ _ => 0), (fun _ _ => 1), ?_⟩
  decide +kernel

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
    (fun _ p f => decide (tailGood (p.2.2 0) f))
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TailLocal

end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations
