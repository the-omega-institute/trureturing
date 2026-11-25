import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer
import D5.S3.ConceptDynamics.InformationEscape.DependentFamily
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Exact sequence readouts for the literal ladder count and its pair-label transfer. -/
namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer (L initial_values)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
noncomputable section
attribute [local irreducible] L

namespace Initial
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ)
def actual : Realization signature :=
  realize signature (fun _ _ n => (L n : ℤ)) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ n => (L n : ℤ) + 1) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : Fin 26, R.readout () () (k.val+2) =
  ![1458, 23346, 235824, 2986152, 33994188, 409408542, 4791504648, 56948232390, 671408641884,
    7950212281224, 93923210426688, 1110971521842576, 13132515793768920, 155290791915166218,
    1835954950424998884, 21708106678579996182, 256660237490505696204, 3034643594159596884672,
    35879810376487028900160, 424224888649277811420648, 5015800426651629427544760,
    59304188625218088516497046, 701180686835907546543927912, 8290387169164139913131170926,
    98021089474277074253102673060, 1158948987790395127011466558572] k
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have ha := initial_values 0
  have hb := h 0
  change (L 2 : ℤ) + 1 = 1458 at hb
  norm_num at ha
  linarith
private theorem actual_dependence :
    actual.readout () () 2 ≠ actual.readout () () 3 := by
  have h2 := initial_values 0
  have h3 := initial_values 1
  norm_num at h2 h3
  change (L 2 : ℤ) ≠ (L 3 : ℤ)
  omega
def family : Registration arena (type_of% @initial_values) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@initial_values, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 2, 3, actual_dependence⟩
def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@initial_values) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer.Initial.auditUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer.Initial.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => (L n : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Initial

namespace Recurrence
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ)
def actual : Realization signature :=
  realize signature (fun _ _ n => (L n : ℤ)) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ n => (L n : ℤ) + if n = 27 then 1 else 0) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, R.readout () () (n+27) + 6 =
    7 * (R.readout () () (n+26) + 6) + 103 * (R.readout () () (n+25) + 6) - 365 * (R.readout () ()
      (n+24) + 6) - 2896 * (R.readout () () (n+23) + 6) + 7168 * (R.readout () () (n+22) + 6) +
      32291 * (R.readout () () (n+21) + 6) - 75471 * (R.readout () () (n+20) + 6) - 161805 *
      (R.readout () () (n+19) + 6) + 426135 * (R.readout () () (n+18) + 6) + 333692 * (R.readout ()
      () (n+17) + 6) - 1225001 * (R.readout () () (n+16) + 6) - 155206 * (R.readout () () (n+15) +
      6) + 1850161 * (R.readout () () (n+14) + 6) - 363389 * (R.readout () () (n+13) + 6) - 1524689
      * (R.readout () () (n+12) + 6) + 557502 * (R.readout () () (n+11) + 6) + 690388 * (R.readout
      () () (n+10) + 6) - 312941 * (R.readout () () (n+9) + 6) - 166928 * (R.readout () () (n+8) +
      6) + 81406 * (R.readout () () (n+7) + 6) + 19997 * (R.readout () () (n+6) + 6) - 9672 *
      (R.readout () () (n+5) + 6) - 906 * (R.readout () () (n+4) + 6) + 420 * (R.readout () () (n+3)
      + 6)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have ha := recurrence 0
  have hb := h 0
  change ((L 27 : ℤ) + 1) + 6 =
    7 * (((L 26 : ℤ) + 0) + 6) + 103 * (((L 25 : ℤ) + 0) + 6) - 365 * (((L 24 : ℤ) + 0) + 6) - 2896
      * (((L 23 : ℤ) + 0) + 6) + 7168 * (((L 22 : ℤ) + 0) + 6) + 32291 * (((L 21 : ℤ) + 0) + 6) -
      75471 * (((L 20 : ℤ) + 0) + 6) - 161805 * (((L 19 : ℤ) + 0) + 6) + 426135 * (((L 18 : ℤ) + 0)
      + 6) + 333692 * (((L 17 : ℤ) + 0) + 6) - 1225001 * (((L 16 : ℤ) + 0) + 6) - 155206 * (((L 15 :
      ℤ) + 0) + 6) + 1850161 * (((L 14 : ℤ) + 0) + 6) - 363389 * (((L 13 : ℤ) + 0) + 6) - 1524689 *
      (((L 12 : ℤ) + 0) + 6) + 557502 * (((L 11 : ℤ) + 0) + 6) + 690388 * (((L 10 : ℤ) + 0) + 6) -
      312941 * (((L 9 : ℤ) + 0) + 6) - 166928 * (((L 8 : ℤ) + 0) + 6) + 81406 * (((L 7 : ℤ) + 0) +
      6) + 19997 * (((L 6 : ℤ) + 0) + 6) - 9672 * (((L 5 : ℤ) + 0) + 6) - 906 * (((L 4 : ℤ) + 0) +
      6) + 420 * (((L 3 : ℤ) + 0) + 6) at hb
  linarith
private theorem actual_dependence :
    actual.readout () () 2 ≠ actual.readout () () 3 := by
  have h2 := initial_values 0
  have h3 := initial_values 1
  norm_num at h2 h3
  change (L 2 : ℤ) ≠ (L 3 : ℤ)
  omega
def family : Registration arena (type_of% @recurrence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@recurrence, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 2, 3, actual_dependence⟩
def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@recurrence) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer.Recurrence.auditUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer.Recurrence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => (L n : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Recurrence
namespace ClassRep
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer (Col relabel)
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Col) (fun _ => Col)
def actual : Realization signature :=
  realize signature (fun _ _ c => representatives (orbit c)) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0,0,0,0,0,1)) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature
  Law R := ∀ c : Col, ∃ e : Equiv.Perm (Fin 3), relabel e c = R.readout () () c
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨e, he⟩ := h (0,0,0,0,0,0)
  have h0 := congrArg Prod.fst he
  have h1 := congrArg (fun c : Col => c.2.2.2.2.2) he
  change e 0 = 0 at h0
  change e 0 = 1 at h1
  exact (by decide : (0 : Fin 3) ≠ 1) (h0.symm.trans h1)
private theorem actual_dependence :
    actual.readout () () (0,0,0,0,0,0) ≠ actual.readout () () (0,0,0,0,0,1) := by
  decide

def family : Registration arena (type_of% @class_rep) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@class_rep, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), (0,0,0,0,0,0), (0,0,0,0,0,1), actual_dependence⟩
def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@class_rep) (Realization signature) Type Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer.ClassRep.auditUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer.ClassRep.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end ClassRep
end
end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer

open _root_.D5.S3.ConceptDynamics.InformationEscape
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace QuotientRows

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer

private def flat : Col := (0, 0, 0, 0, 0, 0)

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Col (fun _ => Fin 51) (fun _ => ℤ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ b s => Q (cls b) s)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (b : Col) (s : Fin 51),
    (∑ c : Col, if compatible b c ∧ cls c = s then (1 : ℤ) else 0) =
      R.readout () b s

abbrev sourceScope := type_of% (@quotient_rows)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := (quotient_rows flat 1).symm.trans (h flat 1)
  have nonzero : Q (cls flat) 1 ≠ 0 := by decide +kernel
  exact nonzero eq

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨flat, 0, 1, ?_⟩
  decide +kernel

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@quotient_rows), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@quotient_rows) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer.quotient_rows.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer.QuotientRows.family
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
    (fun _ b s => Q (cls b) s)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end QuotientRows

namespace PowerPolynomial

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer

private theorem nonnegative (m : ℕ) (i : Fin 51) :
    0 ≤ ((Q ^ m).mulVec (1 : Fin 51 → ℤ)) i := by
  have entries : ∀ i j : Fin 51, 0 ≤ Q i j := by
    intro i
    fin_cases i <;> decide +kernel
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      change 0 ≤ ∑ j : Fin 51, Q i j * ((Q ^ m).mulVec (1 : Fin 51 → ℤ)) j
      exact Finset.sum_nonneg fun j _ => mul_nonneg (entries i j) (ih j)

private theorem zeroRow (m : ℕ) :
    ((Q ^ (m + 1)).mulVec (1 : Fin 51 → ℤ)) 0 = 0 := by
  have entries : ∀ j : Fin 51, Q 0 j = 0 := by decide +kernel
  rw [pow_succ', ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, entries]

private theorem positiveLoop (m : ℕ) :
    0 < ((Q ^ m).mulVec (1 : Fin 51 → ℤ)) 1 := by
  have row : ∀ j : Fin 51, 0 ≤ Q 1 j := by decide +kernel
  have loop : 0 < Q 1 1 := by decide +kernel
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      change 0 < ∑ j : Fin 51, Q 1 j * ((Q ^ m).mulVec (1 : Fin 51 → ℤ)) j
      exact (mul_pos loop ih).trans_le (Finset.single_le_sum
        (f := fun j : Fin 51 => Q 1 j * ((Q ^ m).mulVec (1 : Fin 51 → ℤ)) j)
        (fun j _ => mul_nonneg (row j) (nonnegative m j)) (Finset.mem_univ 1))

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 51) (fun _ => ℤ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ s => ((Q ^ (1 + 24)).mulVec (1 : Fin 51 → ℤ)) s)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => R.readout () () =
    ∑ j : Fin 24, coefficients j • (Q ^ (1 + j.val)).mulVec (1 : Fin 51 → ℤ)

abbrev sourceScope := type_of% (@power_polynomial)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := congrFun (power_polynomial.trans h.symm) 1
  exact (ne_of_gt (positiveLoop 25)) eq

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  change ((Q ^ (1 + 24)).mulVec (1 : Fin 51 → ℤ)) 0 ≠
    ((Q ^ (1 + 24)).mulVec (1 : Fin 51 → ℤ)) 1
  rw [show 1 + 24 = 24 + 1 by decide, zeroRow]
  exact ne_of_lt (positiveLoop 25)

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@power_polynomial), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@power_polynomial) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer.power_polynomial.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer.PowerPolynomial.family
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
    (fun _ _ s => ((Q ^ (1 + 24)).mulVec (1 : Fin 51 → ℤ)) s)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PowerPolynomial

end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer
