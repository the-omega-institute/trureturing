import D5.S1.Digit.ThueMorseShiftStateCount
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! Source-bound audits for one residual occurrence and the attaining count. -/

namespace Reg.D5.S1.Digit.ThueMorseShiftStateCount

open _root_.D5.S0.Automata.DFAOStateLowerBound
open _root_.D5.S1.Digit.ThueMorseShiftStateCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u

private theorem one_readout_sensitivity (sig : Signature) [Subsingleton sig.Role] [IsEmpty sig.Anchor]
    (law : Realization sig → Prop) (actual rejected : Realization sig)
    (hbad : ¬ law rejected) :
    Sensitivity ⟨sig, law⟩ actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, ?_, hbad⟩
    · intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · funext a
      exact isEmptyElim a
  · intro a
    exact isEmptyElim a

namespace Residual

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => List Bool → Bool)

abbrev actual : Realization signature :=
  realize signature (fun _ c n => residual c n) (fun a => nomatch a)

abbrev rejected : Realization signature :=
  realize signature (fun _ c _ => residual c 1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ c n m : ℕ,
    R.readout () c n = residual c m ↔ profile c n = profile c m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hp := (h 0 0 1).mp rfl
  have h0 := congrFun hp ⟨0, by decide⟩
  exact Bool.false_ne_true h0

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  intro h
  exact Bool.false_ne_true (congrFun h [])

def family : Registration arena (type_of% (@residual_eq_iff_profile_eq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨residual_eq_iff_profile_eq, rejected, rejected_law⟩
  sensitivity := one_readout_sensitivity signature arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@residual_eq_iff_profile_eq) (Realization signature) Type Unit where
  unitName := `D5.S1.Digit.ThueMorseShiftStateCount.residual_eq_iff_profile_eq.__information_unit
  realizationName := `Reg.D5.S1.Digit.ThueMorseShiftStateCount.Residual.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c n => residual c n) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Digit.ThueMorseShiftStateCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Residual

namespace Count

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

abbrev actual : Realization signature :=
  realize signature (fun _ _ c => stateCount c) (fun a => nomatch a)

abbrev rejected : Realization signature :=
  realize signature (fun _ _ c => stateCount c + 1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ c : ℕ,
    Fintype.card (State c) = R.readout () () c ∧
      (∀ w, (machine c).evalOutput w = target c w) ∧
      (∀ q, ∃ w, (machine c).toDFA.eval w = q) ∧
      ∀ (Q : Type u) [Fintype Q] (A : DFAO Bool Bool Q),
        (∀ w, A.evalOutput w = target c w) → stateCount c ≤ Fintype.card Q

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hbad : Fintype.card (State 0) = stateCount 0 + 1 := (h 0).1
  have hgood := (exact_state_count.{u} 0).1
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by decide⟩

def family : Registration arena.{u} (type_of% (@exact_state_count.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exact_state_count, rejected, rejected_law⟩
  sensitivity := one_readout_sensitivity signature arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exact_state_count.{u}) (Realization signature) Type Unit where
  unitName := `D5.S1.Digit.ThueMorseShiftStateCount.exact_state_count.__information_unit
  realizationName := `Reg.D5.S1.Digit.ThueMorseShiftStateCount.Count.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => stateCount c) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Digit.ThueMorseShiftStateCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

#print axioms Residual.audit
#print axioms Count.audit

end Reg.D5.S1.Digit.ThueMorseShiftStateCount
