import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analysis.IntervalStreams.MachinEnclosure
import Reg.Support.UniverseSingleReadout

/-! Observations of the lower endpoint and of the width. The statements with an explicit width and
with the factor twenty-five contain core products of natural numbers and have no registration
here. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Analysis.IntervalStreams.MachinEnclosure
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Analysis.IntervalStreams.MachinEnclosure
open Omega (FiniteRatio)
open Omega.Arithmetic.Machin

private theorem not_less {x y : FiniteRatio} (h : FiniteRatio.Lt x y) : ¬ x = y := fun e =>
  FiniteRatio.lt_irrefl y (e ▸ h)

private theorem width_positive :
    FiniteRatio.Lt FiniteRatio.zero (machinEnclosure Omega.Nat.zero).width :=
  let s := machin_strictly_nested Omega.Nat.zero
  FiniteRatio.sub_pos_iff.mpr
    (FiniteRatio.lt_of_lt_of_le s.left
      (FiniteRatio.lt_of_lt_of_le s.right.left s.right.right.left).left)

namespace Nested

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Omega.Nat) (fun _ => FiniteRatio)

def actual : Realization signature :=
  realize signature (fun _ _ x => (machinEnclosure x).lower)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => (machinEnclosure Omega.Nat.zero.succ).lower) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ M : Omega.Nat,
    Omega.And (FiniteRatio.Lt (R.readout () () M) (machinEnclosure M.succ).lower)
      (Omega.And
        (FiniteRatio.Lt (machinEnclosure M.succ).lower (machinEnclosure M.succ).upper)
        (FiniteRatio.Lt (machinEnclosure M.succ).upper (machinEnclosure M).upper))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact not_less (h Omega.Nat.zero).left rfl

theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), Omega.Nat.zero, Omega.Nat.zero.succ,
    not_less (machin_strictly_nested Omega.Nat.zero).left⟩

def family : Registration arena (type_of% @machin_strictly_nested) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@machin_strictly_nested, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@machin_strictly_nested) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.IntervalStreams.MachinEnclosure.Nested.machin_strictly_nested
  realizationName := `Reg.D5.S3.Analysis.IntervalStreams.MachinEnclosure.Nested.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => (machinEnclosure x).lower)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.MachinEnclosure
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nested

namespace Precision

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Omega.Nat) (fun _ => FiniteRatio)

def actual : Realization signature :=
  realize signature (fun _ _ x => (machinEnclosure x).width)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => FiniteRatio.one) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (ε : FiniteRatio) (_ : FiniteRatio.Lt FiniteRatio.zero ε) (M : Omega.Nat)
    (_ : Omega.Nat.le (machinPrecision ε) M), FiniteRatio.Lt (R.readout () () M) ε

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact not_less (h FiniteRatio.one FiniteRatio.zero_lt_one _ (Omega.Nat.le_refl _)) rfl

theorem dependence : ObservationalDependence signature actual := by
  intro _
  let ε := (machinEnclosure Omega.Nat.zero).width
  have positive : FiniteRatio.Lt FiniteRatio.zero ε := width_positive
  exact ⟨(), machinPrecision ε, Omega.Nat.zero,
    not_less (machin_width_below ε positive _ (Omega.Nat.le_refl _))⟩

def family : Registration arena (type_of% @machin_width_below) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@machin_width_below, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@machin_width_below) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.IntervalStreams.MachinEnclosure.Precision.machin_width_below
  realizationName := `Reg.D5.S3.Analysis.IntervalStreams.MachinEnclosure.Precision.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => (machinEnclosure x).width)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.MachinEnclosure
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Precision

end Reg.D5.S3.Analysis.IntervalStreams.MachinEnclosure
