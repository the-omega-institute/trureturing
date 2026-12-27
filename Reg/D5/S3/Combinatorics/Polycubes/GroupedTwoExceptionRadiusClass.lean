import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass
import D5.S3.Combinatorics.Polycubes.NaturalThresholdTwoExceptionRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Multiplier parity in the classification of positive even-radius gaps. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open LeanInformationAudit

open private evenScale twoPointGap from
  D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass
open private witness from
  D5.S3.Combinatorics.Polycubes.NaturalThresholdTwoExceptionRefutation

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n % 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (_ : Function.Surjective rows)
    (a b : ↥(groups M)) (_ : a ≠ b)
    (_ : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (base : ℝ) (_ : IsGreatest (realScores M 2 rows) base),
    (∀ h, 0 < h → ¬ twoPointGap M rows base h) ∨
      ∃ d : ℕ, IsLeast {j : ℕ | 0 < j ∧ evenScale base j} d ∧ ∀ h, 0 < h →
        (twoPointGap M rows base h ↔ ∃ n : ℕ, h = n*d ∧ V.readout () () n = 1)

private theorem rejects_constant : ¬ arena.Law rejected := by
  intro law
  obtain ⟨_,_,M,R,a,b,_,onto,distinct,regular,grid,real⟩ := witness
  have baseGap : twoPointGap M R 2 1 := ⟨0, grid, by norm_num⟩
  rcases law M R onto a b distinct regular 2 real with empty | ⟨d,_,membership⟩
  · exact empty 1 (by decide) baseGap
  · obtain ⟨_,_,opposite⟩ := (membership 1 (by decide)).mp baseGap
    exact Nat.zero_ne_one opposite

def multiplierFamily : Registration arena (type_of% @gap_period) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gap_period,rejected,rejects_constant⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_constant
  dependence := by
    intro _
    refine ⟨(),0,1,?_⟩
    change (0 : ℕ) % 2 ≠ 1 % 2
    exact Nat.zero_ne_one

def multiplierAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gap_period) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass.gap_period "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass.multiplierFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨multiplierFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n % 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "body", "arg", "body", "body", "arg", "arg", "body",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass
