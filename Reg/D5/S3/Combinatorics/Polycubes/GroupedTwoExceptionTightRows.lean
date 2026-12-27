import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows
import Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionGap
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The exact score readout of a tight row for each exceptional membership pair. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows

open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private def tightActual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private abbrev tightArena : Arena where
  signature := signature
  Law T := ∀ {k m r : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (_ : Function.Surjective rows)
    (a b : ↥(groups M)) (_ : a ≠ b)
    (_ : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (_ : r % 2 = 0) (p : ℤ) (_ : groupedBest M r rows = some p)
    (s : ℝ) (_ : (p : ℝ) + 2 ≤ s)
    (x : ↥(groups M) → ℝ) (_ : ∀ g, 0 ≤ x g ∧ x g ≤ (groupCapacity r g : ℝ))
    (_ : ∀ i, s ≤ originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i)
    (ea eb : Bool), ∃ i,
      groupMember rows i a = ea ∧ groupMember rows i b = eb ∧
        T.readout () ()
          (originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i) s

private theorem tight_rejected_law : ¬ tightArena.Law rejected := by
  intro law
  obtain ⟨M, rows, a, b, onto, distinct, regular, grid, real⟩ :=
    GroupedTwoExceptionGap.paired_star_gap_witness
  obtain ⟨x, hx, hrows⟩ := real
  obtain ⟨_, _, _, impossible⟩ := law (r := 2) M rows onto a b distinct regular
    (by decide) 0 grid 2 (by norm_num) x hx hrows false false
  exact impossible

def tightFamily : Registration tightArena (type_of% @tight_exception_rows) where
  actual := tightActual
  bridge := Iff.rfl
  variation := ⟨@tight_exception_rows, rejected, tight_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ tight_rejected_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro equal
    have bad : (1 : ℝ) = 0 := Eq.mp (congrFun equal 0) rfl
    exact one_ne_zero bad

def tightAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tight_exception_rows) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows.tight_exception_rows "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows.tightFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tightArena⟩
  objectArena := .source ⟨tightArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source tightArena ⟨tightFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "arg",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows
