import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song101Last
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence

noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ k length => count1112 length (k + 1)) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ n k : ℕ,
    R.readout () k (n + 2) =
      count1112 (n + 1) (k + 1) + (n + 2) * count1112 (n + 1) k +
        (n + 1).choose 2 * count1112 n k

def rejected : Realization signature :=
  realize signature (fun _ k length => count1112 length (k + 1) + 1) (fun e => nomatch e)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h 0 0
  change count1112 (0 + 2) (0 + 1) + 1 = _ at bad
  have good := count1112_recurrence 0 0
  omega

def registration : Registration arena (type_of% (@count1112_recurrence)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨count1112_recurrence, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨(1 : ℕ), (2 : ℕ), (3 : ℕ), ?_⟩
    change count1112 2 2 ≠ count1112 3 2
    have h21 : count1112 2 1 = 1 := by
      simpa [count1112_empty, count1112_single] using count1112_recurrence 0 0
    have h22 : count1112 2 2 = 2 := by
      simpa [count1112_empty, count1112_single] using count1112_recurrence 0 1
    have h32 : count1112 3 2 = 6 := by
      simpa [h21, h22, count1112_single] using count1112_recurrence 1 1
    rw [h22, h32]
    decide

set_option linter.style.longLine false in
def registration_1 :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0} (@count1112_recurrence)
      (type_of% (realize signature (fun _ k length => count1112 length (k + 1)) (fun e => nomatch e))) Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence.count1112_recurrence
    "Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence/Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence.arena/[anonymous]")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k length => count1112 length (k + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn","arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

end

end Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence

#print axioms Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence.registration
#print axioms Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence.registration_1
