import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permutation.Cayley.Song101EGF
import D5.S3.Combinatorics.Permutation.Cayley.Song1011111
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song1011111
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song101EGF
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit PowerSeries

namespace Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101EGF

noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature
    (fun _ k n => coeff n ((X + C (1/2 : ℚ) * X^2 + C (1/6 : ℚ) * X^3)^k))
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ n k : ℕ,
    (rankAvoiderCount n k pattern1111 : ℚ) = (n.factorial : ℚ) * R.readout () k n

def rejected : Realization signature :=
  realize signature (fun _ k n => actual.readout () k n + 1) (fun e => nomatch e)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h 0 0
  have good := rankAvoiderCount_1111_coeff 0 0
  change (rankAvoiderCount 0 0 pattern1111 : ℚ) =
    ((Nat.factorial 0 : ℕ) : ℚ) * (actual.readout () 0 0 + 1) at bad
  rw [good] at bad
  simp [actual, realize] at bad

def registration : Registration arena (type_of% (@rankAvoiderCount_1111_coeff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rankAvoiderCount_1111_coeff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨(0 : ℕ), (0 : ℕ), (1 : ℕ), ?_⟩
    simp [actual, realize, coeff_one]
    exact (one_ne_zero : (1 : ℚ) ≠ 0)

set_option linter.style.longLine false in
def registration_1 :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0} (@rankAvoiderCount_1111_coeff)
      (type_of% (realize signature (fun _ k n => coeff n ((X + C (1/2 : ℚ) * X^2 + C (1/6 : ℚ) * X^3)^k)) (fun e => nomatch e))) Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Permutation.Cayley.Song101EGF.rankAvoiderCount_1111_coeff
    "Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101EGF/Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101EGF.arena/[anonymous]")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101EGF.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k n => coeff n ((X + C (1/2 : ℚ) * X^2 + C (1/6 : ℚ) * X^3)^k)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.Cayley.Song101EGF
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","arg","arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn","arg","arg"]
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

end Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101EGF

#print axioms Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101EGF.registration
#print axioms Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101EGF.registration_1
