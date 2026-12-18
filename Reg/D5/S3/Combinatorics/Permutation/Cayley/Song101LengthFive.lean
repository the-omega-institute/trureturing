import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive
import D5.S3.Combinatorics.Permutation.Cayley.Song1011111
import D5.S3.Combinatorics.Permutation.Cayley.Song101Last
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Combinatorics.Permutation.Cayley
open _root_.D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song1011111
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song101Last
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song101Symmetry
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive

noncomputable section

abbrev Params := Σ _ : ℕ, ℕ

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun _ => CayleyWord 4) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ nk p => rankAvoiderCount nk.1 nk.2 p) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ p : CayleyWord 4,
    (∀ n k : ℕ, R.readout () ⟨n, k⟩ p = rankAvoiderCount n k pattern1112) ↔ p ∈ triplePatterns

def rejected : Realization signature :=
  realize signature (fun _ nk p => rankAvoiderCount nk.1 nk.2 p + 1) (fun e => nomatch e)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hp : pattern1112 ∈ triplePatterns :=
    (exact_maximum_equivalent_1112_iff pattern1112).1 (fun _ _ => rfl)
  have bad := ((h pattern1112).2 hp) 5 3
  change rankAvoiderCount 5 3 pattern1112 + 1 = rankAvoiderCount 5 3 pattern1112 at bad
  omega

theorem pattern1111_not_mem : pattern1111 ∉ triplePatterns := by
  intro h
  simp only [triplePatterns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;>
    exact (by decide : (1 : ℕ) ≠ 2) (congrArg Sigma.fst h)

def registration : Registration arena (type_of% (@exact_maximum_equivalent_1112_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exact_maximum_equivalent_1112_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨(⟨5, 3⟩ : Params), pattern1111, pattern1112, ?_⟩
    change rankAvoiderCount 5 3 pattern1111 ≠ rankAvoiderCount 5 3 pattern1112
    intro h
    have hp : pattern1112 ∈ triplePatterns :=
      (exact_maximum_equivalent_1112_iff pattern1112).1 (fun _ _ => rfl)
    have hc := (rankAvoiderCount_five_three_eq_137_iff pattern1112).2 hp
    exact pattern1111_not_mem ((rankAvoiderCount_five_three_eq_137_iff pattern1111).1 (h.trans hc))

set_option linter.style.longLine false in
def registration_1 :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0} (@exact_maximum_equivalent_1112_iff)
      (type_of% (realize signature (fun _ nk p => rankAvoiderCount nk.1 nk.2 p) (fun e => nomatch e))) Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive.exact_maximum_equivalent_1112_iff
    "Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive/Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive.arena/[anonymous]")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ nk p => rankAvoiderCount nk.1 nk.2 p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive
    definition := none
    coordinates := #[1,2]
    readouts := #[{
      path := #["body","fn","arg","body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"]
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

end Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive

#print axioms Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive.registration
#print axioms Reg.D5.S3.Combinatorics.Permutation.Cayley.Song101LengthFive.registration_1
