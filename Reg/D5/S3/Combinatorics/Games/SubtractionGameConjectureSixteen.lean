import D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen

open LeanInformationAudit
open _root_.D5.S0.Certificates.SelfInterestConventionDeviationGain (AvA outcome)
open _root_.D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen (conjecture16)
open _root_.D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen.ShortMove (scoreAt)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

private abbrev MoveTriple := Σ _ : Nat, Σ _ : Nat, Nat

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature MoveTriple (fun _ => Nat) (fun _ => Int)

private def scoreReadout : Realization signature :=
  realize signature (fun _ p heap => scoreAt [p.1, p.2.1, p.2.2] heap) (fun e => nomatch e)

private def shiftedScore : Realization signature :=
  realize signature (fun _ p heap => scoreAt [p.1, p.2.1, p.2.2] heap + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b c : Nat), 0 < a → a < b → b < c → (b ≤ 2*a ∨ c ≥ b+a) →
    ∀ heap : Nat, R.readout () ⟨a, b, c⟩ heap =
      ((outcome [a,b,c] AvA heap).1 : Int) - ((outcome [a,b,c] AvA heap).2 : Int)

private theorem shifted_rejected : ¬ arena.Law shiftedScore := by
  intro shifted
  have changed := shifted 1 2 3 (by decide) (by decide) (by decide) (by decide) 0
  have original := conjecture16 1 2 3 (by decide) (by decide) (by decide) (by decide) 0
  change scoreAt [1,2,3] 0 + 1 = _ at changed
  omega

private theorem score_depends_on_heap : ObservationalDependence signature scoreReadout := by
  intro role
  cases role
  refine ⟨⟨1, 2, 3⟩, 0, 1, ?_⟩
  change scoreAt [1,2,3] 0 ≠ scoreAt [1,2,3] 1
  decide

def scoreAgreement : Registration arena (type_of% @conjecture16) where
  actual := scoreReadout
  bridge := Iff.rfl
  variation := ⟨conjecture16, shiftedScore, shifted_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ shifted_rejected
  dependence := score_depends_on_heap

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conjecture16) (Realization signature) Unit Unit where
  unitName := .str ``conjecture16 "__information_unit"
  realizationName := ``scoreAgreement
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨scoreAgreement⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p heap => scoreAt [p.1, p.2.1, p.2.2] heap)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen
