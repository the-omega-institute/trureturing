import D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain
import Reg.D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows
import Reg.Support.SingleDependentReadout

/-! The column-change observation for covering anchors with two gained axes and singleton private parts. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Fin n)) (fun _ => ℕ)

private def actualReadout : Realization signature :=
  realize signature (fun _ _ indices => indices.card) (fun e => nomatch e)

private def relaxedReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D K : Finset (Fin k)} {t x : Fin k}
    (_ : B ∩ D = K) (_ : B ∪ D = univ) (_ : k = K.card+2*r+4)
    (_ : 3 ≤ r) (_ : r % 2 = 1)
    (_ : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      (r+1)*K.card+2*r+4 ≤ carrierCost r S T)
    (_ : t ∉ K) (_ : x ∉ K) (_ : t ≠ x) (_ : A ∩ C = insert t (insert x K))
    (_ : A.card = K.card+3) (_ : C.card = K.card+3)
    (_ : B.card % 2 ≠ (K.card+3) % 2) (_ : D.card % 2 ≠ (K.card+3) % 2)
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D), False

private theorem observation_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    arena.Law T ↔ (type_of% @covering_two_gains_with_singleton_private_parts) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨w,q,n,rows,A,B,C,D,g,t,x,complete,mA,mB,mC,mD,core,cover,tg,xg,tx,meet,
    aSize,cSize,bOdd,dOdd,minimum⟩ := ThresholdElevenAxisRows.relaxed_two_gain_pair
  exact law (r := 3) rows complete (fun _ => Nat.zero_le _)
    core cover (by simp) (by decide) (by decide) (fun S T mS mT => by simpa using minimum S T mS mT)
    tg xg tx meet (by simpa using aSize) (by simpa using cSize)
    (by simp [bOdd]) (by simp [dOdd]) mA mB mC mD


def columnChanges : Registration arena (type_of% @covering_two_gains_with_singleton_private_parts) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@covering_two_gains_with_singleton_private_parts), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covering_two_gains_with_singleton_private_parts) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain.covering_two_gains_with_singleton_private_parts
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain.columnChanges
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨columnChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ indices => indices.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringTwoGain
