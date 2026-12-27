import D5.S3.Combinatorics.Polycubes.ThresholdCoveringOneGain
import Reg.D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis
import Reg.Support.SingleDependentReadout

/-! The column-change observation for covering anchors with one gained axis. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringOneGain

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdCoveringOneGain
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
    {A B C D K : Finset (Fin k)} {t : Fin k}
    (_ : B ∩ D = K) (_ : B ∪ D = univ) (_ : t ∉ K)
    (_ : A ∩ C = insert t K) (_ : A ≠ C)
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : A.card % 2 = C.card % 2)
    (_ : B.card % 2 ≠ A.card % 2) (_ : D.card % 2 ≠ A.card % 2)
    (_ : 1 ≤ r) (_ : carrierCost r A C = k+r*K.card)
    (_ : ∀ S T, minimalWinner w q S → minimalWinner w q T → k+r*K.card ≤ carrierCost r S T), False

private theorem observation_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    arena.Law T ↔ (type_of% @covering_one_gain_excludes_opposite_optima) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨w,q,n,rows,A,B,C,D,g,t,complete,mA,mB,mC,mD,core,cover,tg,meet,
    aSize,cSize,bSize,dSize,cost,minimum,_⟩ := ThresholdEightSingleAxis.relaxed_eleven_axis_pair
  have distinct : A ≠ C := by
    intro h
    have overlap : (A ∩ C).card = 2 := by rw [meet,card_pair tg.symm]
    rw [← h,inter_self,aSize] at overlap
    omega
  exact law (r := 3) rows complete (fun _ => Nat.zero_le _)
    core cover (by simpa using tg) (by rw [meet]; exact pair_comm _ _) distinct
    mA mB mC mD (by omega) (by omega) (by omega) (by decide)
    (by simpa using cost) (fun S T mS mT => by simpa using minimum S T mS mT)


def columnChanges : Registration arena (type_of% @covering_one_gain_excludes_opposite_optima) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@covering_one_gain_excludes_opposite_optima), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covering_one_gain_excludes_opposite_optima) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdCoveringOneGain.covering_one_gain_excludes_opposite_optima
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringOneGain.columnChanges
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
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdCoveringOneGain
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
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringOneGain
