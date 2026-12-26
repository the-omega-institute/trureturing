import D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
import Reg.D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis
import Reg.Support.SingleDependentReadout

/-! The column-change observations for the two covering-anchor exchanges. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers
open _root_.D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Fin n)) (fun _ => ℕ)

private def actualReadout : Realization signature :=
  realize signature (fun _ _ indices => indices.card) (fun e => nomatch e)

private def relaxedReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)


private abbrev crossingArena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ} {w : Fin k → ℕ} {q target : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D : Finset (Fin k)} 
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : B ∩ D ⊆ A ∩ C) (_ : B ∪ D = univ) (_ : B ≠ D)

    (_ : 1 ≤ r) (_ : A ∩ C ⊆ B)
    (_ : ((A \ C) ∩ B).Nonempty) (_ : ((A \ C) \ B).Nonempty)
    (_ : ((C \ A) ∩ B).Nonempty) (_ : ((C \ A) \ B).Nonempty)
    (_ : carrierCost r A C = target)
    (_ : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T), False

private theorem matchCrossingSource
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    crossingArena.Law T ↔ (type_of% @crossing_pairs_excluded_on_shared_anchor) := by
  simp only [observe]


private theorem rejectCrossingRelaxation : ¬ crossingArena.Law relaxedReadout := by
  intro claim
  obtain ⟨w,q,n,rows,A,B,C,D,g,t,complete,mA,mB,mC,mD,core,cover,tg,meet,
    aSize,cSize,bSize,dSize,cost,minimum,aPrivate,cPrivate,iB,jB,iOut,jOut,kOut,lOut,onB⟩ :=
    ThresholdEightSingleAxis.relaxed_eleven_axis_pair
  have common : B ∩ D ⊆ A ∩ C := by rw [core,meet]; simp
  have distinct : B ≠ D := by
    intro eq
    have one : (B ∩ D).card = 1 := by rw [core,card_singleton]
    rw [← eq,inter_self,bSize] at one
    omega
  exact claim (r := 3) rows complete (fun _ => Nat.zero_le _) mA mB mC mD common cover distinct
    (by decide) (meet.symm ▸ onB)
    ⟨1,mem_inter.mpr ⟨aPrivate (by decide),iB⟩⟩
    ⟨5,mem_sdiff.mpr ⟨aPrivate (by decide),iOut⟩⟩
    ⟨2,mem_inter.mpr ⟨cPrivate (by decide),jB⟩⟩
    ⟨7,mem_sdiff.mpr ⟨cPrivate (by decide),kOut⟩⟩
    cost minimum

def crossingChanges : Registration crossingArena (type_of% @crossing_pairs_excluded_on_shared_anchor) where
  actual := actualReadout
  bridge := (matchCrossingSource actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(matchCrossingSource actualReadout (fun _ _ => rfl)).mpr
    (@crossing_pairs_excluded_on_shared_anchor), relaxedReadout, rejectCrossingRelaxation⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejectCrossingRelaxation
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def crossingChangesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@crossing_pairs_excluded_on_shared_anchor) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges.crossing_pairs_excluded_on_shared_anchor
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges.crossingChanges
  realizationSource := none
  generated := false
  arena := .source ⟨crossingArena⟩
  objectArena := .source ⟨crossingArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source crossingArena ⟨crossingChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ indices => indices.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev twoReplacementsArena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ} {w : Fin k → ℕ} {q target : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D : Finset (Fin k)} {a b c d : Fin k}
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : B ∩ D ⊆ A ∩ C) (_ : B ∪ D = univ) (_ : B ≠ D)
    (_ : a ∈ A) (_ : a ∉ C) (_ : b ∈ A) (_ : b ∉ C)
    (_ : c ∈ C) (_ : c ∉ A) (_ : d ∈ C) (_ : d ∉ A)
    (_ : a ≠ b) (_ : c ≠ d)
    (_ : a ∈ B ↔ b ∈ B) (_ : a ∈ B ↔ c ∈ B) (_ : a ∈ B ↔ d ∈ B)
    (_ : 1 ≤ r) 
    (_ : carrierCost r A C = target)
    (_ : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      target ≤ carrierCost r S T), False

private theorem matchTwoReplacementsSource
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    twoReplacementsArena.Law T ↔ (type_of% @two_private_axes_on_same_side_excluded) := by
  simp only [observe]


private theorem rejectTwoReplacementsRelaxation : ¬ twoReplacementsArena.Law relaxedReadout := by
  intro claim
  obtain ⟨w,q,n,rows,A,B,C,D,g,t,complete,mA,mB,mC,mD,core,cover,tg,meet,
    aSize,cSize,bSize,dSize,cost,minimum,aPrivate,cPrivate,iB,jB,iOut,jOut,kOut,lOut,onB⟩ :=
    ThresholdEightSingleAxis.relaxed_eleven_axis_pair
  have common : B ∩ D ⊆ A ∩ C := by rw [core,meet]; simp
  have distinct : B ≠ D := by
    intro eq
    have one : (B ∩ D).card = 1 := by rw [core,card_singleton]
    rw [← eq,inter_self,bSize] at one
    omega
  obtain ⟨aA,aC⟩ := mem_sdiff.mp (aPrivate (show (5 : Fin 11) ∈ {1,5,6} by decide))
  obtain ⟨bA,bC⟩ := mem_sdiff.mp (aPrivate (show (6 : Fin 11) ∈ {1,5,6} by decide))
  obtain ⟨cC,cA⟩ := mem_sdiff.mp (cPrivate (show (7 : Fin 11) ∈ {2,7,8} by decide))
  obtain ⟨dC,dA⟩ := mem_sdiff.mp (cPrivate (show (8 : Fin 11) ∈ {2,7,8} by decide))
  exact claim (r := 3) rows complete (fun _ => Nat.zero_le _) mA mB mC mD common cover distinct
    aA aC bA bC cC cA dC dA (by decide) (by decide)
    (iff_of_false iOut jOut) (iff_of_false iOut kOut) (iff_of_false iOut lOut)
    (by decide) cost minimum

def twoReplacementsChanges : Registration twoReplacementsArena (type_of% @two_private_axes_on_same_side_excluded) where
  actual := actualReadout
  bridge := (matchTwoReplacementsSource actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(matchTwoReplacementsSource actualReadout (fun _ _ => rfl)).mpr
    (@two_private_axes_on_same_side_excluded), relaxedReadout, rejectTwoReplacementsRelaxation⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejectTwoReplacementsRelaxation
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def twoReplacementsChangesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_private_axes_on_same_side_excluded) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges.two_private_axes_on_same_side_excluded
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges.twoReplacementsChanges
  realizationSource := none
  generated := false
  arena := .source ⟨twoReplacementsArena⟩
  objectArena := .source ⟨twoReplacementsArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source twoReplacementsArena ⟨twoReplacementsChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ indices => indices.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
