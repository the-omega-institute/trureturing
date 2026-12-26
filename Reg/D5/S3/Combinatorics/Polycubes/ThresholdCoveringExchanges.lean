import D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
import Reg.D5.S3.Combinatorics.Polycubes.ThresholdEightSingleAxis
import Reg.Support.SingleDependentReadout

/-! The column-change observations for covering-anchor exchanges. -/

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

private abbrev outsideArena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D K L : Finset (Fin k)} {t z d : Fin k}
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : B ∩ D = K) (_ : B ∪ D = univ)
    (_ : t ∈ L) (_ : t ∉ K)
    (_ : A ∩ C = L) (_ : A ∩ B = L)
    (_ : K = ∅ ∨ L = insert t K) (_ : C \ B = {z})
    (_ : d ∈ D) (_ : d ∉ A) (_ : d ∉ C)
    (_ : K.Nonempty → ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r * K.card ≤ carrierCost r S T), False

private def outsideWeights : Fin 7 → ℕ := ![3,2,1,1,2,1,2]

private theorem matchOutsideSource
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    outsideArena.Law T ↔ (type_of% @single_outside_axis_exchange_excluded) := by
  simp only [observe]

private def sampleA : Finset (Fin 7) := {0,3,4}
private def sampleB : Finset (Fin 7) := {0,1,2}
private def sampleC : Finset (Fin 7) := {0,1,5}
private def sampleD : Finset (Fin 7) := {3,4,5,6}

local instance (S : Finset (Fin 7)) : Decidable (minimalWinner outsideWeights 6 S) := by
  unfold minimalWinner winning
  infer_instance

private theorem rejectOutsideRelaxation : ¬ outsideArena.Law relaxedReadout := by
  intro law
  let Winning := {S : Finset (Fin 7) // minimalWinner outsideWeights 6 S}
  have mA : minimalWinner outsideWeights 6 sampleA := by decide +kernel
  let _ : Nonempty Winning := ⟨⟨sampleA, mA⟩⟩
  classical
  have positive := Fintype.card_pos (α := Winning)
  let n := Fintype.card Winning - 1
  have size : n + 1 = Fintype.card Winning := by dsimp [n]; omega
  let e : Fin (n+1) ≃ Winning := (finCongr size).trans (Fintype.equivFin Winning).symm
  have complete (S : Finset (Fin 7)) :
      minimalWinner outsideWeights 6 S ↔ ∃ i, (e i).val = S := by
    constructor
    · intro wins
      obtain ⟨i,hi⟩ := e.surjective ⟨S,wins⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  exact law (r := 7) (fun i => (e i).val) complete (fun _ => Nat.zero_le _)
    (A := sampleA) (B := sampleB) (C := sampleC) (D := sampleD)
    (K := ∅) (L := {0}) (t := 0) (z := 5) (d := 6)
    mA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (mem_singleton_self _) (notMem_empty _)
    (by decide +kernel) (by decide +kernel) (Or.inl rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun h => (not_nonempty_empty h).elim)

def outsideChanges : Registration outsideArena (type_of% @single_outside_axis_exchange_excluded) where
  actual := actualReadout
  bridge := (matchOutsideSource actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(matchOutsideSource actualReadout (fun _ _ => rfl)).mpr
    (@single_outside_axis_exchange_excluded), relaxedReadout, rejectOutsideRelaxation⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejectOutsideRelaxation
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def outsideChangesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@single_outside_axis_exchange_excluded) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges.single_outside_axis_exchange_excluded
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges.outsideChanges
  realizationSource := none
  generated := false
  arena := .source ⟨outsideArena⟩
  objectArena := .source ⟨outsideArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source outsideArena ⟨outsideChanges⟩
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
      path := #["body", "body", "body", "body", "body", "body", "body",
        "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev sharedCoreArena : Arena where
  signature := signature
  Law T := ∀ {k n r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n+1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D K L : Finset (Fin k)} {t z d : Fin k}
    (_ : minimalWinner w q A) (_ : minimalWinner w q B)
    (_ : minimalWinner w q C) (_ : minimalWinner w q D)
    (_ : B ∩ D = K) (_ : B ∪ D = univ)
    (_ : t ∈ L) (_ : t ∉ K)
    (_ : A ∩ C = L) (_ : A ∩ B = L)
    (_ : K ⊆ L) (_ : C \ B = {z})
    (_ : d ∈ D) (_ : d ∉ A) (_ : d ∉ C)
    (_ : K.Nonempty → ∀ S T, minimalWinner w q S → minimalWinner w q T →
      k + r * K.card ≤ carrierCost r S T), False

private theorem matchSharedCoreSource
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    sharedCoreArena.Law T ↔ (type_of% @single_outside_axis_exchange_with_shared_core_excluded) := by
  simp only [observe]

private theorem rejectSharedCoreRelaxation : ¬ sharedCoreArena.Law relaxedReadout := by
  intro law
  apply rejectOutsideRelaxation
  intro k n r w q rows complete bound A B C D K L t z d mA mB mC mD
    core cover tL tK meet aB shape cOut dD dA dC minimum
  have common : K ⊆ L := by
    rcases shape with empty | insertAxis
    · rw [empty]
      exact empty_subset _
    · rw [insertAxis]
      exact subset_insert _ _
  exact law rows complete bound mA mB mC mD core cover tL tK meet aB common cOut
    dD dA dC minimum

def sharedCoreChanges : Registration sharedCoreArena (type_of% @single_outside_axis_exchange_with_shared_core_excluded) where
  actual := actualReadout
  bridge := (matchSharedCoreSource actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(matchSharedCoreSource actualReadout (fun _ _ => rfl)).mpr
    (@single_outside_axis_exchange_with_shared_core_excluded), relaxedReadout, rejectSharedCoreRelaxation⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejectSharedCoreRelaxation
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def sharedCoreChangesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@single_outside_axis_exchange_with_shared_core_excluded) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges.single_outside_axis_exchange_with_shared_core_excluded
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges.sharedCoreChanges
  realizationSource := none
  generated := false
  arena := .source ⟨sharedCoreArena⟩
  objectArena := .source ⟨sharedCoreArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source sharedCoreArena ⟨sharedCoreChanges⟩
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
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdCoveringExchanges
