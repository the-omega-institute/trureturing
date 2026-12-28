import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open LeanInformationAudit

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ q => q) (fun e => nomatch e)

private def shifted : Realization signature :=
  realize signature (fun _ _ q => q+1) (fun e => nomatch e)

open _root_.Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima.OneExceptionZeroRadius
private abbrev realSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def realActual : Realization realSignature :=
  realize realSignature (fun _ _ q => q) (fun e => nomatch e)

private noncomputable def realShifted : Realization realSignature :=
  realize realSignature (fun _ _ q => q+1) (fun e => nomatch e)

private abbrev groupedArena : Arena where
  signature := realSignature
  Law V := ∀ {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (exception : ↥(groups M)), Function.Surjective rows →
    (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
    (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
    ∀ r : ℕ, 32*k+48 ≤ r → r % 2 = 1 →
      V.readout () () (sSup (realScores M (r+4) rows) -
        ((groupedBest M (r+4) rows).getD 0 : ℤ)) =
      sSup (realScores M r rows) - ((groupedBest M r rows).getD 0 : ℤ)

private theorem grouped_rejects_shift : ¬ groupedArena.Law realShifted := by
  intro law
  have bad := law cover rows exception complete regular varies 121 (by decide) (by decide)
  have good := grouped_gap_mod_four_above cover rows exception complete regular varies 121
    (by decide) (by decide)
  dsimp [realShifted, realize] at bad
  linarith

noncomputable def groupedGapFamily : Registration groupedArena (type_of% @grouped_gap_mod_four_above) where
  actual := realActual
  bridge := Iff.rfl
  variation := ⟨@grouped_gap_mod_four_above, realShifted, grouped_rejects_shift⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ grouped_rejects_shift
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) ≠ 1
    norm_num

noncomputable def groupedGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grouped_gap_mod_four_above) (Realization realSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual.grouped_gap_mod_four_above.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual.groupedGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨groupedArena⟩
  objectArena := .source ⟨groupedArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source groupedArena ⟨groupedGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realSignature (fun _ _ q => q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open CooperativeFillTime ConvexFillRate FillTimePeriodicity OddBoundaryCapacity OrderedFillProbe

private abbrev physicalArena : Arena where
  signature := signature
  Law V := ∀ {d k m : ℕ}
      (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R),
    (feasibleVectors L R D).Nonempty → (bilateralAxes L R).card ≤ D →
    ∀ (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M),
      Function.Surjective rows →
      M ⊆ (thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)).image posSet →
      (∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)).image posSet,
        ∃ W ∈ M, W ⊆ S) →
      ∀ exception : ↥(groups M),
        (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
        (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
    ∃ T : ℕ → ℕ, (∀ r, IsLeast {n | AttainableBy L R (r+1) D n} (T r)) ∧
      let deviation (r : ℕ) : ℤ :=
        ⌊(2*((r : ℝ)+1)*D-(k : ℝ)*r+sSup (realScores M r rows))/2⌋ - (T r : ℤ)
      ∀ r : ℕ, 32*k+48 ≤ r → r % 2 = 1 →
        V.readout () () (deviation (r+4)) = deviation r

private def margin : Fin 1 → ℕ := fun _ => 1

private def axisNumbering : Fin 1 ≃ Axis margin margin where
  toFun i := ⟨i, by fin_cases i; decide +kernel⟩
  invFun i := i.val
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem reachableUnit : (feasibleVectors margin margin 1).Nonempty := by
  let signs : Fin 1 → Bool := fun _ => true
  refine ⟨_, signs, ?_, rfl⟩
  unfold feasible
  decide +kernel

private theorem physical_rejects_shift : ¬ physicalArena.Law shifted := by
  intro law
  have hD : (bilateralAxes margin margin).card ≤ 1 := by decide +kernel
  have feasibleCover : cover ⊆
      (thresholdSigns (marginGap margin margin ∘ axisNumbering)
        (2 * (1 : ℤ) - baseCapacity margin margin)).image posSet := by decide +kernel
  have coverAll : ∀ S ∈ (thresholdSigns (marginGap margin margin ∘ axisNumbering)
        (2 * (1 : ℤ) - baseCapacity margin margin)).image posSet, ∃ W ∈ cover, W ⊆ S := by
    intro S _
    exact ⟨∅, by simp [cover], Finset.empty_subset S⟩
  obtain ⟨a,ha,periodA⟩ :=
    law margin margin 1 axisNumbering reachableUnit hD cover rows complete feasibleCover coverAll
      exception regular varies
  obtain ⟨b,hb,periodB⟩ :=
    physical_floor_mod_four_above margin margin 1 axisNumbering reachableUnit hD cover rows complete
      feasibleCover coverAll exception regular varies
  have bad := periodA 121 (by decide) (by decide)
  have good := periodB 121 (by decide) (by decide)
  have agree (j : ℕ) : a j = b j := (ha j).unique (hb j)
  dsimp [shifted, realize] at bad good
  rw [agree 121, agree (121+4)] at bad
  let deviation (r : ℕ) : ℤ :=
    ⌊(2*((r : ℝ)+1)*(↑(1 : ℕ) : ℝ)-(↑(1 : ℕ) : ℝ)*r+sSup (realScores cover r rows))/2⌋ - (b r : ℤ)
  change deviation (121+4) + 1 = deviation 121 at bad
  change deviation (121+4) = deviation 121 at good
  linarith only [bad.trans good.symm]

def physicalPeriodFamily : Registration physicalArena (type_of% @physical_floor_mod_four_above) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_floor_mod_four_above, shifted, physical_rejects_shift⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ physical_rejects_shift
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    decide +revert

def physicalPeriodAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_floor_mod_four_above) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual.physical_floor_mod_four_above.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual.physicalPeriodFamily
  realizationSource := none
  generated := false
  arena := .source ⟨physicalArena⟩
  objectArena := .source ⟨physicalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source physicalArena ⟨physicalPeriodFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ q => q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #[]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
