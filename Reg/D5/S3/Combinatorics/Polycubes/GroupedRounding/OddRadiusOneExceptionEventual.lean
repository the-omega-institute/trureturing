import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima
import Reg.Support.SingleDependentReadout

/-! The grouped score and physical timing observations in the uniform period theorem. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual

open Finset
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open LeanInformationAudit

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℤ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ q => ⌊q⌋) (fun e => nomatch e)

private def zeroFloor : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open _root_.Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionOptima.OneExceptionZeroRadius
private abbrev realSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℝ)

private noncomputable def realActual : Realization realSignature :=
  realize realSignature (fun _ _ q => (q : ℝ)) (fun e => nomatch e)

private noncomputable def realShifted : Realization realSignature :=
  realize realSignature (fun _ _ q => (q : ℝ)+1) (fun e => nomatch e)

private abbrev groupedArena : Arena where
  signature := realSignature
  Law V := ∀ {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (exception : ↥(groups M)), Function.Surjective rows →
    (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
    (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
    ∀ r : ℕ, 32*k+48 ≤ r → r % 2 = 1 →
      sSup (realScores M (r+4) rows) - V.readout () () ((groupedBest M (r+4) rows).getD 0) =
      sSup (realScores M r rows) - ((groupedBest M r rows).getD 0 : ℤ)

private theorem grouped_rejects_shift : ¬ groupedArena.Law realShifted := by
  intro law
  have bad := law cover rows exception complete regular varies 121 (by decide) (by decide)
  have good := grouped_gap_mod_four_above cover rows exception complete regular varies 121
    (by decide) (by decide)
  dsimp [realShifted, realize] at bad
  linarith

noncomputable def groupedGapFamily :
    Registration groupedArena (type_of% @grouped_gap_mod_four_above) where
  actual := realActual
  bridge := Iff.rfl
  variation := ⟨@grouped_gap_mod_four_above, realShifted, grouped_rejects_shift⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ grouped_rejects_shift
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change ((0 : ℤ) : ℝ) ≠ ((1 : ℤ) : ℝ)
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
  readout := some (realize realSignature (fun _ _ q => (q : ℝ)) (fun e => nomatch e))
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
        "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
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
        V.readout () () ((2*((r : ℝ)+1)*D-(k : ℝ)*r+sSup (realScores M r rows))/2) - (T r : ℤ)
      ∀ r : ℕ, 32*k+48 ≤ r → r % 2 = 1 →
        deviation (r+4) = deviation r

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

private theorem unitAxesBound : (bilateralAxes margin margin).card ≤ 1 := by decide +kernel

private theorem feasibleUnitCover : cover ⊆
    (thresholdSigns (marginGap margin margin ∘ axisNumbering)
      (2 * (1 : ℤ) - baseCapacity margin margin)).image posSet := by decide +kernel

private theorem unitCoverAll : ∀ S ∈ (thresholdSigns (marginGap margin margin ∘ axisNumbering)
    (2 * (1 : ℤ) - baseCapacity margin margin)).image posSet, ∃ W ∈ cover, W ⊆ S := by
  intro S _
  exact ⟨∅, by simp [cover], Finset.empty_subset S⟩

private theorem physical_rejects_zero_floor : ¬ physicalArena.Law zeroFloor := by
  intro law
  obtain ⟨T, least, period⟩ :=
    law margin margin 1 axisNumbering reachableUnit unitAxesBound cover rows complete
      feasibleUnitCover unitCoverAll exception regular varies
  have bad := period 121 (by decide) (by decide)
  change (0 : ℤ) - (T 125 : ℤ) = 0 - (T 121 : ℤ) at bad
  obtain ⟨v, _, _, _, N, hN, _⟩ := optimal_fill_rate margin margin 1 unitAxesBound reachableUnit
  have agreed (r : ℕ) : T r = N (r+1) :=
    (least r).unique ⟨(hN (r+1) (by omega)).1, (hN (r+1) (by omega)).2.1⟩
  have same : N 126 = N 122 := by
    simp only [agreed] at bad
    change (0 : ℤ) - (N 126 : ℤ) = 0 - (N 122 : ℤ) at bad
    omega
  have axes : (bilateralAxes margin margin).card = 1 := by decide +kernel
  have lower := (hN 126 (by decide)).2.2.1
  have upper := (hN 122 (by decide)).2.2.2
  rw [axes, same] at lower
  rw [axes] at upper
  have nonnegative : 0 ≤ l1Norm v := sum_nonneg fun i _ => abs_nonneg (v i)
  norm_num at lower upper
  linarith

noncomputable def physicalPeriodFamily :
    Registration physicalArena (type_of% @physical_floor_mod_four_above) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_floor_mod_four_above, zeroFloor, physical_rejects_zero_floor⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ physical_rejects_zero_floor
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change ⌊(0 : ℝ)⌋ ≠ ⌊(1 : ℝ)⌋
    norm_num

noncomputable def physicalPeriodAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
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
  readout := some (realize signature (fun _ _ q => ⌊q⌋) (fun e => nomatch e))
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
        "arg", "body", "arg", "value", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private noncomputable def raisedFloor : Realization signature :=
  realize signature (fun _ _ q => ⌊q⌋ + 1) (fun e => nomatch e)

private abbrev physicalGapArena : Arena where
  signature := signature
  Law V := ∀ {d k m : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R),
    (signFamily L R D).Nonempty → (bilateralAxes L R).card ≤ D →
    ∀ (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M),
      Function.Surjective rows →
      M ⊆ (thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)).image posSet →
      (∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2*(D : ℤ)-baseCapacity L R)).image posSet,
        ∃ W ∈ M, W ⊆ S) →
      ∀ (r tick : ℕ), IsLeast {n | AttainableBy L R (r+1) D n} tick →
        V.readout () () ((2*((r : ℝ)+1)*D-(k : ℝ)*r+sSup (realScores M r rows))/2) - (tick : ℤ) =
          ⌊(sSup (realScores M r rows) - ((groupedBest M r rows).getD 0 : ℤ))/2⌋

private theorem gap_rejects_raised_floor : ¬ physicalGapArena.Law raisedFloor := by
  intro law
  have signs := signFamily_nonempty margin margin 1 reachableUnit
  obtain ⟨_, _, _, N, hN, _⟩ :=
    eventual_optimal_fill_period margin margin 1 unitAxesBound reachableUnit
  have least := hN 2 (by decide)
  have good := physical_gap_eq_grouped_gap margin margin 1 axisNumbering signs unitAxesBound cover rows
    complete feasibleUnitCover unitCoverAll 1 (N 2) least
  have bad := law margin margin 1 axisNumbering signs unitAxesBound cover rows complete
    feasibleUnitCover unitCoverAll 1 (N 2) least
  dsimp [raisedFloor, realize] at bad
  omega

noncomputable def physicalGapFamily : Registration physicalGapArena (type_of% @physical_gap_eq_grouped_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_gap_eq_grouped_gap, raisedFloor, gap_rejects_raised_floor⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ gap_rejects_raised_floor
  dependence := physicalPeriodFamily.dependence

noncomputable def physicalGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_gap_eq_grouped_gap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual.physical_gap_eq_grouped_gap.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual.physicalGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨physicalGapArena⟩
  objectArena := .source ⟨physicalGapArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source physicalGapArena ⟨physicalGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ q => ⌊q⌋) (fun e => nomatch e))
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
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev gridThresholdArena : Arena where
  signature := realSignature
  Law V := ∀ {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (r : ℕ), Function.Surjective rows → ∀ z : ℤ,
      achieves (groupedBest M r rows) z → V.readout () () z ∈ realScores M r rows

private theorem grid_threshold_rejects_shift : ¬ gridThresholdArena.Law realShifted := by
  intro law
  have grid : achieves (groupedBest cover 0 rows) 0 := by
    apply (groupedBest_correct cover 0 rows complete 0).mpr
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro g _
      simp [low, high]
    · intro S _
      simp
  obtain ⟨counts, bounds, scores⟩ := law cover rows 0 complete 0 grid
  have zero (g : ↥(groups cover)) : counts g = 0 := by
    exact le_antisymm (by simpa [groupCapacity] using (bounds g).2) (bounds g).1
  have impossible := scores 0
  norm_num [realShifted, realize, originalRows, rowOffset, low, zero] at impossible

noncomputable def gridThresholdFamily :
    Registration gridThresholdArena (type_of% @grid_threshold_real) where
  actual := realActual
  bridge := Iff.rfl
  variation := ⟨@grid_threshold_real, realShifted, grid_threshold_rejects_shift⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ grid_threshold_rejects_shift
  dependence := groupedGapFamily.dependence

noncomputable def gridThresholdAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grid_threshold_real) (Realization realSignature) Unit Unit where
  unitName := Lean.Name.str
    (Lean.Name.str
      `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
      "grid_threshold_real")
    "__information_unit"
  realizationName := Lean.Name.str
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
    "gridThresholdFamily"
  realizationSource := none
  generated := false
  arena := .source ⟨gridThresholdArena⟩
  objectArena := .source ⟨gridThresholdArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source gridThresholdArena ⟨gridThresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realSignature (fun _ _ z => (z : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual
