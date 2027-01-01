/- Scratch Reg proposal for #48558.  Observe the actual cycle count at the
first minimum formula; neither set parameter nor the second result changes. -/
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths

open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 4) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ}, 4 ≤ p →
    IsLeast (actualUnboundedLengths p) (if 4 ∣ R.readout () () p then 3 else 4) ∧
    IsLeast (actualFixedLengths p) (if 4 ∣ p then 3 else 4)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad : IsLeast (actualUnboundedLengths 5) 3 := by
    have hb := (h (p := 5) (by decide)).1
    change IsLeast (actualUnboundedLengths 5) (if 4 ∣ (4:ℕ) then 3 else 4) at hb
    simpa only [ite_eq_left (show 4 ∣ (4:ℕ) by decide)] using hb
  have good : IsLeast (actualUnboundedLengths 5) 4 := by
    simpa only [ite_eq_right (show ¬ 4 ∣ (5:ℕ) by decide)] using
      (eventual_minimum (p := 5) (by decide)).1
  exact (by decide : ¬ (4:ℕ) ≤ 3) (good.2 bad.1)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(),4,5,by change (4:ℕ) ≠ 5; decide⟩

def family : Registration arena (type_of% @eventual_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eventual_minimum, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventual_minimum) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.eventual_minimum
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg","arg","fn","fn","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths

open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
  (Positions CycleLabelAt signedOffsets)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

namespace Cutoff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 7) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p L s n₀ : ℕ} [NeZero L] {o : Positions p L → ℤ},
    CycleLabelAt s (R.readout () () n₀) o →
      (p*L)*(p*L) < n₀ → StableRows s o

-- The actual source OrnamentBlocks.triangleSeven table.
private noncomputable def rows : Fin 7 × Fin 3 ≃ Fin (7*3) :=
  table #v[0,1,2, 3,4,5, 6,7,9, 8,11,10, 12,14,13,
    15,18,16, 17,19,20] (by decide)

private theorem feasible7 : CycleLabelAt 3 7 (oneBased rows) := by
  apply (cycleLabelAt_iff (by decide : 3 ≤ 3) 7 rows).mpr
  refine ⟨by decide, ?_, by decide⟩
  unfold Balanced
  decide

private theorem unstable : ¬ StableRows 3 (oneBased rows) := by
  intro h
  have ha : (1:ℤ) ∈ WeightedSum.magnitudes (oneBased rows) := by decide
  exact (by decide : ¬ (signedOffsets (oneBased rows) 1).card =
    (signedOffsets (oneBased rows) (-1)).card) (h.2.2 1 ha).1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have first : CycleLabelAt 3 (erased.readout () () 442) (oneBased rows) := feasible7
  exact unstable (h (p:=7) (L:=3) (s:=3) (n₀:=442)
    (o:=oneBased rows) first (by decide))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(),7,442,by change (7:ℕ) ≠ 442; decide⟩

def family : Registration arena (type_of% @stable_of_large_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_of_large_order, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_of_large_order) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.stable_of_large_order
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.Cutoff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","domain","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cutoff

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.Collapse

open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)
private def erased : Realization signature :=
  realize signature (fun _ _ _ => 4) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ p L : ℕ, UnboundedOrders (R.readout () () p) L ↔ EventuallyFixed p L

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have least4 : IsLeast (actualUnboundedLengths 4) 3 := by
    simpa only [ite_eq_left (show 4 ∣ (4:ℕ) by decide)] using
      (eventual_minimum (p:=4) (by decide)).1
  have unbounded4 : UnboundedOrders 4 3 := by
    intro N
    obtain ⟨n,hn,hactual⟩ := least4.1 N
    exact ⟨n,hn,(actualAt_iff n 4 3).mp hactual⟩
  have fixed5 : EventuallyFixed 5 3 := (h 5 3).mp unbounded4
  have unbounded5 := (unbounded_iff_fixed 5 3).mpr fixed5
  have mem3 : 3 ∈ actualUnboundedLengths 5 := by
    intro N
    obtain ⟨n,hn,ho⟩ := unbounded5 N
    exact ⟨n,hn,(actualAt_iff n 5 3).mpr ho⟩
  have least5 : IsLeast (actualUnboundedLengths 5) 4 := by
    simpa only [ite_eq_right (show ¬ 4 ∣ (5:ℕ) by decide)] using
      (eventual_minimum (p:=5) (by decide)).1
  exact (by decide : ¬ (4:ℕ) ≤ 3) (least5.2 mem3)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(),4,5,by change (4:ℕ) ≠ 5; decide⟩

def family : Registration arena (type_of% @unbounded_iff_fixed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unbounded_iff_fixed, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unbounded_iff_fixed) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.unbounded_iff_fixed
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.Collapse.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.Collapse

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.ActualGraph

open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)
private def erased : Realization signature :=
  realize signature (fun _ _ _ => 7) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n p L : ℕ, ActualAt (R.readout () () n) p L ↔ IsCycleOrnament n p L

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have core7 : IsCycleOrnament 7 7 3 :=
    ⟨by decide, Cutoff.rows,
      (cycleLabelAt_iff (by decide : 3 ≤ 3) 7 Cutoff.rows).mp Cutoff.feasible7⟩
  have graph7 : ActualAt 7 7 3 := (actualAt_iff 7 7 3).mpr core7
  obtain ⟨_,e,fits,bal,_⟩ := (h 8 7 3).mp graph7
  have he := even_label_sum_of_balanced e (rowWeight e) (fun v => (fits v).1) bal
  exact (by decide : ¬ Even (21 * 8 + 21 * (21 + 1) / 2)) he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(),7,8,by change (7:ℕ) ≠ 8; decide⟩

def family : Registration arena (type_of% @actualAt_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actualAt_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actualAt_iff) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.actualAt_iff
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.ActualGraph.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths.ActualGraph
