import D5.S3.Combinatorics.Polycubes.CooperativeFillTime
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound numerical readouts in the cooperative fill-time thresholds. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.CooperativeFillTime

open _root_.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

noncomputable section

abbrev thresholdSignature := Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
  (fun _ => ℕ) (fun _ => ℕ)

def actualThreshold : Realization thresholdSignature :=
  realize thresholdSignature (fun _ dw D => threshold dw.1 dw.2 D) (fun e => nomatch e)

private def alwaysOne : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem threshold_depends : ObservationalDependence thresholdSignature actualThreshold := by
  intro i
  refine ⟨⟨1,1⟩,0,1,?_⟩
  change threshold 1 1 0 ≠ threshold 1 1 1
  decide

private def originSeeds : Set (Offset 1) := {(fun _ => 0)}

private theorem origin_in_box : ∀ s ∈ originSeeds, coarseBox (fun _ => 0) (fun _ => 0) s := by
  intro s h k
  have hs : s = fun _ => 0 := h
  rw [hs]
  simp

private theorem closest_origin : Closest originSeeds 0 := by
  refine ⟨fun _ _ => Nat.zero_le _,?_⟩
  exact ⟨fun _ => 0,rfl,by simp [coarseDist]⟩

abbrev boundsArena : Arena where
  signature := thresholdSignature
  Law R := ∀ {d w : ℕ}, 0 < w → ∀ (left right : Fin d → ℕ)
    (S : Set (Offset d)), (∀ s ∈ S, coarseBox left right s) → ∀ D : ℕ, Closest S D →
    (∀ n, FullAfter left right w S n →
      threshold (bilateralAxes left right).card w D ≤ n) ∧
    (∀ n, FullAfter left right w S n → R.readout () ⟨d,w⟩ D ≤ n) ∧
      FullAfter left right w S (w*D)

private theorem bounds_rejected : ¬ boundsArena.Law alwaysOne := by
  intro h
  have base := actual_bounds (d := 1) (w := 1) (by decide) (fun _ => 0) (fun _ => 0)
    originSeeds origin_in_box 0 closest_origin
  have bad := h (d := 1) (w := 1) (by decide) (fun _ => 0) (fun _ => 0)
    originSeeds origin_in_box 0 closest_origin
  exact (by decide : ¬ 1 ≤ 0) (bad.2.1 0 base.2.2)

def boundsFamily : Registration boundsArena (type_of% @actual_bounds) where
  actual := actualThreshold
  bridge := Iff.rfl
  variation := ⟨@actual_bounds, alwaysOne, bounds_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ bounds_rejected
  dependence := threshold_depends

abbrev sharpArena : Arena where
  signature := thresholdSignature
  Law R := ∀ {d w : ℕ}, 0 < d → 0 < w → ∀ (D : ℕ) (left right : Fin d → ℕ),
    (∀ k, magnitudes d D k ≤ left k ∧ magnitudes d D k ≤ right k) →
    ∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
      ∀ n, FullAfter left right w S n ↔ R.readout () ⟨d,w⟩ D ≤ n

private theorem sharp_rejected : ¬ sharpArena.Law alwaysOne := by
  intro h
  obtain ⟨S,hS,hD,hn⟩ := h (d := 1) (w := 1) (by decide) (by decide) 0
    (fun _ => 0) (fun _ => 0) (fun k => by simp [magnitudes])
  have hf := (actual_bounds (w := 1) (by decide) (fun _ => 0) (fun _ => 0) S hS 0 hD).2.2
  exact (by decide : ¬ 1 ≤ 0) ((hn 0).mp hf)

def sharpFamily : Registration sharpArena (type_of% @actual_sharp) where
  actual := actualThreshold
  bridge := Iff.rfl
  variation := ⟨@actual_sharp, alwaysOne, sharp_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ sharp_rejected
  dependence := threshold_depends

abbrev halfSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

def actualHalf : Realization halfSignature :=
  realize halfSignature (fun _ _ w => w / 2) (fun e => nomatch e)

private def zeroHalf : Realization halfSignature :=
  realize halfSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev reflectedArena : Arena where
  signature := halfSignature
  Law R := ∀ {d w : ℕ}, 0 < w → ∀ (a left right : Fin d → ℕ),
    (∀ k, a k ≤ left k ∧ a k ≤ right k) → ∀ n,
    FullAfter left right w (reflected a) n ↔
      w * (∑ k : Fin d, a k) - (Finset.univ.filter (fun k => a k ≠ 0)).card *
        R.readout () () w ≤ n

private theorem reflected_rejected : ¬ reflectedArena.Law zeroHalf := by
  intro h
  let a : Fin 1 → ℕ := fun _ => 1
  have hf : FullAfter a a 2 (reflected a) 1 :=
    (reflected_fill_iff (w := 2) (by decide) a a a (fun _ => ⟨le_rfl,le_rfl⟩) 1).mpr (by decide)
  have hh := (h (w := 2) (by decide) a a a (fun _ => ⟨le_rfl,le_rfl⟩) 1).mp hf
  exact (by decide : ¬ 2 ≤ 1) hh

def reflectedFamily : Registration reflectedArena (type_of% @reflected_fill_iff) where
  actual := actualHalf
  bridge := Iff.rfl
  variation := ⟨@reflected_fill_iff, zeroHalf, reflected_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reflected_rejected
  dependence := by
    intro i
    refine ⟨(),1,2,?_⟩
    change 1 / 2 ≠ (2 / 2 : ℕ)
    decide

def boundsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_bounds) (Realization thresholdSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.CooperativeFillTime.actual_bounds.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.CooperativeFillTime.boundsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundsArena⟩
  objectArena := .source ⟨boundsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundsArena ⟨boundsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ dw D => threshold dw.1 dw.2 D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.CooperativeFillTime
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","arg","fn","arg","body","body","fn","arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def sharpRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_sharp) (Realization thresholdSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.CooperativeFillTime.actual_sharp.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.CooperativeFillTime.sharpFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sharpArena⟩
  objectArena := .source ⟨sharpArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sharpArena ⟨sharpFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ dw D => threshold dw.1 dw.2 D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.CooperativeFillTime
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","arg","body","arg","arg","body","arg","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def reflectedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflected_fill_iff) (Realization halfSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.CooperativeFillTime.reflected_fill_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.CooperativeFillTime.reflectedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨reflectedArena⟩
  objectArena := .source ⟨reflectedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source reflectedArena ⟨reflectedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize halfSignature (fun _ _ w => w / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.CooperativeFillTime
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","arg","fn","arg","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev distanceSignature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun d => Offset d) (fun _ => ℕ)

private def distanceActual : Realization distanceSignature :=
  realize distanceSignature (fun _ _ s => coarseDist s) (fun e => nomatch e)

private def distanceZero : Realization distanceSignature :=
  realize distanceSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev distanceArena : Arena where
  signature := distanceSignature
  Law R := ∀ {d w : ℕ} (s : Offset d) (t : Point d w),
    sourceDist s t + (∑ k : Fin d, saving (s k) (t k)) = w * R.readout () d s

private theorem distance_rejected : ¬ distanceArena.Law distanceZero := by
  intro h
  have bad := h (d := 1) (w := 1) (fun _ => 1) (fun _ => ⟨0, by decide⟩)
  change sourceDist (fun _ : Fin 1 => 1) (fun _ => (0 : Fin 1)) +
    (∑ k : Fin 1, saving (1 : ℤ) (0 : Fin 1)) = 0 at bad
  exact (by decide : ¬ sourceDist (fun _ : Fin 1 => 1) (fun _ => (0 : Fin 1)) +
    (∑ k : Fin 1, saving (1 : ℤ) (0 : Fin 1)) = 0) bad

def distanceFamily : Registration distanceArena (type_of% @source_sum) where
  actual := distanceActual
  bridge := Iff.rfl
  variation := ⟨@source_sum, distanceZero, distance_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ distance_rejected
  dependence := by
    intro i
    refine ⟨1, fun _ => 0, fun _ => 1, ?_⟩
    change coarseDist (fun _ : Fin 1 => 0) ≠ coarseDist (fun _ : Fin 1 => 1)
    decide

private abbrev tickSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def tickActual : Realization tickSignature :=
  realize tickSignature (fun _ _ n => n) (fun e => nomatch e)

private def tickZero : Realization tickSignature :=
  realize tickSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev tickArena : Arena where
  signature := tickSignature
  Law R := ∀ {d w : ℕ}, 0 < w → ∀ (left right : Fin d → ℕ)
    (S : Set (Offset d)), (∀ s ∈ S, coarseBox left right s) → ∀ n,
    FullAfter left right w S n ↔ FillBy S (R.readout () () n) w

private theorem tick_rejected : ¬ tickArena.Law tickZero := by
  intro h
  let a : Fin 1 → ℕ := fun _ => 1
  have hr : ∀ k, a k ≤ a k ∧ a k ≤ a k := fun k => ⟨le_rfl, le_rfl⟩
  have hS : ∀ s ∈ reflected a, coarseBox a a s := by
    intro s hs i
    have hh := hs i
    change (s i).natAbs = 1 at hh
    change -(1 : ℤ) ≤ s i ∧ s i ≤ 1
    omega
  have hF := reflected_fill_iff (w := 2) (by decide) a a a hr
  have hf : FullAfter a a 2 (reflected a) 1 := (hF 1).mpr (by decide)
  have ht := (h (w := 2) (by decide) a a (reflected a) hS 1).mp hf
  have hz := (fullAfter_iff_fillBy (w := 2) (by decide) a a (reflected a) hS 0).mpr ht
  exact (by decide : ¬ 1 ≤ 0) ((hF 0).mp hz)

def tickFamily : Registration tickArena (type_of% @fullAfter_iff_fillBy) where
  actual := tickActual
  bridge := Iff.rfl
  variation := ⟨@fullAfter_iff_fillBy, tickZero, tick_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ tick_rejected
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def distanceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@source_sum) (Realization distanceSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.CooperativeFillTime.source_sum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.CooperativeFillTime.distanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨distanceArena⟩
  objectArena := .source ⟨distanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source distanceArena ⟨distanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize distanceSignature (fun _ _ s => coarseDist s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.CooperativeFillTime
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tickRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fullAfter_iff_fillBy) (Realization tickSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.CooperativeFillTime.fullAfter_iff_fillBy.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.CooperativeFillTime.tickFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tickArena⟩
  objectArena := .source ⟨tickArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tickArena ⟨tickFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tickSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.CooperativeFillTime
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end
end Reg.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
