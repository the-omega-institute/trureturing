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

abbrev thresholdSignature := Reg.Support.SingleDependentReadout.signature (ℕ × ℕ)
  (fun _ => ℕ) (fun _ => ℕ)

def actualThreshold : Realization thresholdSignature :=
  realize thresholdSignature (fun _ dw D => threshold dw.1 dw.2 D) (fun e => nomatch e)

private def alwaysOne : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem threshold_depends : ObservationalDependence thresholdSignature actualThreshold := by
  intro i
  refine ⟨(1,1),0,1,?_⟩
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
    (∀ n, FullAfter left right w S n → R.readout () (d,w) D ≤ n) ∧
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
      ∀ n, FullAfter left right w S n ↔ R.readout () (d,w) D ≤ n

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

end
end Reg.D5.S3.Combinatorics.Polycubes.CooperativeFillTime
