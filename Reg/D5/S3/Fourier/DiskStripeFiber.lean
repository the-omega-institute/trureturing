import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Fourier.DiskStripeFiber
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the disk slice. Each selected observation varies with height
while the radius and horizontal offset stay fixed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.D5.S3.Fourier.DiskStripeFiber
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Fourier.DiskStripeFiber

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p v => (fiber p.1 p.2 v).card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (b u v : ℝ), 0 < b → R.readout () ⟨b, u⟩ v ≤ ⌈b / 2⌉₊

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 1 0 0 (by norm_num)
  change 2 ≤ ⌈(1 : ℝ) / 2⌉₊ at hbad
  have hceil : ⌈(1 : ℝ) / 2⌉₊ ≤ 1 := Nat.ceil_le.mpr (by norm_num)
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 0⟩, 0, 1, ?_⟩
  change (fiber 1 0 0).card ≠ (fiber 1 0 1).card
  have hmem : (0 : ℤ) ∈ fiber 1 0 0 := (mem_fiber_iff 1 0 0 0).mpr (by norm_num)
  have hpos := Finset.card_pos.mpr ⟨0, hmem⟩
  rw [fiber_eq_empty_of_height 1 0 1 (by norm_num), Finset.card_empty]
  exact hpos.ne'

def family : Registration arena (type_of% @card_fiber_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨card_fiber_le, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@card_fiber_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Fourier.DiskStripeFiber.card_fiber_le.information_unit
  realizationName := `Reg.D5.S3.Fourier.DiskStripeFiber.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.DiskStripeFiber
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Slice

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => Finset ℤ)

def actual : Realization signature :=
  realize signature (fun _ p v => fiber p.1 p.2 v) (fun e => nomatch e)

def empty : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

def singleton : Realization signature :=
  realize signature (fun _ _ _ => {0}) (fun e => nomatch e)

private theorem origin_mem : (0 : ℤ) ∈ fiber 1 0 0 :=
  (mem_fiber_iff 1 0 0 0).mpr (by norm_num)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 0⟩, 0, 1, ?_⟩
  change fiber 1 0 0 ≠ fiber 1 0 1
  intro h
  have hmem := origin_mem
  rw [h, fiber_eq_empty_of_height 1 0 1 (by norm_num)] at hmem
  exact Finset.notMem_empty _ hmem

namespace Membership

def arena : Arena where
  signature := signature
  Law R := ∀ (b u v : ℝ) (j : ℤ),
    j ∈ R.readout () ⟨b, u⟩ v ↔ (u + 4 * (j : ℝ)) ^ 2 + v ^ 2 < b ^ 2

private theorem rejected_law : ¬ arena.Law empty := by
  intro h
  have hj := (h 1 0 0 0).mpr (by norm_num)
  exact Finset.notMem_empty _ hj

def family : Registration arena (type_of% @mem_fiber_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_fiber_iff, empty, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual empty rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mem_fiber_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Fourier.DiskStripeFiber.mem_fiber_iff.information_unit
  realizationName := `Reg.D5.S3.Fourier.DiskStripeFiber.Slice.Membership.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.DiskStripeFiber
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Membership

namespace Exterior

def arena : Arena where
  signature := signature
  Law R := ∀ (b u v : ℝ), b ^ 2 - v ^ 2 ≤ 0 →
    R.readout () ⟨b, u⟩ v = ∅

private theorem rejected_law : ¬ arena.Law singleton := by
  intro h
  have he : ({0} : Finset ℤ) = ∅ := h 1 0 1 (by norm_num)
  have hm : (0 : ℤ) ∈ ({0} : Finset ℤ) := by simp
  rw [he] at hm
  exact Finset.notMem_empty _ hm

def family : Registration arena (type_of% @fiber_eq_empty_of_height) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fiber_eq_empty_of_height, singleton, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual singleton rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fiber_eq_empty_of_height) (Realization signature) Unit Unit where
  unitName := `D5.S3.Fourier.DiskStripeFiber.fiber_eq_empty_of_height.information_unit
  realizationName := `Reg.D5.S3.Fourier.DiskStripeFiber.Slice.Exterior.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.DiskStripeFiber
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Exterior

namespace Consecutive

def arena : Arena where
  signature := signature
  Law R := ∀ {b u v : ℝ} {i j k : ℤ}, i ∈ fiber b u v → k ∈ fiber b u v →
    i ≤ j → j ≤ k → j ∈ R.readout () ⟨b, u⟩ v

private theorem rejected_law : ¬ arena.Law empty := by
  intro h
  have hm := h (b := 1) (u := 0) (v := 0) (i := 0) (j := 0) (k := 0)
    origin_mem origin_mem le_rfl le_rfl
  exact Finset.notMem_empty _ hm

def family : Registration arena (type_of% @mem_fiber_of_between) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_fiber_of_between, empty, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual empty rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mem_fiber_of_between) (Realization signature) Unit Unit where
  unitName := `D5.S3.Fourier.DiskStripeFiber.mem_fiber_of_between.information_unit
  realizationName := `Reg.D5.S3.Fourier.DiskStripeFiber.Slice.Consecutive.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.DiskStripeFiber
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Consecutive

namespace Rectangle

def arena : Arena where
  signature := signature
  Law R := ∀ (b : ℝ), 0 < b → ∀ (m : ℕ), 1 ≤ m → m ≤ ⌈b / 2⌉₊ →
    ∃ (a : ℤ) (uLo uHi vLo vHi : ℝ),
      0 < uLo ∧ uLo < uHi ∧ uHi < 4 ∧ -b < vLo ∧ vLo < vHi ∧ vHi < b ∧
        ∀ u ∈ Set.Ioo uLo uHi, ∀ v ∈ Set.Ioo vLo vHi,
          R.readout () ⟨b, u⟩ v = Finset.Ico a (a + (m : ℤ))

private theorem rejected_law : ¬ arena.Law empty := by
  intro h
  have hc : 1 ≤ ⌈(2 : ℝ) / 2⌉₊ := by norm_num
  obtain ⟨a, uLo, uHi, vLo, vHi, _, hu, _, _, hv, _, hrect⟩ :=
    h 2 (by norm_num) 1 (by omega) hc
  have he : (∅ : Finset ℤ) = Finset.Ico a (a + (1 : ℕ)) := hrect
    ((uLo + uHi) / 2) ⟨by linarith, by linarith⟩
    ((vLo + vHi) / 2) ⟨by linarith, by linarith⟩
  have ha : a ∈ Finset.Ico a (a + (1 : ℕ)) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  rw [← he] at ha
  exact Finset.notMem_empty _ ha

def family : Registration arena (type_of% @exists_rectangle_fiber_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_rectangle_fiber_eq, empty, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual empty rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_rectangle_fiber_eq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Fourier.DiskStripeFiber.exists_rectangle_fiber_eq.information_unit
  realizationName := `Reg.D5.S3.Fourier.DiskStripeFiber.Slice.Rectangle.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Fourier.DiskStripeFiber
    definition := none
    coordinates := #[0, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rectangle

end Slice

end Reg.D5.S3.Fourier.DiskStripeFiber
