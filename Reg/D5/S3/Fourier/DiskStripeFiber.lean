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

namespace Rows

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℤ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ τ j => stripeCoeff τ j) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ τ : ℝ,
    (fun (i k : Fin 1) => stripeCoeff τ ((i.val : ℤ) - (k.val : ℤ))) =
        (!![0] : Matrix (Fin 1) (Fin 1) ℝ) ∧
    (fun (i k : Fin 2) => R.readout () τ ((i.val : ℤ) - (k.val : ℤ))) =
        (!![0, Real.sin (Real.pi * τ) / Real.pi;
          Real.sin (Real.pi * τ) / Real.pi, 0] : Matrix (Fin 2) (Fin 2) ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := congrFun (congrFun (h 0).2 0) 0
  norm_num [rejected, realize, Matrix.cons_val_zero] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1 / 2, 0, 1, ?_⟩
  change stripeCoeff (1 / 2) 0 ≠ stripeCoeff (1 / 2) 1
  rw [show stripeCoeff (1 / 2) 0 = 0 by simp [stripeCoeff]]
  have hc : stripeCoeff (1 / 2) 1 = 1 / Real.pi := by
    norm_num [stripeCoeff]
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_div]
  rw [hc]
  exact (one_div_pos.mpr Real.pi_pos).ne

def family : Registration arena (type_of% @stripe_rows) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨stripe_rows, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@stripe_rows) (Realization signature) Unit Unit where
  unitName := `D5.S3.Fourier.DiskStripeFiber.stripe_rows.information_unit
  realizationName := `Reg.D5.S3.Fourier.DiskStripeFiber.Rows.family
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
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rows

namespace Reindex

universe u

abbrev Parameters := Σ α : Type u, ℤ → α

abbrev signature : Signature :=
  { Params := Parameters.{u}
    State := fun _ => ℤ
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ p => p.1
    Anchor := Empty
    finiteAnchor := inferInstance }

def actual : Realization signature.{u} :=
  realize signature (fun _ p j => p.2 j) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => p.2 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} (c : ℤ → α) (b x v : ℝ),
    Matrix.reindex (enumeration b x v).symm.toEquiv (enumeration b x v).symm.toEquiv
        (fiberMatrix c b x v) =
      (fun i k => R.readout () ⟨α, c⟩ ((i.val : ℤ) - (k.val : ℤ)))

private def testLag (j : ℤ) : ULift.{u} ℕ := ⟨j.toNat⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hmem : (0 : ℤ) ∈ fiber 1 0 0 := (mem_fiber_iff 1 0 0 0).mpr (by norm_num)
  let i : Fin (fiber 1 0 0).card := ⟨0, Finset.card_pos.mpr ⟨0, hmem⟩⟩
  have he := h testLag 1 0 0
  rw [reindex_fiberMatrix] at he
  have hi := congrFun (congrFun he i) i
  change testLag _ = testLag 1 at hi
  have hn := congrArg ULift.down hi
  simp [testLag, i] at hn

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨ULift.{u} ℕ, testLag⟩, 0, 1, ?_⟩
  change testLag 0 ≠ testLag 1
  intro h
  have hn := congrArg ULift.down h
  norm_num [testLag] at hn

def family : Registration arena.{u} (type_of% @reindex_fiberMatrix.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reindex_fiberMatrix.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j h => (h (Subsingleton.elim (α := Unit) j i)).elim,
        rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@reindex_fiberMatrix.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Fourier.DiskStripeFiber.reindex_fiberMatrix.information_unit
  realizationName := `Reg.D5.S3.Fourier.DiskStripeFiber.Reindex.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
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
      path := #["body", "body", "body", "body", "body", "arg", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reindex

end Reg.D5.S3.Fourier.DiskStripeFiber
