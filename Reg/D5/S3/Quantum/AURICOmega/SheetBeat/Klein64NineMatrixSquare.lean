import D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Register the readouts of the expansion in the nine-matrix square and of the comoving frame. -/
namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity (Axis Mat)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open scoped Matrix

set_option autoImplicit false

namespace Expansion

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Mat) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ _ X => Xᵀ) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ X => X + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ X : Mat,
    (X.trace / 4) • (1 : Mat) + comb (fun b k => (X * square b k).trace / 4) =
      (1/2 : ℚ) • (X + R.readout () () X)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (expansion_eq_symm_part 0).symm.trans (h 0)
  change (1/2 : ℚ) • ((0 : Mat) + (0 : Mat)ᵀ) = (1/2 : ℚ) • ((0 : Mat) + ((0 : Mat) + 1)) at bad
  exact (by decide +kernel :
    ¬ (1/2 : ℚ) • ((0 : Mat) + (0 : Mat)ᵀ) = (1/2 : ℚ) • ((0 : Mat) + ((0 : Mat) + 1))) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change (0 : Mat)ᵀ ≠ (1 : Mat)ᵀ
  decide +kernel

def source : Registration arena (type_of% @expansion_eq_symm_part) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨expansion_eq_symm_part, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@expansion_eq_symm_part) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.expansion_eq_symm_part.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.Expansion.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => Xᵀ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg"], stateBinder := 0,
      functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Expansion

namespace Dephase

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℚ, Fin 3) (fun _ => Mat) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ p Y => frameDephase p.1 p.2 Y) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : ℚ) (a : Fin 3) (Y : Mat),
    R.readout () ⟨c, a⟩ Y = c • Y + (1 - c) • frameProj a Y

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h 1 0 1
  change (0 : Mat) = (1 : ℚ) • (1 : Mat) + (1 - 1 : ℚ) • frameProj 0 1 at bad
  rw [sub_self, zero_smul, add_zero, one_smul] at bad
  exact (by decide +kernel : ¬ (0 : Mat) = 1) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 0⟩, 0, 1, ?_⟩
  change frameDephase 1 0 0 ≠ frameDephase 1 0 1
  decide +kernel

def source : Registration arena (type_of% @frameDephase_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨frameDephase_eq, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@frameDephase_eq) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.frameDephase_eq.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.Dephase.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p Y => frameDephase p.1 p.2 Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"], stateBinder := 2,
      functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dephase

namespace Comoving

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Fin 3) (fun _ => List (Fin 64)) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ _ gs => gateProduct gs) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (gs : List (Fin 64)) (a : Fin 3),
    ∃ a' : Fin 3, (∀ (c : ℚ) (Y : Mat),
      (gateProduct gs)ᵀ * frameDephase c a (gateProduct gs * Y * (gateProduct gs)ᵀ) *
        R.readout () a gs = frameDephase c a' Y) ∧
      ∀ c : ℚ, c ≠ 1 → ∀ a'' : Fin 3,
        (gateProduct gs)ᵀ *
            frameDephase c a (gateProduct gs * square a' 0 * (gateProduct gs)ᵀ) *
          gateProduct gs = frameDephase c a'' (square a' 0) → a'' = a'

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨a', ha', -⟩ := h [] 0
  have bad := ha' 1 1
  change (gateProduct [])ᵀ * frameDephase 1 0 (gateProduct [] * 1 * (gateProduct [])ᵀ) * 0 =
    frameDephase 1 a' 1 at bad
  rw [Matrix.mul_zero] at bad
  exact (by decide +kernel : ∀ a' : Fin 3, ¬ (0 : Mat) = frameDephase 1 a' 1) a' bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, [], [0], ?_⟩
  change gateProduct [] ≠ gateProduct [0]
  decide +kernel

def source : Registration arena (type_of% @gateProduct_conj_frameDephase) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨gateProduct_conj_frameDephase, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@gateProduct_conj_frameDephase) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.gateProduct_conj_frameDephase.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.Comoving.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ gs => gateProduct gs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "body", "body", "fn", "arg", "arg"],
      stateBinder := 0, functionOperand := false, stateOperand := some #["arg"],
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Comoving

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
