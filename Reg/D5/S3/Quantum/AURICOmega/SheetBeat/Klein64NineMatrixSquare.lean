import D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Register the readouts of the nine-matrix square, the frame dephasing and the beat. -/
namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity (Axis Mat)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open scoped Matrix

set_option autoImplicit false

/-- The coefficient vector with a single `1` at the top-left entry. -/
private def corner : Fin 3 → Fin 3 → ℚ := fun b k => if b = 0 ∧ k = 0 then 1 else 0

private theorem comb_zero : comb (fun _ _ => 0) = 0 := by
  simp [comb]

private theorem comb_corner : comb corner = square 0 0 := by
  simp [comb, corner, Fin.sum_univ_three]

namespace TraceCoefficients

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℚ (fun _ => Fin 3 → Fin 3 → ℚ) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ _ ζ => comb ζ) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (α : ℚ) (ζ : Fin 3 → Fin 3 → ℚ),
    (α • (1 : Mat) + R.readout () α ζ).trace = 4 * α ∧
      ∀ b k, ((α • (1 : Mat) + comb ζ) * square b k).trace = 4 * ζ b k

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h 0 (fun _ _ => 0)).1
  change ((0 : ℚ) • (1 : Mat) + 1).trace = 4 * 0 at bad
  exact (by decide +kernel : ¬ ((0 : ℚ) • (1 : Mat) + 1).trace = 4 * 0) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, fun _ _ => 0, corner, ?_⟩
  change comb (fun _ _ => 0) ≠ comb corner
  rw [comb_zero, comb_corner]
  decide +kernel

def source : Registration arena (type_of% @trace_coefficients) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨trace_coefficients, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@trace_coefficients) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.trace_coefficients.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.TraceCoefficients.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ζ => comb ζ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "arg", "arg"], stateBinder := 1,
      functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TraceCoefficients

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
    R.readout () () X = X ↔
      X = (X.trace / 4) • (1 : Mat) + comb (fun b k => (X * square b k).trace / 4)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h 1).mpr ((transpose_eq_iff_eq_expansion 1).mp Matrix.transpose_one)
  change (1 : Mat) + 1 = 1 at bad
  exact (by decide +kernel : ¬ (1 : Mat) + 1 = 1) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change (0 : Mat)ᵀ ≠ (1 : Mat)ᵀ
  decide +kernel

def source : Registration arena (type_of% @transpose_eq_iff_eq_expansion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨transpose_eq_iff_eq_expansion, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@transpose_eq_iff_eq_expansion) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.transpose_eq_iff_eq_expansion.__information_unit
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
      path := #["body", "fn", "arg", "fn", "arg"], stateBinder := 0,
      functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Expansion

namespace Jordan

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 3 → Fin 3 → ℚ) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ _ μ => comb μ * comb μ) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ μ : Fin 3 → Fin 3 → ℚ,
    R.readout () () μ = normSq μ • (1 : Mat) + comb (fun b k => 2 * jordan μ b k)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h (fun _ _ => 0)
  change (1 : Mat) = normSq (fun _ _ => 0) • (1 : Mat) +
    comb (fun b k => 2 * jordan (fun _ _ => 0) b k) at bad
  have hz : (fun b k => 2 * jordan (fun (_ : Fin 3) (_ : Fin 3) => (0 : ℚ)) b k) =
      fun _ _ => 0 := by
    funext b k
    simp [jordan]
  rw [hz, comb_zero] at bad
  simp [normSq] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), fun _ _ => 0, corner, ?_⟩
  change comb (fun _ _ => 0) * comb (fun _ _ => 0) ≠ comb corner * comb corner
  rw [comb_zero, comb_corner]
  decide +kernel

def source : Registration arena (type_of% @comb_mul_self) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨comb_mul_self, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@comb_mul_self) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.comb_mul_self.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.Jordan.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ μ => comb μ * comb μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"], stateBinder := 0,
      functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Jordan

namespace Commutant

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℚ, Σ _ : Fin 3, Fin 3)
    (fun _ => Fin 3 → Fin 3 → ℚ) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ _ ζ => comb ζ) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => square 1 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (α : ℚ) (ζ : Fin 3 → Fin 3 → ℚ) (b k : Fin 3),
    Commute (α • (1 : Mat) + R.readout () ⟨α, b, k⟩ ζ) (square b k) ↔
      ∀ b' k', b' ≠ b → k' ≠ k → ζ b' k' = 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := (h 0 (fun _ _ => 0) 0 0).mpr (fun _ _ _ _ => rfl)
  change Commute ((0 : ℚ) • (1 : Mat) + square 1 1) (square 0 0) at bad
  have e := bad.eq
  exact (by decide +kernel :
    ¬ ((0 : ℚ) • (1 : Mat) + square 1 1) * square 0 0 =
      square 0 0 * ((0 : ℚ) • (1 : Mat) + square 1 1)) e

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨0, 0, 0⟩, fun _ _ => 0, corner, ?_⟩
  change comb (fun _ _ => 0) ≠ comb corner
  rw [comb_zero, comb_corner]
  decide +kernel

def source : Registration arena (type_of% @commute_square_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨commute_square_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@commute_square_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.commute_square_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.Commutant.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ζ => comb ζ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"], stateBinder := 0,
      functionOperand := false, stateOperand := some #["arg"], booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Commutant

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
    R.readout () ⟨c, a⟩ Y = c • Y + (1 - c) • ((Y.trace / 4) • (1 : Mat) +
      ∑ k, ((Y * square a k).trace / 4) • square a k)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h 1 0 1
  change (0 : Mat) = (1 : ℚ) • (1 : Mat) + (1 - 1 : ℚ) • (((1 : Mat).trace / 4) • (1 : Mat) +
      ∑ k, (((1 : Mat) * square 0 k).trace / 4) • square 0 k) at bad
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
    ∃ a' : Fin 3, ∀ (c : ℚ) (Y : Mat),
      (gateProduct gs)ᵀ * frameDephase c a (gateProduct gs * Y * (gateProduct gs)ᵀ) *
        R.readout () a gs = frameDephase c a' Y

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨a', ha'⟩ := h [] 0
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
      path := #["body", "body", "arg", "body", "body", "body", "fn", "arg", "arg"],
      stateBinder := 0, functionOperand := false, stateOperand := some #["arg"],
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Comoving

namespace StateDephase

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℚ, Fin 3)
    (fun _ => Fin 3 → Fin 3 → ℚ) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ p ζ => frameDephase p.1 p.2 (state ζ)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : ℚ) (a : Fin 3) (ζ : Fin 3 → Fin 3 → ℚ),
    R.readout () ⟨c, a⟩ ζ = state (retain c a ζ)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h 1 0 (fun _ _ => 0)
  change (0 : Mat) = state (retain 1 0 (fun _ _ => 0)) at bad
  exact (by decide +kernel : ¬ (0 : Mat) = state (retain 1 0 (fun _ _ => 0))) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 0⟩, fun _ _ => 0, corner, ?_⟩
  change frameDephase 1 0 (state (fun _ _ => 0)) ≠ frameDephase 1 0 (state corner)
  decide +kernel

def source : Registration arena (type_of% @frameDephase_state) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨frameDephase_state, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@frameDephase_state) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.frameDephase_state.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.StateDephase.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p ζ => frameDephase p.1 p.2 (state ζ)) (fun e => nomatch e))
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

end StateDephase

namespace Beat

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℚ, Fin 3)
    (fun _ => Fin 3 → Fin 3 → ℚ) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ p ζ => squareNormalize (frameDephase p.1 p.2 (state ζ)))
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : ℚ) (a : Fin 3) (ζ : Fin 3 → Fin 3 → ℚ),
    R.readout () ⟨c, a⟩ ζ = state (beat c a ζ)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad := h 1 0 (fun _ _ => 0)
  change (0 : Mat) = state (beat 1 0 (fun _ _ => 0)) at bad
  exact (by decide +kernel : ¬ (0 : Mat) = state (beat 1 0 (fun _ _ => 0))) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 0⟩, fun _ _ => 0, corner, ?_⟩
  change squareNormalize (frameDephase 1 0 (state (fun _ _ => 0))) ≠
    squareNormalize (frameDephase 1 0 (state corner))
  rw [squareNormalize_frameDephase_state, squareNormalize_frameDephase_state]
  decide +kernel

def source : Registration arena (type_of% @squareNormalize_frameDephase_state) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨squareNormalize_frameDephase_state, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@squareNormalize_frameDephase_state) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.squareNormalize_frameDephase_state.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare.Beat.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p ζ => squareNormalize (frameDephase p.1 p.2 (state ζ)))
      (fun e => nomatch e))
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

end Beat

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
