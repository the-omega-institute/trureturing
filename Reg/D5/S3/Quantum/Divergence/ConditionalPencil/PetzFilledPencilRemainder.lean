import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder

/-! Source-bound audits for the filled conditional pencil. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation
open _root_.PetzFilledConditionalResolvent
open _root_.PetzFilledPencilRemainder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder

namespace ShiftedDifference

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x - y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X Y G Z : Matrix n n ℂ} {t v : ℝ}
    (hX : X.PosSemidef) (_ : Y.PosDef)
    (hXt : (X + (t : ℂ) • G).PosSemidef) (_ : (Y + (t : ℂ) • Z).PosDef)
    (_ : ∀ z : n → ℂ, X *ᵥ z = 0 ↔ (X + (t : ℂ) • G) *ᵥ z = 0)
    (_ : 0 ≤ v),
    let E := kernelProjection hX.isHermitian
    let A := pencil Y (X + E) v
    let y := A⁻¹ *ᵥ X.vec
    let W := Matrix.of (fun i j : n => y (j, i))
    let B := G - (Z * W + (v : ℂ) • (W * G))
    L.readout () () (shiftedIntegrand hXt.isHermitian (Y + (t : ℂ) • Z) v)
        (shiftedIntegrand hX.isHermitian Y v) =
      t * ((Wᴴ * (Z * W + (v : ℂ) • (W * G))).trace.re +
          2 * (Wᴴ * B).trace.re - G.trace.re / (1 + v)) +
        t ^ 2 * hermForm (pencil (Y + (t : ℂ) • Z) (X + (t : ℂ) • G + E) v)⁻¹ B.vec

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  have hz : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have hp : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
  have hzt : ((0 : Matrix n n ℂ) + (0 : ℂ) • 0).PosSemidef := by simpa using hz
  have hpt : ((1 : Matrix n n ℂ) + (0 : ℂ) • 0).PosDef := by simpa using hp
  have he := h (G := 0) (Z := 0) (t := 0) (v := 0) hz hp hzt hpt
    (fun z => by simp) le_rfl
  norm_num [rejected, realize] at he

def sourceRegistration : Registration arena.{u} (type_of% @shiftedIntegrand_sub_eq_square.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shiftedIntegrand_sub_eq_square.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    have he := congrFun h 0
    change (0 : ℝ) - 0 = 1 - 0 at he
    norm_num at he

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@shiftedIntegrand_sub_eq_square.{u}) (Realization signature) Unit Unit where
  unitName := `PetzFilledPencilRemainder.shiftedIntegrand_sub_eq_square.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder.ShiftedDifference.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x - y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ShiftedDifference

namespace InverseForm

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] (A C : Matrix n n ℂ) (x g : n → ℂ) (t : ℝ)
    (hA : A.PosDef) (hAt : (A + (t : ℂ) • C).PosDef),
    let y := A⁻¹ *ᵥ x
    let b := g - C *ᵥ y
    L.readout () () (hermForm (A + (t : ℂ) • C)⁻¹ (x + (t : ℂ) • g))
      (hermForm A⁻¹ x + t * (hermForm C y + 2 * (star y ⬝ᵥ b).re) +
        t ^ 2 * hermForm (A + (t : ℂ) • C)⁻¹ b)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  have hp : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
  exact h (1 : Matrix n n ℂ) 0 0 0 0 hp (by simpa using hp)

def sourceRegistration : Registration arena.{u} (type_of% @affine_inverse_square.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_inverse_square.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    have he : (1 : ℝ) = 0 := Eq.mp (congrFun h 0) rfl
    norm_num at he

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@affine_inverse_square.{u}) (Realization signature) Unit Unit where
  unitName := `PetzFilledPencilRemainder.affine_inverse_square.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder.InverseForm.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseForm


namespace ProjectionKernel

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun n => Matrix n n ℂ)
    (fun n => Matrix n n ℂ → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ n x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X T : Matrix n n ℂ}
    (hX : X.IsHermitian) (hT : T.IsHermitian)
    (_ : ∀ z : n → ℂ, X *ᵥ z = 0 ↔ T *ᵥ z = 0),
    L.readout () n (kernelProjection hT) (kernelProjection hX)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  exact h (X := (0 : Matrix n n ℂ)) (T := 0)
    Matrix.isHermitian_zero Matrix.isHermitian_zero (fun _ => Iff.rfl)

def sourceRegistration : Registration arena.{u} (type_of% @kernelProjection_eq_of_same_kernel.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernelProjection_eq_of_same_kernel.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, (fun _ _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun (congrFun he ⟨()⟩) ⟨()⟩
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@kernelProjection_eq_of_same_kernel.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledPencilRemainder.kernelProjection_eq_of_same_kernel.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder.ProjectionKernel.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ n x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProjectionKernel


namespace AffinePencil

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun n => Matrix (n × n) (n × n) ℂ)
    (fun n => Matrix (n × n) (n × n) ℂ → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ n x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [DecidableEq n] (Y Z R G : Matrix n n ℂ) (t v : ℝ),
    L.readout () n (pencil (Y + (t : ℂ) • Z) (R + (t : ℂ) • G) v)
      (pencil Y R v + (t : ℂ) • pencil Z G v)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact h (n := ULift.{u} Unit) 0 0 0 0 0 0

def sourceRegistration : Registration arena.{u} (type_of% @pencil_affine.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pencil_affine.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, (fun _ _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun (congrFun he (⟨()⟩, ⟨()⟩)) (⟨()⟩, ⟨()⟩)
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@pencil_affine.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledPencilRemainder.pencil_affine.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder.AffinePencil.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ n x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AffinePencil

end Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder
