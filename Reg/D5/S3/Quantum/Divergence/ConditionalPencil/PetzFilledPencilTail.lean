import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail

/-! Source-bound audits for the filled conditional pencil. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation
open _root_.PetzFilledConditionalResolvent
open _root_.PetzFilledPencilTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail

namespace PhysicalTail

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x / y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {a : Type u} {e : Type v} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e] [Nonempty a] [Nonempty e]
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (_ : R.PosSemidef)
    (_ : ∀ w : a × e → ℂ, X *ᵥ w = 0 → R *ᵥ w = 0)
    {δ : ℝ} (_ : 0 < δ),
    let P := partialTraceRight X
    let Y := filledRight (partialTraceRight_posSemidef hX).isHermitian ⊗ₖ (1 : Matrix e e ℂ)
    let G := R - X
    let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
      (∀ v : ℝ, 1 ≤ v → ‖WithLp.toLp 2 (residual hX.isHermitian Y G Z v)‖ ≤ L.readout () () K v) ∧
      (∀ t v : ℝ, 0 ≤ t → δ ≤ 1 - t → 1 ≤ v →
        ‖squareIntegrand hX.isHermitian Y G Z t v‖ ≤ C / v ^ 3) ∧
      (∀ t : ℝ, 0 ≤ t → δ ≤ 1 - t →
        IntegrableOn (squareIntegrand hX.isHermitian Y G Z t) (Ioi 0))

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let a := ULift.{u} Unit
  let e := ULift.{v} Unit
  let X : Matrix (a × e) (a × e) ℂ := 0
  have hX : X.PosSemidef := Matrix.PosSemidef.zero
  have hSupport (w : a × e → ℂ) : X *ᵥ w = 0 → X *ᵥ w = 0 := id
  obtain ⟨K, C, _, _, hres, _, _⟩ := h hX hX hSupport zero_lt_one
  have hn := le_trans (norm_nonneg _) (hres 1 le_rfl)
  change (0 : ℝ) ≤ -1 at hn
  norm_num at hn

def sourceRegistration : Registration arena.{u,v} (type_of% @physical_squareIntegrand.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_squareIntegrand.{u,v},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    have he := congrFun h 1
    change (0 : ℝ) / 1 = 1 / 1 at he
    norm_num at he

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@physical_squareIntegrand.{u,v}) (Realization signature) Unit Unit where
  unitName := `PetzFilledPencilTail.physical_squareIntegrand.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.PhysicalTail.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x / y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "body", "body", "arg",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PhysicalTail

namespace ResidualAction

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun p => (p × p) → ℂ)
    (fun p => ((p × p) → ℂ) → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (Y G Z : Matrix n n ℂ) (v : ℝ),
    let y := (pencil Y (filledRight hX) v)⁻¹ *ᵥ X.vec
    let W := Matrix.of (fun i j : n => y (j, i))
    L.readout () n (residual hX Y G Z v) (G - (Z * W + (v : ℂ) • (W * G))).vec

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  exact h (X := (0 : Matrix n n ℂ)) Matrix.isHermitian_zero 0 0 0 0

def sourceRegistration : Registration arena.{u} (type_of% @residual_eq_vec.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@residual_eq_vec.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, (fun _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun he (⟨()⟩, ⟨()⟩)
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@residual_eq_vec.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledPencilTail.residual_eq_vec.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.ResidualAction.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResidualAction

namespace SupportCancellation

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun p => (p × p) → ℂ)
    (fun p => ((p × p) → ℂ) → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (hG : G.IsHermitian)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 → G *ᵥ z = 0)
    {v : ℝ} (hv : 0 ≤ v),
    let Pi := 1 - kernelProjection hX.isHermitian
    let A := pencil Y (filledRight hX.isHermitian) v
    let C := pencil Z G v
    L.readout () n ((v : ℂ) • residual hX.isHermitian Y G Z v)
      (C *ᵥ (A⁻¹ *ᵥ (Y * Pi).vec) - (Z * Pi).vec)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  have hz : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have hp : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
  exact h (G := 0) (Z := 0) hz hp Matrix.isHermitian_zero (fun _ => id) (v := 0) le_rfl

def sourceRegistration : Registration arena.{u} (type_of% @smul_residual.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@smul_residual.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, (fun _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun he (⟨()⟩, ⟨()⟩)
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@smul_residual.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledPencilTail.smul_residual.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.SupportCancellation.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SupportCancellation

namespace PhysicalKernels

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ a : Type u, Type v) (fun p => (p.1 × p.2) → ℂ)
    (fun p => ((p.1 × p.2) → ℂ) → Prop)

private def actual : Realization signature.{u,v} :=
  realize signature.{u,v} (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature.{u,v} :=
  realize signature.{u,v} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law L := ∀ {a : Type u} {e : Type v} [Fintype a] [DecidableEq a]
    [Fintype e] [DecidableEq e] [Nonempty a] [Nonempty e]
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    (hSupport : ∀ w : a × e → ℂ, X *ᵥ w = 0 → R *ᵥ w = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1),
    let Xt := X + (t : ℂ) • (R - X)
    (∀ w : a × e → ℂ, L.readout () ⟨a, e⟩ (X *ᵥ w) 0 ↔ Xt *ᵥ w = 0) ∧
    (∀ u : a → ℂ, partialTraceRight X *ᵥ u = 0 ↔ partialTraceRight Xt *ᵥ u = 0)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let a := ULift.{u} Unit
  let e := ULift.{v} Unit
  have hz : (0 : Matrix (a × e) (a × e) ℂ).PosSemidef := Matrix.PosSemidef.zero
  exact ((h hz hz (fun _ => id) (t := 0) le_rfl zero_lt_one).1 0).mpr (by simp)

def sourceRegistration : Registration arena.{u,v} (type_of% @physical_segment_common_kernels.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_segment_common_kernels.{u,v},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} Unit, ULift.{v} Unit⟩, 0, (fun _ => 1), ?_⟩
    intro h
    have he := Eq.mp (congrFun h 0) (Eq.refl 0)
    have hc := congrFun he (⟨()⟩, ⟨()⟩)
    exact one_ne_zero (show (1 : ℂ) = 0 from hc)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@physical_segment_common_kernels.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `PetzFilledPencilTail.physical_segment_common_kernels.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.PhysicalKernels.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v} (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PhysicalKernels

namespace ResidualBound

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x / y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (hG : G.IsHermitian)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 → G *ᵥ z = 0)
    {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hYL : p • (1 : Matrix n n ℂ) ≤ Y)
    (hXR : s • (1 : Matrix n n ℂ) ≤ filledRight hX.isHermitian),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, 1 ≤ v →
      ‖WithLp.toLp 2 (residual hX.isHermitian Y G Z v)‖ ≤ L.readout () () K v

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Empty
  have hx : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have hy : (0 : Matrix n n ℂ).PosDef := by
    rw [Subsingleton.elim (0 : Matrix n n ℂ) 1]
    exact Matrix.PosDef.one
  have hG : (0 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_zero
  have hker (z : n → ℂ) : (0 : Matrix n n ℂ) *ᵥ z = 0 → (0 : Matrix n n ℂ) *ᵥ z = 0 := id
  have hp : (0 : ℝ) < 1 := zero_lt_one
  have hYL : (1 : ℝ) • (1 : Matrix n n ℂ) ≤ 0 := le_of_eq (Subsingleton.elim _ _)
  have hXR : (1 : ℝ) • (1 : Matrix n n ℂ) ≤ filledRight hx.isHermitian :=
    le_of_eq (Subsingleton.elim _ _)

  obtain ⟨K, _, hres⟩ := h (Z := 0) hx hy hG hker hp hp hYL hXR
  have hn := le_trans (norm_nonneg _) (hres 1 le_rfl)
  change (0 : ℝ) ≤ -1 at hn
  norm_num at hn

def sourceRegistration : Registration arena.{u} (type_of% @norm_residual_le.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_residual_le.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    have he := congrFun h 1
    change (0 : ℝ) / 1 = 1 / 1 at he
    norm_num at he

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@norm_residual_le.{u}) (Realization signature) Unit Unit where
  unitName := `PetzFilledPencilTail.norm_residual_le.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.ResidualBound.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x / y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResidualBound

namespace SquareBound

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x / y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (hG : G.IsHermitian)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 → G *ᵥ z = 0)
    {p s δ : ℝ} (hp : 0 < p) (hs : 0 < s) (hδ : 0 < δ)
    (hYL : p • (1 : Matrix n n ℂ) ≤ Y)
    (hXR : s • (1 : Matrix n n ℂ) ≤ filledRight hX.isHermitian)
    (hYEnd : (Y + Z).PosSemidef)
    (hXEnd : (X + G + kernelProjection hX.isHermitian).PosSemidef),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t v : ℝ), 0 ≤ t → δ ≤ 1 - t → 1 ≤ v →
      ‖squareIntegrand hX.isHermitian Y G Z t v‖ ≤ L.readout () () C (v ^ 3)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Empty
  have hx : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have hy : (0 : Matrix n n ℂ).PosDef := by
    rw [Subsingleton.elim (0 : Matrix n n ℂ) 1]
    exact Matrix.PosDef.one
  have hG : (0 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_zero
  have hker (z : n → ℂ) : (0 : Matrix n n ℂ) *ᵥ z = 0 → (0 : Matrix n n ℂ) *ᵥ z = 0 := id
  have hp : (0 : ℝ) < 1 := zero_lt_one
  have hYL : (1 : ℝ) • (1 : Matrix n n ℂ) ≤ 0 := le_of_eq (Subsingleton.elim _ _)
  have hXR : (1 : ℝ) • (1 : Matrix n n ℂ) ≤ filledRight hx.isHermitian :=
    le_of_eq (Subsingleton.elim _ _)
  have hYEnd : ((0 : Matrix n n ℂ) + 0).PosSemidef := by simpa using hx
  have hXEnd : ((0 : Matrix n n ℂ) + 0 + kernelProjection hx.isHermitian).PosSemidef := by
    rw [Subsingleton.elim ((0 : Matrix n n ℂ) + 0 + kernelProjection hx.isHermitian) 0]
    exact hx

  obtain ⟨C, _, hq⟩ := h hx hy hG hker hp hp hp hYL hXR hYEnd hXEnd
  have hn := le_trans (norm_nonneg _) (hq 0 1 le_rfl (by norm_num) le_rfl)
  change (0 : ℝ) ≤ -1 at hn
  norm_num at hn

def sourceRegistration : Registration arena.{u} (type_of% @norm_squareIntegrand_le.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_squareIntegrand_le.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    intro h
    have he := congrFun h 1
    change (0 : ℝ) / 1 = 1 / 1 at he
    norm_num at he

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@norm_squareIntegrand_le.{u}) (Realization signature) Unit Unit where
  unitName := `PetzFilledPencilTail.norm_squareIntegrand_le.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.SquareBound.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x / y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "body", "body", "body", "body", "body",
        "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquareBound

namespace IntegrableSquare

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ n : Type u, Σ _ : Fintype n,
    Σ _ : DecidableEq n, ℝ) (fun _ => ℝ → ℝ → ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ p evaluate => evaluate p.2.2.2) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (hG : G.IsHermitian)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 → G *ᵥ z = 0)
    {p s δ t : ℝ} (hp : 0 < p) (hs : 0 < s) (hδ : 0 < δ)
    (hYL : p • (1 : Matrix n n ℂ) ≤ Y)
    (hXR : s • (1 : Matrix n n ℂ) ≤ filledRight hX.isHermitian)
    (hYEnd : (Y + Z).PosSemidef)
    (hXEnd : (X + G + kernelProjection hX.isHermitian).PosSemidef)
    (ht : 0 ≤ t) (hδt : δ ≤ 1 - t),
    IntegrableOn (L.readout () ⟨n, inferInstance, inferInstance, t⟩
      (squareIntegrand hX.isHermitian Y G Z)) (Ioi 0)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Empty
  have hx : (0 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.zero
  have hy : (0 : Matrix n n ℂ).PosDef := by
    rw [Subsingleton.elim (0 : Matrix n n ℂ) 1]
    exact Matrix.PosDef.one
  have hG : (0 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_zero
  have hker (z : n → ℂ) : (0 : Matrix n n ℂ) *ᵥ z = 0 → (0 : Matrix n n ℂ) *ᵥ z = 0 := id
  have hp : (0 : ℝ) < 1 := zero_lt_one
  have hYL : (1 : ℝ) • (1 : Matrix n n ℂ) ≤ 0 := le_of_eq (Subsingleton.elim _ _)
  have hXR : (1 : ℝ) • (1 : Matrix n n ℂ) ≤ filledRight hx.isHermitian :=
    le_of_eq (Subsingleton.elim _ _)
  have hYEnd : ((0 : Matrix n n ℂ) + 0).PosSemidef := by simpa using hx
  have hXEnd : ((0 : Matrix n n ℂ) + 0 + kernelProjection hx.isHermitian).PosSemidef := by
    rw [Subsingleton.elim ((0 : Matrix n n ℂ) + 0 + kernelProjection hx.isHermitian) 0]
    exact hx

  have he : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) :=
    h hx hy hG hker hp hp hp hYL hXR hYEnd hXEnd (t := 0) le_rfl (by norm_num)
  simpa [integrableOn_const_iff, Real.volume_Ioi] using he

def sourceRegistration : Registration arena.{u} (type_of% @integrableOn_squareIntegrand.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integrableOn_squareIntegrand.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    let n := ULift.{u} Unit
    refine ⟨⟨n, inferInstance, inferInstance, 0⟩, (fun _ _ => 0), (fun _ _ => 1), ?_⟩
    intro h
    have he := congrFun h 0
    exact zero_ne_one (show (0 : ℝ) = 1 from he)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@integrableOn_squareIntegrand.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledPencilTail.integrableOn_squareIntegrand.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.IntegrableSquare.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p evaluate => evaluate p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[0, 14]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegrableSquare


private def reverseComplexOrder : PartialOrder ℂ :=
  inferInstanceAs (PartialOrder ℂᵒᵈ)

namespace PositiveProjection

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun _ => PartialOrder ℂ)
    (fun n => Matrix n n ℂ → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ n order => @Matrix.PosSemidef n ℂ _ order _) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian),
    L.readout () n inferInstance (kernelProjection hX)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  exact h (X := (0 : Matrix n n ℂ)) Matrix.isHermitian_zero

def sourceRegistration : Registration arena.{u} (type_of% @kernelProjection_posSemidef.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernelProjection_posSemidef.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    let n := ULift.{u} Unit
    refine ⟨n, inferInstance, reverseComplexOrder, ?_⟩
    intro h
    have hgood : (1 : Matrix n n ℂ).PosSemidef := Matrix.PosSemidef.one
    have hbad : @Matrix.PosSemidef n ℂ _ reverseComplexOrder _ (1 : Matrix n n ℂ) :=
      Eq.mp (congrFun h 1) hgood
    let x : n →₀ ℂ := Finsupp.single ⟨()⟩ 1
    have hn := hbad.2 x
    change x.sum (fun i xi => x.sum fun j xj => star xi * (1 : Matrix n n ℂ) i j * xj) ≤ 0 at hn
    have hle : (1 : ℂ) ≤ 0 := by simpa [x, Finsupp.sum_single_index] using hn
    exact (not_le_of_gt (show (0 : ℂ) < 1 by positivity)) hle

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@kernelProjection_posSemidef.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledPencilTail.kernelProjection_posSemidef.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.PositiveProjection.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ n order => @Matrix.PosSemidef n ℂ _ order _) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PositiveProjection


namespace PositiveFill

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun _ => PartialOrder ℂ)
    (fun n => Matrix n n ℂ → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ n order => @Matrix.PosDef n ℂ _ order _) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.PosSemidef),
    L.readout () n inferInstance (filledRight hX.isHermitian)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  exact h (X := (0 : Matrix n n ℂ)) Matrix.PosSemidef.zero

def sourceRegistration : Registration arena.{u} (type_of% @filledRight_posDef.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@filledRight_posDef.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    let n := ULift.{u} Unit
    refine ⟨n, inferInstance, reverseComplexOrder, ?_⟩
    intro h
    have hgood : (1 : Matrix n n ℂ).PosDef := Matrix.PosDef.one
    have hbad : @Matrix.PosDef n ℂ _ reverseComplexOrder _ (1 : Matrix n n ℂ) :=
      Eq.mp (congrFun h 1) hgood
    let x : n →₀ ℂ := Finsupp.single ⟨()⟩ 1
    have hx : x ≠ 0 := by
      intro hz
      have hzero := congrArg (fun f : n →₀ ℂ => f ⟨()⟩) hz
      simp [x] at hzero
    have hn := hbad.2 hx
    change x.sum (fun i xi => x.sum fun j xj => star xi * (1 : Matrix n n ℂ) i j * xj) < 0 at hn
    have hlt : (1 : ℂ) < 0 := by simpa [x, Finsupp.sum_single_index] using hn
    exact (not_lt_of_ge (show (0 : ℂ) ≤ 1 by positivity)) hlt

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@filledRight_posDef.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledPencilTail.filledRight_posDef.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.PositiveFill.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ n order => @Matrix.PosDef n ℂ _ order _) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PositiveFill


namespace SupportDomination

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) (fun n => Matrix n n ℂ)
    (fun n => Matrix n n ℂ → Prop)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ n A B => A ≤ B) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law L := ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {X R : Matrix n n ℂ}
    (_ : X.PosSemidef) (_ : R.PosSemidef)
    (_ : ∀ w : n → ℂ, X *ᵥ w = 0 → R *ᵥ w = 0),
    ∃ B : ℝ, L.readout () n R (B • X)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let n := ULift.{u} Unit
  obtain ⟨_, hbad⟩ := h (X := (0 : Matrix n n ℂ)) (R := 0)
    Matrix.PosSemidef.zero Matrix.PosSemidef.zero (fun _ hz => hz)
  exact hbad

def sourceRegistration : Registration arena.{u} (type_of% @exists_domination.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_domination.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro i
    let n := ULift.{u} Unit
    refine ⟨n, 0, 1, ?_⟩
    intro h
    have h0 : (0 : Matrix n n ℂ) ≤ 0 := le_rfl
    have h1 : (1 : Matrix n n ℂ) ≤ 0 := Eq.mp (congrFun h 0) h0
    have hneg : (-(1 : Matrix n n ℂ)).PosSemidef := by
      simpa using Matrix.le_iff.mp h1
    have hd := (Complex.nonneg_iff.mp (hneg.diag_nonneg (i := ⟨()⟩))).1
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (by simpa using hd)

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_domination.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledPencilTail.exists_domination.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.SupportDomination.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ n A B => A ≤ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SupportDomination

namespace KernelAnnihilation

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u)
    (fun n => Matrix n n ℂ) (fun n => Matrix n n ℂ)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ M => M) (fun e => nomatch e)

private def shifted : Realization signature.{u} :=
  realize signature.{u}
    (fun _ n M => M + (Matrix.of fun _ _ => 1 : Matrix n n ℂ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {n : Type u} [Fintype n] [DecidableEq n] {X M : Matrix n n ℂ}
    (hX : X.IsHermitian) (_ : ∀ z : n → ℂ, X *ᵥ z = 0 → M *ᵥ z = 0),
    R.readout () n M * kernelProjection hX = 0

private theorem shifted_fails : ¬ arena.{u}.Law shifted := by
  intro h
  let n := ULift.{u} Unit
  let Z : Matrix n n ℂ := 0
  let hZ : Z.IsHermitian := Matrix.isHermitian_zero
  have hkernel : kernelProjection hZ = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [Matrix.one_mulVec]
    exact (kernelProjection_mulVec_eq_self_iff hZ v).mpr (Matrix.zero_mulVec v)
  have he := h (X := Z) (M := Z) hZ (fun _ hv => hv)
  change (Z + (Matrix.of fun _ _ => 1 : Matrix n n ℂ)) * kernelProjection hZ = 0 at he
  rw [hkernel, mul_one] at he
  have hz := congrArg (fun A : Matrix n n ℂ => A ⟨()⟩ ⟨()⟩) he
  norm_num [Z, Matrix.add_apply, Matrix.of_apply] at hz

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let n := ULift.{u} Unit
  refine ⟨n, (0 : Matrix n n ℂ), 1, ?_⟩
  intro he
  have hz := congrArg (fun A : Matrix n n ℂ => A ⟨()⟩ ⟨()⟩) he
  change (0 : ℂ) = (1 : Matrix n n ℂ) ⟨()⟩ ⟨()⟩ at hz
  rw [Matrix.one_apply_eq] at hz
  exact zero_ne_one hz

def sourceRegistration : Registration arena.{u} (type_of% @mul_kernelProjection_eq_zero.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mul_kernelProjection_eq_zero.{u}, shifted, shifted_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual shifted shifted_fails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mul_kernelProjection_eq_zero.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzFilledPencilTail.mul_kernelProjection_eq_zero.__information_unit
  realizationName :=
    Lean.Name.str `Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail.KernelAnnihilation
      "sourceRegistration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ M => M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KernelAnnihilation

end Reg.D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
