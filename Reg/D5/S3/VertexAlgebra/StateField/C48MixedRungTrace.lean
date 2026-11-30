import LeanInformationAuditInterface.Contract.Registration
import D5.S3.VertexAlgebra.StateField.C48MixedRungTrace
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Removing the dimension readout admits zero primary spaces, whose tensor
operator has zero trace. -/

namespace Reg.D5.S3.VertexAlgebra.StateField.C48MixedRungTrace

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE
open scoped TensorProduct

set_option autoImplicit false

noncomputable section

universe u v w

private abbrev Dimensions := ℕ × ℕ × ℕ

private abbrev dimensionSignature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Dimensions)
    (fun _ => Dimensions → Prop)

private def dimensions : Realization dimensionSignature :=
  realize _ (fun _ _ actual expected => actual = expected) (fun e => nomatch e)

private def withoutDimensions : Realization dimensionSignature :=
  realize _ (fun _ _ _ _ => True) (fun e => nomatch e)

private theorem dimensionDependence : ObservationalDependence _ dimensions := by
  intro role
  refine ⟨(), (0, 0, 0), (1, 0, 0), ?_⟩
  intro h
  have bad := Eq.mp (congrFun h (0, 0, 0)) rfl
  exact Nat.one_ne_zero (congrArg Prod.fst bad)

private def traceLaw (readout : Realization dimensionSignature) : Prop :=
  ∀ {P : Type u} {Q : Type v} {R : Type w}
    [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {s : LinearMap.BilinForm ℂ P} {hn : s.Nondegenerate}
    [FiniteDimensional ℂ Q] [FiniteDimensional ℂ R]
    {s₄ : LinearMap.BilinForm ℂ Q} {t : LinearMap.BilinForm ℂ R}
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R} {C : (P ⊗[ℂ] P) →ₗ[ℂ] Q}
    (_hs : s.IsSymm) (_w : WardContractions B D hn t)
    (_hSym : C.comp (TensorProduct.comm ℂ P P).toLinearMap = C)
    (_hSquare : C.comp (rungAdjoint hn s₄ C) = (1593 : ℂ) • LinearMap.id)
    (_hCasimir : C (rungCoevaluation hn) = 0)
    (_hDim : readout.readout () () (Module.finrank ℂ P, Module.finrank ℂ Q, Module.finrank ℂ R)
      (42987519, 40448921875, 8463511703277)),
    LinearMap.trace ℂ (P ⊗[ℂ] P) (mixedRungOperator hn s₄ t B D C ^ 4) =
      533775910978904951167998037281 / 65536

private abbrev traceArena : Arena where
  signature := dimensionSignature
  Law := traceLaw.{u,v,w}

private abbrev ZeroSpace := ULift.{u} (Fin 0) → ℂ

private theorem trace_rejected : ¬ traceArena.{u,v,w}.Law withoutDimensions := by
  intro h
  let s : LinearMap.BilinForm ℂ ZeroSpace.{u} := 0
  have hs : s.IsSymm := ⟨fun _ _ => rfl⟩
  have hn : s.Nondegenerate :=
    ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have ward : WardContractions (0 : (⋀[ℂ]^2 ZeroSpace.{u}) →ₗ[ℂ] ZeroSpace.{u})
      (0 : (⋀[ℂ]^2 ZeroSpace.{u}) →ₗ[ℂ] ZeroSpace.{w}) hn 0 := by
    constructor <;> exact Subsingleton.elim _ _
  have e := h (Q := ZeroSpace.{v}) (s₄ := 0) (C := 0) hs ward
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _) True.intro
  have hz : Module.finrank ℂ (ZeroSpace.{u} ⊗[ℂ] ZeroSpace.{u}) = 0 := by
    simp [Module.finrank_tensorProduct, ZeroSpace]
  have : Subsingleton (ZeroSpace.{u} ⊗[ℂ] ZeroSpace.{u}) := Module.finrank_zero_iff.mp hz
  rw [Subsingleton.elim (mixedRungOperator hn 0 0 0 0 (0 :
    (ZeroSpace.{u} ⊗[ℂ] ZeroSpace.{u}) →ₗ[ℂ] ZeroSpace.{v}) ^ 4)
    (0 : Module.End ℂ (ZeroSpace.{u} ⊗[ℂ] ZeroSpace.{u})), map_zero] at e
  norm_num at e

private abbrev traceStatement : Prop := type_of% @mixedRungOperator_fourth_trace.{u,v,w}

private def traceFamily :
    Registration traceArena.{u,v,w} traceStatement.{u,v,w} where
  actual := dimensions
  bridge := Iff.rfl
  variation := ⟨@mixedRungOperator_fourth_trace, withoutDimensions, trace_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ trace_rejected
  dependence := dimensionDependence

private def dimensionSelection : Option Contract.SourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MixedRungTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }

def traceAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mixedRungOperator_fourth_trace.{u,v,w}) (Realization dimensionSignature) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedRungTrace.traceUnit
  realizationName := ``traceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨traceArena⟩
  objectArena := .source ⟨traceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceArena ⟨traceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := dimensionSelection
  continuation := .unknown
  familyRecord := none
  options := #[]

private def gramLaw (readout : Realization dimensionSignature) : Prop :=
  ∀ {P : Type u} {Q : Type v} {R : Type w}
    [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    {s : LinearMap.BilinForm ℂ P} {hn : s.Nondegenerate}
    [FiniteDimensional ℂ Q] [FiniteDimensional ℂ R]
    {s₄ : LinearMap.BilinForm ℂ Q} {t : LinearMap.BilinForm ℂ R}
    {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R} {C : (P ⊗[ℂ] P) →ₗ[ℂ] Q}
    (_hs : s.IsSymm) (_w : WardContractions B D hn t)
    (_hSym : C.comp (TensorProduct.comm ℂ P P).toLinearMap = C)
    (_hSquare : C.comp (rungAdjoint hn s₄ C) = (1593 : ℂ) • LinearMap.id)
    (_hCasimir : C (rungCoevaluation hn) = 0)
    (_hDim : readout.readout () () (Module.finrank ℂ P, Module.finrank ℂ Q, Module.finrank ℂ R)
      (42987519, 40448921875, 8463511703277))
    (M : Module.End ℂ (P ⊗[ℂ] P)) (A : P →ₗ[ℂ] Module.End ℂ P)
    (_hfact : commutator A = (-W s).comp (mixedOperator hn t B D))
    (_hGram : ∀ a b c d : P, s.tmul s (M (a ⊗ₜ[ℂ] b)) (c ⊗ₜ[ℂ] d) =
      -s c ((A a * A b - A b * A a) d) +
      s₄ (C (a ⊗ₜ[ℂ] b)) (C (c ⊗ₜ[ℂ] d)) +
      (1 / 2 : ℂ) * s (B (wedge a b)) (B (wedge c d)) +
      (75 / 2096 : ℂ) * s a b * s c d + (3 / 8 : ℂ) * s a c * s b d),
    M = mixedRungOperator hn s₄ t B D C ∧
      LinearMap.trace ℂ (P ⊗[ℂ] P) (M ^ 4) = 533775910978904951167998037281 / 65536

private abbrev gramArena : Arena where
  signature := dimensionSignature
  Law := gramLaw.{u,v,w}

private theorem gram_rejected : ¬ gramArena.{u,v,w}.Law withoutDimensions := by
  intro h
  have hDimZero : Module.finrank ℂ (ZeroSpace.{u} ⊗[ℂ] ZeroSpace.{u}) = 0 := by
    simp [Module.finrank_tensorProduct, ZeroSpace]
  have inst : Subsingleton (ZeroSpace.{u} ⊗[ℂ] ZeroSpace.{u}) := Module.finrank_zero_iff.mp hDimZero
  let z : LinearMap.BilinForm ℂ ZeroSpace.{u} := 0
  have hz : z.Nondegenerate :=
    ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have hw : WardContractions (0 : (⋀[ℂ]^2 ZeroSpace.{u}) →ₗ[ℂ] ZeroSpace.{u})
      (0 : (⋀[ℂ]^2 ZeroSpace.{u}) →ₗ[ℂ] ZeroSpace.{w}) hz 0 := by
    constructor <;> exact Subsingleton.elim _ _
  have e := (h (Q := ZeroSpace.{v}) (s₄ := 0) (C := 0) (show z.IsSymm from ⟨fun _ _ => rfl⟩)
    hw (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _) True.intro
    0 0 (Subsingleton.elim _ _) (by intro a b c d; simp [z])).2
  rw [show (0 : Module.End ℂ (ZeroSpace.{u} ⊗[ℂ] ZeroSpace.{u})) ^ 4 = 0 by
    exact Subsingleton.elim _ _, map_zero] at e
  norm_num at e

private abbrev gramStatement : Prop := type_of% @mixedRungGram_fourth_trace.{u,v,w}

private def gramFamily :
    Registration gramArena.{u,v,w} gramStatement.{u,v,w} where
  actual := dimensions
  bridge := Iff.rfl
  variation := ⟨@mixedRungGram_fourth_trace, withoutDimensions, gram_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ gram_rejected
  dependence := dimensionDependence

def gramAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@mixedRungGram_fourth_trace.{u,v,w}) (Realization dimensionSignature) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.StateField.C48MixedRungTrace.gramUnit
  realizationName := ``gramFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gramArena⟩
  objectArena := .source ⟨gramArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gramArena ⟨gramFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := dimensionSelection
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.C48MixedRungTrace
