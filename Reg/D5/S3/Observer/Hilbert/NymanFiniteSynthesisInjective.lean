import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open LeanInformationAudit

namespace Reg.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N)) (fun _ => Carrier)

def actual : Realization signature :=
  realize signature (fun _ N c => synthesis N c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ N : ℕ, Function.Injective (R.readout () N)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he : (0 : EuclideanSpace ℂ (Fin 1)) = EuclideanSpace.basisFun (Fin 1) ℂ 0 :=
    h 1 rfl
  have he' := congrArg (fun c : EuclideanSpace ℂ (Fin 1) => c 0) he
  simpa using he'

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, (0 : EuclideanSpace ℂ (Fin 1)),
    EuclideanSpace.basisFun (Fin 1) ℂ 0, ?_⟩
  change synthesis 1 0 ≠ synthesis 1 (EuclideanSpace.basisFun (Fin 1) ℂ 0)
  intro he
  have he' := congrArg (fun c : EuclideanSpace ℂ (Fin 1) => c 0)
    (synthesis_injective 1 he)
  simpa using he'

def family : Registration arena (type_of% @synthesis_injective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨synthesis_injective, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@synthesis_injective) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective.synthesis_injective.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => synthesis N c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family

namespace Inverse

abbrev Coeff (N : ℕ) := EuclideanSpace ℂ (Fin N)

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => Coeff N ≃ₗ[ℂ] Coeff N) (fun N => Coeff N →ₗ[ℂ] Coeff N)

def actual : Realization signature :=
  realize signature (fun _ _ G => G.toLinearMap) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ N : ℕ, ∃ G : Coeff N ≃ₗ[ℂ] Coeff N,
    R.readout () N G = gramOperator N ∧
      (distance N ^ 2 : ℂ) = 1 - inner ℂ (correlations N) (G.symm (correlations N))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨G, hG, _⟩ := h 1
  change (0 : Coeff 1 →ₗ[ℂ] Coeff 1) = gramOperator 1 at hG
  let c : Coeff 1 := EuclideanSpace.basisFun (Fin 1) ℂ 0
  have hk : (gramOperator 1).ker = (synthesis 1).ker :=
    (synthesis 1).ker_adjoint_comp_self
  have hsc : synthesis 1 c = 0 := by
    have hm : c ∈ (gramOperator 1).ker := by rw [← hG]; simp
    exact (show c ∈ (synthesis 1).ker from hk ▸ hm)
  have hcz : c = 0 := synthesis_injective 1 (by simpa only [map_zero] using hsc)
  have he := congrArg (fun z : Coeff 1 => z 0) hcz
  simpa [c] using he

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, LinearEquiv.refl ℂ (Coeff 1), LinearEquiv.neg ℂ, ?_⟩
  change (LinearEquiv.refl ℂ (Coeff 1)).toLinearMap ≠
    (LinearEquiv.neg ℂ : Coeff 1 ≃ₗ[ℂ] Coeff 1).toLinearMap
  intro he
  have hv := congrArg (fun L : Coeff 1 →ₗ[ℂ] Coeff 1 =>
    L (EuclideanSpace.basisFun (Fin 1) ℂ 0) 0) he
  simpa using hv

def family : Registration arena (type_of% @finite_gram_distance_inverse) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finite_gram_distance_inverse, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_gram_distance_inverse) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective.finite_gram_distance_inverse.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective.Inverse.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => G.toLinearMap) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family

end Inverse

end Reg.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
