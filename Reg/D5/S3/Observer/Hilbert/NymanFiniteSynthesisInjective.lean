import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
open _root_.D5.S3.Observer.Hilbert.NymanTailCentering (tailMoment)
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open LeanInformationAudit

namespace Reg.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N) →L[ℂ] Carrier)
  (fun N => EuclideanSpace ℂ (Fin N) → Carrier)

def actual : Realization signature :=
  realize signature (fun _ _ T => ⇑T) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ N : ℕ, Function.Injective (R.readout () N (synthesis N))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he : (0 : EuclideanSpace ℂ (Fin 1)) = EuclideanSpace.basisFun (Fin 1) ℂ 0 :=
    h 1 rfl
  have he' := congrArg (fun c : EuclideanSpace ℂ (Fin 1) => c 0) he
  simpa using he'

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, synthesis 1, ?_⟩
  intro he
  have hz : synthesis 1 (EuclideanSpace.basisFun (Fin 1) ℂ 0) = synthesis 1 0 := by
    simpa [actual, realize] using
      (congrFun he (EuclideanSpace.basisFun (Fin 1) ℂ 0)).symm
  have he' := congrArg (fun c : EuclideanSpace ℂ (Fin 1) => c 0)
    (synthesis_injective 1 hz)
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
  readout := some (realize signature (fun _ _ T => ⇑T) (fun e => nomatch e))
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
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family


namespace CellIdentity

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N)) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ N c => tailMoment N c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) (m : ℕ) {x : ℝ},
    (m : ℝ) ≤ 1 / x → 1 / x < (m : ℝ) + 1 →
      (∑ i : Fin N, c i *
        ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * x)) : ℝ) : ℂ)) =
        R.readout () N c / (x : ℂ) - floorMoment N c m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc := h 0 0 0 (x := 2) (by norm_num) (by norm_num)
  change (∑ i : Fin 0, (0 : EuclideanSpace ℂ (Fin 0)) i *
      ((Int.fract (1 / (((i.val + 1 : ℕ) : ℝ) * 2)) : ℝ) : ℂ)) =
        (1 : ℂ) / (2 : ℝ) - floorMoment 0 0 0 at hc
  norm_num [floorMoment] at hc

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, WithLp.toLp 2 (fun _ => 1), ?_⟩
  change tailMoment 1 0 ≠
    tailMoment 1
      (WithLp.toLp 2 (fun _ => 1))
  norm_num [tailMoment, Fin.sum_univ_one]

def family : Registration arena (type_of% @cell_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cell_identity, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cell_identity) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective.cell_identity.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective.CellIdentity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => tailMoment N c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CellIdentity

namespace FractionalCell

abbrev signature := Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
  (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => Int.fract (1 / ((p.1 : ℝ) * x)))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ) {x : ℝ}, (m : ℝ) ≤ 1 / x → 1 / x < (m : ℝ) + 1 →
    R.readout () ⟨n, m⟩ x = 1 / ((n : ℝ) * x) - ((m / n : ℕ) : ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 0 0 (x := 0) (by norm_num) (by norm_num)
  norm_num [rejected, realize] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 0⟩, 0, 2, ?_⟩
  change Int.fract (1 / (((1 : ℕ) : ℝ) * 0)) ≠
    Int.fract (1 / (((1 : ℕ) : ℝ) * 2))
  norm_num

def family : Registration arena (type_of% @fractional_on_integer_cell) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fractional_on_integer_cell, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fractional_on_integer_cell) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective.fractional_on_integer_cell.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective.FractionalCell.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p x => Int.fract (1 / ((p.1 : ℝ) * x))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family

end FractionalCell

end Reg.D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
