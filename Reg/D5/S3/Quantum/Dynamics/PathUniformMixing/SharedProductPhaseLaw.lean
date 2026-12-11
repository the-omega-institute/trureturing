import D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Real projections of the prescribed phase pair moments. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit MeasureTheory Set
open scoped BigOperators

noncomputable section

private abbrev realPart : Signature := signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization realPart :=
  realize realPart (fun _ _ z => z.re) (fun e => nomatch e)

private def rejected : Realization realPart :=
  realize realPart (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev leftMeanArena : Arena where
  signature := realPart
  Law R := ∀ {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
      (same : Bool) (i j : Fin h),
    (∫ z, (phasePair same i j z.1).re ∂sharedPhaseLaw hh hk) =
      R.readout () () (phasePairTarget same i j)

private theorem leftMean_rejected_fails : ¬ leftMeanArena.Law rejected := by
  intro bad
  have badEq := bad (h := 1) (k := 1) (by decide) (by decide) false 0 0
  have actualEq := sharedPhaseLaw_real_left_mean (h := 1) (k := 1) (by decide) (by decide) false 0 0
  have hbad : _ = (0 : ℝ) := badEq
  rw [hbad] at actualEq
  norm_num [phasePairTarget] at actualEq

def leftMeanFamily : Registration leftMeanArena (type_of% @sharedPhaseLaw_real_left_mean) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharedPhaseLaw_real_left_mean, rejected, leftMean_rejected_fails⟩
  sensitivity := sensitivity _ _ _ leftMean_rejected_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℂ).re ≠ (1 : ℂ).re
    norm_num

def leftMeanAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharedPhaseLaw_real_left_mean) (Realization realPart) Unit Unit where
  unitName := Lean.Name.str ``sharedPhaseLaw_real_left_mean "__information_unit"
  realizationName := ``leftMeanFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leftMeanArena⟩
  objectArena := .source ⟨leftMeanArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source leftMeanArena ⟨leftMeanFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realPart (fun _ _ z => z.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rightMeanArena : Arena where
  signature := realPart
  Law R := ∀ {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
      (same : Bool) (i j : Fin k),
    (∫ z, (phasePair same i j z.2).re ∂sharedPhaseLaw hh hk) =
      R.readout () () (phasePairTarget same i j)

private theorem rightMean_rejected_fails : ¬ rightMeanArena.Law rejected := by
  intro bad
  have badEq := bad (h := 1) (k := 1) (by decide) (by decide) false 0 0
  have actualEq := sharedPhaseLaw_real_right_mean (h := 1) (k := 1) (by decide) (by decide) false 0 0
  have hbad : _ = (0 : ℝ) := badEq
  rw [hbad] at actualEq
  norm_num [phasePairTarget] at actualEq

def rightMeanFamily : Registration rightMeanArena (type_of% @sharedPhaseLaw_real_right_mean) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharedPhaseLaw_real_right_mean, rejected, rightMean_rejected_fails⟩
  sensitivity := sensitivity _ _ _ rightMean_rejected_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℂ).re ≠ (1 : ℂ).re
    norm_num

def rightMeanAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharedPhaseLaw_real_right_mean) (Realization realPart) Unit Unit where
  unitName := Lean.Name.str ``sharedPhaseLaw_real_right_mean "__information_unit"
  realizationName := ``rightMeanFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rightMeanArena⟩
  objectArena := .source ⟨rightMeanArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rightMeanArena ⟨rightMeanFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realPart (fun _ _ z => z.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev crossMeanArena : Arena where
  signature := realPart
  Law R := ∀ {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (_hne : h ≠ k)
      (sa sb : Bool) (i j : Fin h) (a b : Fin k),
    (∫ z, (phasePair sa i j z.1).re * (phasePair sb a b z.2).re ∂sharedPhaseLaw hh hk) =
      (phasePairTarget sa i j).re * R.readout () () (phasePairTarget sb a b)

private theorem crossMean_rejected_fails : ¬ crossMeanArena.Law rejected := by
  intro bad
  have badEq := bad (h := 1) (k := 2) (by decide) (by decide) (by decide) false false 0 0 0 0
  have actualEq := sharedPhaseLaw_real_pair_mul (h := 1) (k := 2) (by decide) (by decide) (by decide) false false 0 0 0 0
  change _ = (phasePairTarget false (0 : Fin 1) 0).re * 0 at badEq
  rw [badEq] at actualEq
  norm_num [phasePairTarget] at actualEq

def crossMeanFamily : Registration crossMeanArena (type_of% @sharedPhaseLaw_real_pair_mul) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharedPhaseLaw_real_pair_mul, rejected, crossMean_rejected_fails⟩
  sensitivity := sensitivity _ _ _ crossMean_rejected_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℂ).re ≠ (1 : ℂ).re
    norm_num

def crossMeanAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharedPhaseLaw_real_pair_mul) (Realization realPart) Unit Unit where
  unitName := Lean.Name.str ``sharedPhaseLaw_real_pair_mul "__information_unit"
  realizationName := ``crossMeanFamily
  realizationSource := none
  generated := false
  arena := .source ⟨crossMeanArena⟩
  objectArena := .source ⟨crossMeanArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source crossMeanArena ⟨crossMeanFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realPart (fun _ _ z => z.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
                "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev measureSupport : Signature :=
  signature (Σ _ : ℕ, ℕ) (fun d => Measure (SharedPhaseTarget d.1 d.2))
    (fun d => Set (SharedPhaseTarget d.1 d.2))

private def supportActual : Realization measureSupport :=
  realize measureSupport (fun _ _ μ => μ.support) (fun e => nomatch e)

private def supportRejected : Realization measureSupport :=
  realize measureSupport (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev supportArena : Arena where
  signature := measureSupport
  Law R := ∀ {h k : ℕ} (hh : 0 < h) (hk : 0 < k),
    R.readout () ⟨h, k⟩ (sharedPhaseLaw hh hk) = sharedProductSet h k

private theorem one_mem_sharedProductSet (h k : ℕ) :
    (1 : SharedPhaseTarget h k) ∈ sharedProductSet h k := by
  simp [sharedProductSet]

private theorem support_rejected_fails : ¬ supportArena.Law supportRejected := by
  intro h
  have he : (∅ : Set (SharedPhaseTarget 1 1)) = sharedProductSet 1 1 :=
    h (h := 1) (k := 1) (by decide) (by decide)
  have he' := one_mem_sharedProductSet 1 1
  rw [← he] at he'
  exact he'

def supportFamily : Registration supportArena (type_of% @sharedPhaseLaw_support) where
  actual := supportActual
  bridge := Iff.rfl
  variation := ⟨@sharedPhaseLaw_support, supportRejected, support_rejected_fails⟩
  sensitivity := sensitivity _ _ _ support_rejected_fails
  dependence := by
    intro _
    refine ⟨⟨1, 1⟩, 0, sharedPhaseLaw (by decide) (by decide), ?_⟩
    change (0 : Measure (SharedPhaseTarget 1 1)).support ≠
      (sharedPhaseLaw (h := 1) (k := 1) (by decide) (by decide)).support
    rw [Measure.support_zero, sharedPhaseLaw_support]
    intro he
    have he' := one_mem_sharedProductSet 1 1
    rw [← he] at he'
    exact he'

def supportAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharedPhaseLaw_support) (Realization measureSupport) Unit Unit where
  unitName := Lean.Name.str ``sharedPhaseLaw_support "__information_unit"
  realizationName := ``supportFamily
  realizationSource := none
  generated := false
  arena := .source ⟨supportArena⟩
  objectArena := .source ⟨supportArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source supportArena ⟨supportFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize measureSupport (fun _ _ μ => μ.support) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u v

set_option linter.checkUnivs false in
private abbrev imageSignature : Signature.{max (u + 1) (v + 1), max u v, 0, max u v, 0} where
  Params := Σ _ : Type u, Type v
  State d := d.1 → d.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ d := Set d.1 → Set d.2
  Anchor := Empty
  finiteAnchor := inferInstance

private def imageActual : Realization imageSignature.{u, v} :=
  realize imageSignature (fun _ _ f => Set.image f) (fun e => nomatch e)

private def imageRejected : Realization imageSignature.{u, v} :=
  realize imageSignature (fun _ _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev imageArena : Arena where
  signature := imageSignature.{u, v}
  Law R := ∀ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) {f : X → Y}, Continuous f →
    (μ.map f).support = R.readout () ⟨X, Y⟩ f μ.support

private theorem image_rejected_fails : ¬ imageArena.{u, v}.Law imageRejected.{u, v} := by
  intro h
  let x : ULift.{u} Unit := ⟨()⟩
  let y : ULift.{v} Unit := ⟨()⟩
  let : MeasurableSpace (ULift.{u} Unit) := borel _
  let : BorelSpace (ULift.{u} Unit) := ⟨rfl⟩
  let : MeasurableSpace (ULift.{v} Unit) := borel _
  let : BorelSpace (ULift.{v} Unit) := ⟨rfl⟩
  have he : ((Measure.dirac x).map (fun _ => y)).support = ∅ :=
    h (Y := ULift.{v} Unit) (Measure.dirac x) (f := fun _ => y) continuous_const
  rw [Measure.support_eq_empty_iff] at he
  have hu := congrArg (fun μ : Measure (ULift.{v} Unit) => μ univ) he
  rw [Measure.map_apply measurable_const MeasurableSet.univ] at hu
  simp at hu

def imageFamily : Registration imageArena.{u, v} (type_of% @support_map_of_compact.{u, v}) where
  actual := imageActual
  bridge := Iff.rfl
  variation := ⟨@support_map_of_compact.{u, v}, imageRejected, image_rejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨imageRejected, ?_, ?_, image_rejected_fails⟩
      · intro other h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro _
    let x : ULift.{u} Unit := ⟨()⟩
    let y₀ : ULift.{v} Bool := ⟨false⟩
    let y₁ : ULift.{v} Bool := ⟨true⟩
    refine ⟨⟨ULift.{u} Unit, ULift.{v} Bool⟩, fun _ => y₀, fun _ => y₁, ?_⟩
    intro he
    have h := congrFun he ({x} : Set (ULift.{u} Unit))
    change (fun _ : ULift.{u} Unit => y₀) '' {x} = (fun _ : ULift.{u} Unit => y₁) '' {x} at h
    simp [y₀, y₁] at h

def imageAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@support_map_of_compact.{u, v}) (Realization imageSignature.{u, v}) Unit Unit where
  unitName := Lean.Name.str ``support_map_of_compact "__information_unit"
  realizationName := ``imageFamily
  realizationSource := none
  generated := false
  arena := .source ⟨imageArena.{u, v}⟩
  objectArena := .source ⟨imageArena.{u, v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source imageArena.{u, v} ⟨imageFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize imageSignature.{u, v} (fun _ _ f => Set.image f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.SharedProductPhaseLaw
