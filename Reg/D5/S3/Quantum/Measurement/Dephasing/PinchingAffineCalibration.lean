import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration

noncomputable section

open scoped BigOperators

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration

universe uE uF

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ upper => upper) (fun a => nomatch a)

def zeroUpper : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law q :=
    ∀ {E : Type uE} {F : Type uF}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (A : E →ₗ[ℝ] F) (lo hi : ℝ),
      (∀ u : E, ‖u‖ = 1 → lo ≤ ‖A u‖ ^ 2) →
      (∀ u : E, ‖u‖ = 1 → ‖A u‖ ^ 2 ≤ hi) →
      (∃ u : E, ‖u‖ = 1 ∧ ‖A u‖ ^ 2 = lo) →
      (∃ u : E, ‖u‖ = 1 ∧ ‖A u‖ ^ 2 = hi) →
      (∀ u : E, ‖u‖ = 1 → |‖A u‖ ^ 2 - (lo + hi) / 2| ≤ (q.readout () () hi - lo) / 2) ∧
      (∀ (a : ℝ) (L : E →ₗ[ℝ] ℝ) (e : ℝ),
        (∀ u : E, ‖u‖ = 1 → |‖A u‖ ^ 2 - (a + L u)| ≤ e) →
          (hi - lo) / 2 ≤ e ∧ (e = (hi - lo) / 2 → a = (lo + hi) / 2 ∧ L = 0))

private local instance : InnerProductSpace ℝ (ULift.{uE} ℝ) where
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y a := InnerProductSpace.smul_left x.down y.down a

private def liftIdentity : ULift.{uE} ℝ →ₗ[ℝ] ULift.{uF} ℝ where
  toFun x := ⟨x.down⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem zeroUpper_fails : ¬ arena.{uE, uF}.Law zeroUpper := by
  intro enforce
  let u : ULift.{uE} ℝ := ⟨1⟩
  have hu : ‖u‖ = 1 := by change ‖(1 : ℝ)‖ = 1; norm_num
  have hA (v : ULift.{uE} ℝ) (hv : ‖v‖ = 1) : ‖liftIdentity.{uE, uF} v‖ ^ 2 = 1 := by
    change ‖v.down‖ = 1 at hv
    change ‖v.down‖ ^ 2 = 1
    simp [hv]
  have witness := (enforce (liftIdentity.{uE, uF}) 1 1
    (fun v hv => (hA v hv).ge) (fun v hv => (hA v hv).le)
    ⟨u, hu, hA u hu⟩ ⟨u, hu, hA u hu⟩).1 u hu
  change |‖liftIdentity.{uE, uF} u‖ ^ 2 - (1 + 1) / 2| ≤ (0 - 1) / 2 at witness
  rw [hA u hu] at witness
  norm_num at witness

def family : Registration arena.{uE, uF} (arena.{uE, uF}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classification.{uE, uF}, zeroUpper, zeroUpper_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨zeroUpper, fun other h => (h (Subsingleton.elim other role)).elim, rfl,
        zeroUpper_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) ≠ 1
    norm_num

def upperRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@classification.{uE, uF}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration.classification.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{uE, uF}⟩
  objectArena := .source ⟨arena.{uE, uF}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{uE, uF} ⟨family.{uE, uF}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ upper => upper) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "body", "body", "arg", "fn", "arg",
        "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def negativeCenter : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun a => nomatch a)

abbrev effectArena : Arena where
  signature := signature
  Law q :=
    ∀ (d : ℕ), d ≤ 8 → ∀ p m : Fin d → ℝ,
      (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ m i) → (∑ i, p i = 1) → (∑ i, m i = 1) →
      (∀ i, p i + m i ≤ 1) →
      ∀ (lambda c : ℝ), lambda = (∑ i, (p i - m i) ^ 2) / 4 →
      lambda / 2 ≤ c → c ≤ (lambda + ∑ i, p i * m i) / 2 →
      0 ≤ 1 - (∑ i, p i ^ 2) + lambda - c ∧
        1 - (∑ i, p i ^ 2) + lambda - q.readout () () c ≤ 1

private theorem negativeCenter_fails : ¬ effectArena.Law negativeCenter := by
  intro enforce
  let p : Fin 2 → ℝ := fun _ => 1 / 2
  have impossible := (enforce 2 (by norm_num) p p
    (by intro i; norm_num [p])
    (by intro i; norm_num [p])
    (by norm_num [p, Fin.sum_univ_two])
    (by norm_num [p, Fin.sum_univ_two])
    (by intro i; norm_num [p]) 0 0
    (by norm_num [p, Fin.sum_univ_two])
    (by norm_num)
    (by norm_num [p, Fin.sum_univ_two])).2
  change 1 - (∑ i, p i ^ 2) + (0 : ℝ) - (-1) ≤ 1 at impossible
  norm_num [p, Fin.sum_univ_two] at impossible

def effectFamily : Registration effectArena (effectArena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨eight_slot_effect, negativeCenter, negativeCenter_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨negativeCenter, fun other h => (h (Subsingleton.elim other role)).elim, rfl,
        negativeCenter_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) ≠ 1
    norm_num

def effectRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      eight_slot_effect (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration.eight_slot_effect.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration.effectFamily
  realizationSource := none
  generated := false
  arena := .source ⟨effectArena⟩
  objectArena := .source ⟨effectArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source effectArena ⟨effectFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ center => center) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.PinchingAffineCalibration
