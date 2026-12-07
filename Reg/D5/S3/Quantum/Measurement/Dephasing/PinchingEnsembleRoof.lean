import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Dephasing.PinchingEnsembleRoof

open scoped BigOperators

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.PinchingEnsembleRoof

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Dephasing.PinchingEnsembleRoof

universe uE uF uI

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
  realize signature (fun _ _ bound => bound) (fun a => nomatch a)

def zeroUpperBound : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law q :=
    ∀ {E : Type uE} {F : Type uF}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (A : E →ₗ[ℝ] F) (b : F) (r : E) (lo hi : ℝ),
      (∀ y, lo * ‖y‖ ^ 2 ≤ ‖A y‖ ^ 2) →
      (∀ y, ‖A y‖ ^ 2 ≤ hi * ‖y‖ ^ 2) →
      (∀ {κ : Type uI} [Fintype κ] (w : κ → ℝ) (u : κ → E),
        (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, ‖u i‖ = 1) → (∑ i, w i • u i = r) →
        (‖A r + b‖ ^ 2 + lo * (1 - ‖r‖ ^ 2) ≤ ∑ i, w i * ‖A (u i) + b‖ ^ 2) ∧
        ((∑ i, w i * ‖A (u i) + b‖ ^ 2) ≤
          ‖A r + b‖ ^ 2 + q.readout () () hi * (1 - ‖r‖ ^ 2))) ∧
      (‖r‖ < 1 → ∀ n : E, ‖n‖ = 1 →
        ∃ u v : E, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          w • u + (1 - w) • v = r ∧
          w * ‖A u + b‖ ^ 2 + (1 - w) * ‖A v + b‖ ^ 2 =
            ‖A r + b‖ ^ 2 + (1 - ‖r‖ ^ 2) * ‖A n‖ ^ 2)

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

private theorem sum_liftBool {M : Type*} [AddCommMonoid M] (f : ULift.{uI} Bool → M) :
    (∑ j, f j) = f ⟨false⟩ + f ⟨true⟩ := by
  rw [Fintype.sum_equiv (Equiv.ulift : ULift.{uI} Bool ≃ Bool)
    f (fun b => f ⟨b⟩) (fun _ => rfl)]
  simpa only [add_comm] using Fintype.sum_bool (fun b : Bool => f ⟨b⟩)

private theorem zeroUpperBound_fails : ¬ arena.{uE, uF, uI}.Law zeroUpperBound := by
  intro enforce
  let w : ULift.{uI} Bool → ℝ := fun _ => 1 / 2
  let u : ULift.{uI} Bool → ULift.{uE} ℝ := fun i => ⟨if i.down then 1 else -1⟩
  have h := (enforce (liftIdentity.{uE, uF}) 0 0 1 1
    (by intro y; change 1 * ‖y.down‖ ^ 2 ≤ ‖y.down‖ ^ 2; simp)
    (by intro y; change ‖y.down‖ ^ 2 ≤ 1 * ‖y.down‖ ^ 2; simp)).1 w u
    (by intro i; norm_num [w])
    (by rw [sum_liftBool]; norm_num [w])
    (by rintro ⟨i⟩; cases i <;> norm_num [u])
    (by rw [sum_liftBool]; apply ULift.down_injective; change (1 / 2 : ℝ) * (-1) + 1 / 2 * 1 = 0; norm_num)
  have impossible := h.2
  rw [sum_liftBool] at impossible
  change (1 / 2 : ℝ) * ‖(-1 : ℝ) + 0‖ ^ 2 + 1 / 2 * ‖(1 : ℝ) + 0‖ ^ 2 ≤
    ‖(0 : ℝ) + 0‖ ^ 2 + 0 * (1 - ‖(0 : ℝ)‖ ^ 2) at impossible
  norm_num at impossible

def family : Registration arena.{uE, uF, uI} (arena.{uE, uF, uI}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classification.{uE, uF, uI}, zeroUpperBound, zeroUpperBound_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨zeroUpperBound, fun other h => (h (Subsingleton.elim other role)).elim, rfl,
        zeroUpperBound_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) ≠ 1
    norm_num

def upperBoundRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@classification.{uE, uF, uI}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.PinchingEnsembleRoof.classification.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.PinchingEnsembleRoof.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{uE, uF, uI}⟩
  objectArena := .source ⟨arena.{uE, uF, uI}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{uE, uF, uI} ⟨family.{uE, uF, uI}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ bound => bound) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.PinchingEnsembleRoof
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.PinchingEnsembleRoof
