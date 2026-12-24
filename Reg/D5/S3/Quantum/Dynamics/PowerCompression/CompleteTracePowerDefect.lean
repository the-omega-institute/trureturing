import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Dynamics.PowerCompression.CompleteTracePowerDefect
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The binomial coefficient in the trace-norm bound for compressed powers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Dynamics.PowerCompression.CompleteTracePowerDefect

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.Dynamics.PowerCompression.CompleteTracePowerDefect
open ContinuousLinearMap HilbertSchmidt InnerProductSpace
open scoped InnerProductSpace

universe h

abbrev coefficientSignature : DependentFamily.Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization coefficientSignature :=
  DependentFamily.realize coefficientSignature (fun _ _ k => (k : ℝ)) (fun a => nomatch a)

def erased : DependentFamily.Realization coefficientSignature :=
  DependentFamily.realize coefficientSignature (fun _ _ _ => -1) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := coefficientSignature
  Law realization :=
    ∀ {H : Type h} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (P S : H →L[ℂ] H), IsStarProjection P → IsSelfAdjoint S → ‖S‖ ≤ 1 →
      ∀ {w : Set H} (b : HilbertBasis w ℂ H),
      IsHilbertSchmidt ((1 - P) * S * P) → ∀ n : ℕ,
      let D := P * S ^ n * P - (P * S * P) ^ n * P
      ∃ hD : IsTraceClass D, traceNorm D hD ≤
        realization.readout () () (n.choose 2) * ∑' i : w, ‖((1 - P) * S * P) (b i)‖ ^ 2

abbrev sourceScope := type_of% (@compressed_power_defect_traceNorm_le.{h})

theorem source_bridge : sourceScope.{h} ↔ arena.{h}.Law actual := Iff.rfl

/-- A coordinate swap gives a strictly positive crossing square sum. -/
private theorem erased_fails : ¬ arena.{h}.Law erased := by
  classical
  intro law
  let H := EuclideanSpace ℂ (ULift.{h} (Fin 2))
  let e := EuclideanSpace.basisFun (ULift.{h} (Fin 2)) ℂ
  let i : ULift.{h} (Fin 2) := ⟨0⟩
  let j : ULift.{h} (Fin 2) := ⟨1⟩
  have hij : i ≠ j := by
    intro eq
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down eq)
  let x : H := e i
  let y : H := e j
  let P : H →L[ℂ] H := rankOne ℂ x x
  let swap := e.equiv e (Equiv.swap i j)
  let S : H →L[ℂ] H := swap
  have hx : ‖x‖ = 1 := e.orthonormal.norm_eq_one i
  have hy : ‖y‖ = 1 := e.orthonormal.norm_eq_one j
  have hP : IsStarProjection P := isStarProjection_rankOne_self hx
  have hS : IsSelfAdjoint S := by
    change (S.adjoint = S)
    rw [show S = (swap : H →L[ℂ] H) from rfl, swap.adjoint_eq_symm]
    simp [swap]
  have hS_norm : ‖S‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖swap v‖ ≤ 1 * ‖v‖
    rw [swap.norm_map, one_mul]
  have hPx : P x = x := by
    simp [P, rankOne_apply, inner_self_eq_norm_sq_to_K, hx]
  have hPy : P y = 0 := by
    have hxy : ⟪x, y⟫_ℂ = 0 := e.orthonormal.inner_eq_zero hij
    simp [P, rankOne_apply, hxy]
  have hSx : S x = y := by
    change swap (e i) = e j
    simp [swap]
  let C := (1 - P) * S * P
  have hCx : C x = y := by
    simp only [C, mul_def, comp_apply, hPx, hSx, sub_apply, one_apply_eq_self, hPy, sub_zero]
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  let : Finite w := b.orthonormal.linearIndependent.finite
  have hsum : Summable (fun a : w => ‖C (b a)‖ ^ 2) := Summable.of_finite
  have hC : IsHilbertSchmidt C := ⟨w, b, hsum⟩
  have hcolumn : ∃ a : w, C (b a) ≠ 0 := by
    by_contra! hz
    have hzsum := (b.hasSum_repr x).mapL C
    have hz' : HasSum (fun _ : w => (0 : H)) (C x) := by
      simpa only [map_smul, hz, smul_zero] using hzsum
    have hyzero : y = 0 := hCx.symm.trans (hz'.unique hasSum_zero)
    simp [hyzero] at hy
  obtain ⟨a, ha⟩ := hcolumn
  have hpositive : 0 < ∑' k : w, ‖C (b k)‖ ^ 2 :=
    (sq_pos_of_pos (norm_pos_iff.mpr ha)).trans_le
      (hsum.le_tsum a (fun k _ => sq_nonneg ‖C (b k)‖))
  obtain ⟨hD, hbound⟩ := law P S hP hS hS_norm b hC 0
  change traceNorm _ hD ≤ (-1 : ℝ) * ∑' k : w, ‖C (b k)‖ ^ 2 at hbound
  exact (not_lt_of_ge ((traceNorm_nonneg _ hD).trans hbound))
    (mul_neg_of_neg_of_pos (by norm_num) hpositive)

def family : DependentFamily.Registration arena.{h} sourceScope.{h} where
  actual := actual
  bridge := source_bridge
  variation := ⟨compressed_power_defect_traceNorm_le, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hji
      exact (hji (Subsingleton.elim j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, DependentFamily.realize]

set_option linter.style.longLine false in
def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@compressed_power_defect_traceNorm_le.{h})
      (DependentFamily.Realization coefficientSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PowerCompression.CompleteTracePowerDefect.compressed_power_defect_traceNorm_le.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PowerCompression.CompleteTracePowerDefect.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize coefficientSignature (fun _ _ k => (k : ℝ))
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PowerCompression.CompleteTracePowerDefect
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Dynamics.PowerCompression.CompleteTracePowerDefect
