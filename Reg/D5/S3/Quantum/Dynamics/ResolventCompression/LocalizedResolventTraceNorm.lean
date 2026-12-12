import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Dynamics.ResolventCompression.LocalizedResolventTraceNorm
import D5.S3.Quantum.Analysis.TraceClass.Banach
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The cubic factor depends on the shift through an exact source-bound readout. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Dynamics.ResolventCompression.LocalizedResolventTraceNorm

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.Dynamics.ResolventCompression.LocalizedResolventTraceNorm
open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

universe h

abbrev shiftSignature : DependentFamily.Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization shiftSignature :=
  DependentFamily.realize shiftSignature (fun _ _ t => t) (fun a => nomatch a)

def erased : DependentFamily.Realization shiftSignature :=
  DependentFamily.realize shiftSignature (fun _ _ _ => -1) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := shiftSignature
  Law := fun realization =>
    ∀ {H : Type h} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (K P W : H →L[ℂ] H) (t : ℝ),
      K.IsPositive → IsSelfAdjoint P → P * P = P → W = P * W * P → 0 < t →
      let J := (K * W - W * K) * P
      ∀ hJ : IsTraceClass J,
        let R := Ring.inverse (K + (t : ℂ) • 1)
        let S := Ring.inverse (P * K * P + (t : ℂ) • 1)
        let D := P * (R - S) * P
        D * W = (S * P - P * R) * J * S ∧
          ∃ hDW : IsTraceClass (D * W),
            traceNorm (D * W) hDW ≤
              ‖P * K * (1 - P)‖ * (realization.readout () () t ^ 3)⁻¹ * traceNorm J hJ

abbrev sourceScope := type_of% (@localized_resolvent_trace_norm.{h})

theorem source_bridge : sourceScope.{h} ↔ arena.{h}.Law actual := Iff.rfl

/-- The crossing and projected commutator are both nonzero for a coupled pair of
orthonormal vectors. Erasing the shift in the cubic factor makes the bound negative. -/
private theorem erased_fails : ¬ arena.{h}.Law erased := by
  intro law
  let H := EuclideanSpace ℂ (ULift.{h} (Fin 2))
  let i : ULift.{h} (Fin 2) := ⟨0⟩
  let j : ULift.{h} (Fin 2) := ⟨1⟩
  let x : H := EuclideanSpace.single i 1
  let y : H := EuclideanSpace.single j 1
  have hij : i ≠ j := fun e => (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down e)
  have ho := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := ULift.{h} (Fin 2))
  rw [orthonormal_iff_ite] at ho
  have hxx : ⟪x, x⟫_ℂ = 1 := (ho i i).trans (ite_eq_left rfl)
  have hyy : ⟪y, y⟫_ℂ = 1 := (ho j j).trans (ite_eq_left rfl)
  have hxy : ⟪x, y⟫_ℂ = 0 := (ho i j).trans (ite_eq_right hij)
  have hyx : ⟪y, x⟫_ℂ = 0 := (ho j i).trans (ite_eq_right hij.symm)
  have hx : x ≠ 0 := by
    intro e
    rw [e, inner_zero_left] at hxx
    exact zero_ne_one hxx
  have hy : y ≠ 0 := by
    intro e
    rw [e, inner_zero_left] at hyy
    exact zero_ne_one hyy
  let K := rankOne ℂ (x + y) (x + y)
  let P := rankOne ℂ x x
  have hK : K.IsPositive := isPositive_rankOne_self _
  have hP : IsSelfAdjoint P :=
    (isPositive_rankOne_self (𝕜 := ℂ) x).isSelfAdjoint
  have hPP : P * P = P := by
    simp only [P, ContinuousLinearMap.mul_def, rankOne_comp_rankOne, hxx, one_smul]
  have hPx : P x = x := by simp only [P, rankOne_apply, hxx, one_smul]
  have hPy : P y = 0 := by simp only [P, rankOne_apply, hxy, zero_smul]
  have hKx : K x = x + y := by
    simp only [K, rankOne_apply, inner_add_left, hxx, hyx, add_zero, one_smul]
  have hKy : K y = x + y := by
    simp only [K, rankOne_apply, inner_add_left, hxy, hyy, zero_add, one_smul]
  let J := (K * P - P * K) * P
  have hJ : IsTraceClass J := isTraceClass_of_finiteDimensional _
  have hJx : J x = y := by
    simp [J, hPx, hKx, hPy]
  have hCy : (P * K * (1 - P)) y = x := by
    simp [hPy, hKy, hPx]
  have hJpos : 0 < traceNorm J hJ := by
    apply lt_of_lt_of_le _ (opNorm_le_traceNorm hJ)
    exact norm_pos_iff.mpr fun eq => hy (hJx.symm.trans (by simp [eq]))
  have hCpos : 0 < ‖P * K * (1 - P)‖ :=
    norm_pos_iff.mpr fun eq => hx (hCy.symm.trans (by simp [eq]))
  obtain ⟨_, hDW, hbad⟩ := @law H _ _ _ K P P 1 hK hP hPP
    (by simp only [hPP]) zero_lt_one hJ
  have hnegative :
      ‖P * K * (1 - P)‖ * (erased.readout () () 1 ^ 3)⁻¹ * traceNorm J hJ < 0 := by
    apply mul_neg_of_neg_of_pos _ hJpos
    apply mul_neg_of_pos_of_neg hCpos
    norm_num [erased, DependentFamily.realize]
  exact (not_lt_of_ge ((traceNorm_nonneg _ hDW).trans hbad)) hnegative

def family : DependentFamily.Registration arena.{h} sourceScope.{h} where
  actual := actual
  bridge := source_bridge
  variation := ⟨localized_resolvent_trace_norm, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro a
      exact nomatch a
  dependence := fun _ => ⟨(), (0 : ℝ), (1 : ℝ), zero_ne_one⟩

set_option linter.style.longLine false in
def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@localized_resolvent_trace_norm.{h})
      (DependentFamily.Realization shiftSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.ResolventCompression.LocalizedResolventTraceNorm.localized_resolvent_trace_norm.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.ResolventCompression.LocalizedResolventTraceNorm.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize shiftSignature (fun _ _ t => t) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.ResolventCompression.LocalizedResolventTraceNorm
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "fn", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Dynamics.ResolventCompression.LocalizedResolventTraceNorm
