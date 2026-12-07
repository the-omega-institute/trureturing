import D5.S3.Geometry.Lorentz.EqualRadiusTensorShell
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.EqualRadiusTensorShell
open LeanInformationAudit Matrix Unitary

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.EqualRadiusTensorShell

noncomputable section

private abbrev Species := Matrix (Fin 2) (Fin 2) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Species (fun _ => unitary Species) (fun _ => Species)

private def actual : Realization signature :=
  realize signature (fun _ C U => mixedGradient C U) (fun a => nomatch a)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private def shellLaw (R : Realization signature) : Prop :=
  ∀ (M C : Species) (r : ℝ) (_hr : 0 < r)
    (_hM : M.PosDef) (_hC : C.PosDef) (_hC_upper : (1 - C).PosSemidef)
    (_hM_upper : ((r ^ 2) • 1 - M).PosSemidef)
    (_hMC : ¬ Commute M C),
    let A := M + (r ^ 2) • C
    ∃ (U : unitary Species) (heavy light : Fin 2) (eH eL x z : ℝ),
      heavy ≠ light ∧
      A *ᵥ Matrix.col U.val heavy = eH ^ 2 • Matrix.col U.val heavy ∧
      A *ᵥ Matrix.col U.val light = eL ^ 2 • Matrix.col U.val light ∧
      0 < eL ∧ eL < eH ∧ 0 < x ∧ 0 < z ∧ x ^ 2 + z ^ 2 = r ^ 2 ∧
      2 * z = eH - eL ∧
      (![x, 0, z] : Fin 3 → ℝ) - ![x, 0, -z] = ![0, 0, eH - eL] ∧
      x ^ 2 * (R.readout () C U) heavy light ≠ 0

private abbrev arena : Arena := ⟨signature, shellLaw⟩

-- M = [[2, 1], [1, 2]], C = diag(1/2, 1/4), r = 2.
private def testMass : Species := 1 + vecMulVec ![1, 1] ![1, 1]

private def testGradient : Species := diagonal ![1 / 2, 1 / 4]

private theorem testMassPos : testMass.PosDef := by
  simpa only [testMass, star_trivial] using
    (PosDef.one : (1 : Species).PosDef).add_posSemidef
      (posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ))

private theorem testGradientPos : testGradient.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

private theorem testGradientUpper : (1 - testGradient).PosSemidef := by
  have h : 1 - testGradient = diagonal (![1 / 2, 3 / 4] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [testGradient, one_apply, diagonal_apply]
  rw [h]
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

private theorem testMassUpper : (((2 : ℝ) ^ 2) • 1 - testMass).PosSemidef := by
  have h : ((2 : ℝ) ^ 2) • 1 - testMass = (1 : Species) + vecMulVec ![1, -1] ![1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [testMass, one_apply, vecMulVec_apply]
  rw [h]
  simpa only [star_trivial] using
    (PosDef.one : (1 : Species).PosDef).posSemidef.add
      (posSemidef_vecMulVec_self_star (![1, -1] : Fin 2 → ℝ))

private theorem testNoncommuting : ¬ Commute testMass testGradient := by
  intro h
  have h01 := congrArg (fun A : Species => A 0 1) h.eq
  norm_num [testMass, testGradient, mul_diagonal, diagonal_mul, one_apply, vecMulVec_apply] at h01

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨U, heavy, light, eH, eL, x, z, _, _, _, _, _, _, _, _, _, _, hproduct⟩ :=
    h testMass testGradient 2 (by norm_num)
      testMassPos testGradientPos testGradientUpper testMassUpper testNoncommuting
  apply hproduct
  change x ^ 2 * (0 : ℝ) = 0
  exact mul_zero _

private def swapMatrix : Species := fun i j => (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ) i j

private def swap : unitary Species := ⟨swapMatrix, by
  rw [Unitary.mem_iff]
  constructor <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [swapMatrix, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨testGradient, 1, swap, ?_⟩
  change mixedGradient testGradient 1 ≠ mixedGradient testGradient swap
  intro h
  have h00 := congrArg (fun A : Species => A 0 0) h
  norm_num [mixedGradient, testGradient, swap, swapMatrix, Matrix.conjTranspose_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal_apply] at h00

def source : Registration arena (type_of% @equal_radius_tensor_shell) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨equal_radius_tensor_shell, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@equal_radius_tensor_shell) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.EqualRadiusTensorShell.equal_radius_tensor_shell.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.EqualRadiusTensorShell.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ C U => mixedGradient C U) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.EqualRadiusTensorShell
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "fn", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.EqualRadiusTensorShell
