import D5.S3.Geometry.Projective.CevaCrossRatio
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Registration of the affine Ceva coefficient in the projective cross-ratio law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Projective.CevaCrossRatio

open _root_.CevaCrossRatio
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

noncomputable section

local notation "snocReal" => (Fin.snoc (α := fun _ => ℝ))

private abbrev Parameters := Σ m : ℕ, Σ d : ℕ, Fin (m + 3) → Fin (d + 1) → ℝ

private abbrev Frames (a : Parameters) :=
  Fin (a.1 + 3) → Fin a.2.1 → Fin (a.2.1 + 1) → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Parameters Frames (fun _ => ℝ)

private abbrev coefficient (a : Parameters) (q : Frames a) : ℝ :=
  cevaCoefficient (fun i => snocReal (a.2.2 i) 1) (fun i j => snocReal (q i j) 1)

private def actual : Realization signature :=
  realize signature (fun _ a q => coefficient a q) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.unusedVariables false in
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m d : ℕ}
      (_hd : 1 ≤ d)
      (p : Fin (m + 3) → Fin (d + 1) → ℝ)
      (q : Fin (m + 3) → Fin d → Fin (d + 1) → ℝ)
      (hnum : ∀ i : Fin (m + 3),
        bracket (snocReal (p i) 1) (snocReal (p (finRotate (m + 3) i)) 1)
          (fun j : Fin d => snocReal (q (finRotate (m + 3) i) j) 1) ≠ 0)
      (hden : ∀ i : Fin (m + 3),
        bracket (snocReal (p i) 1) (snocReal (p (finRotate (m + 3) i)) 1)
          (fun j : Fin d => snocReal (q i j) 1) ≠ 0),
      let P : Fin (m + 3) → Fin (d + 2) → ℝ := fun i => snocReal (p i) 1
      let Q : Fin (m + 3) → Fin d → Fin (d + 2) → ℝ := fun i j => snocReal (q i j) 1
      let hInfinity : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last (d + 1))
      (R.readout () ⟨m, d, p⟩ q =
        ∏ i ∈ crossRatioVertices P Q hInfinity, vertexFactor P Q hInfinity i) ∧
        ∀ (h : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ), (∀ i, h (P i) ≠ 0) →
          (∏ i ∈ crossRatioVertices P Q h, vertexFactor P Q h i) =
            (∏ i ∈ crossRatioVertices P Q hInfinity, vertexFactor P Q hInfinity i) ∧
          (∀ i : Fin (m + 3),
            Function.Surjective (pencilMap h (frameCovector (P i) (Q i))) ∧
            (vertexFactor P Q h i = 1 ↔ i ∉ crossRatioVertices P Q h) ∧
            let r := reflectedPredecessor P Q h i
            let s := projectedSuccessor P Q h i
            ∃ (ho : (lineZero : ℝ × ℝ) ≠ 0) (hinfinity : (lineInfinity : ℝ × ℝ) ≠ 0)
                (hr : r ≠ 0) (hs : s ≠ 0),
              let O := Projectivization.mk ℝ lineZero ho
              let I := Projectivization.mk ℝ lineInfinity hinfinity
              let R := Projectivization.mk ℝ r hr
              let S := Projectivization.mk ℝ s hs
              vertexFactor P Q h i = projectiveCrossRatio O I R S ∧
                (i ∈ crossRatioVertices P Q h ↔
                  O ≠ I ∧ O ≠ R ∧ O ≠ S ∧ I ≠ R ∧ I ≠ S ∧ R ≠ S)) ∧
          ∀ (A : (Fin (d + 2) → ℝ) ≃ₗ[ℝ] (Fin (d + 2) → ℝ)) (i : Fin (m + 3)),
            let P' := A ∘ P
            let Q' := fun j => A ∘ Q j
            let h' := h.comp A.symm.toLinearMap
            (vertexFactor P' Q' h' i = vertexFactor P Q h i) ∧
              (i ∈ crossRatioVertices P' Q' h' ↔ i ∈ crossRatioVertices P Q h)

private abbrev triangle : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]

private abbrev frames (t : ℝ) : Fin 3 → Fin 1 → Fin 2 → ℝ :=
  fun i _ => (![![1, t], ![2, 1], ![3, 1]] : Fin 3 → Fin 2 → ℝ) i

private theorem bracket_lifts (a b c : Fin 2 → ℝ) :
    bracket (snocReal a 1) (snocReal b 1) (fun _ : Fin 1 => snocReal c 1) =
      a 0 * (b 1 - c 1) + b 0 * (c 1 - a 1) + c 0 * (a 1 - b 1) := by
  let cols := Matrix.vecCons (snocReal a 1)
    (Matrix.vecCons (snocReal b 1) (fun _ : Fin 1 => snocReal c 1))
  let basis := Pi.basisFun ℝ (Fin 3)
  have hmatrix : basis.toMatrix cols = !![a 0, b 0, c 0; a 1, b 1, c 1; 1, 1, 1] := by
    refine Matrix.ext fun i j => ?_
    change basis.repr (cols j) i = _
    rw [Pi.basisFun_repr] <;> fin_cases i <;> fin_cases j <;> rfl
  change basis.det cols = _
  rw [basis.det_apply, hmatrix, Matrix.det_fin_three]
  simp <;> ring

private theorem rotate_zero : finRotate 3 0 = 1 :=
  finRotate_apply (0 : Fin 3)

private theorem rotate_one : finRotate 3 1 = 2 :=
  finRotate_apply (1 : Fin 3)

private theorem rotate_two : finRotate 3 2 = 0 :=
  finRotate_apply (2 : Fin 3)

private theorem triangle_bracket (i : Fin 3) (z : Fin 2 → ℝ) :
    bracket (snocReal (triangle i) 1) (snocReal (triangle (finRotate 3 i)) 1)
      (fun _ : Fin 1 => snocReal z 1) = (![z 1, 1 - z 0 - z 1, z 0] : Fin 3 → ℝ) i := by
  rw [bracket_lifts]
  fin_cases i <;> norm_num [triangle, rotate_zero, rotate_one, rotate_two] <;> ring

private theorem numerator_bracket (t : ℝ) (i : Fin 3) :
    bracket (snocReal (triangle i) 1) (snocReal (triangle (finRotate 3 i)) 1)
      (fun j : Fin 1 => snocReal (frames t (finRotate 3 i) j) 1) =
        (![1, -3, 1] : Fin 3 → ℝ) i := by
  change bracket (snocReal (triangle i) 1) (snocReal (triangle (finRotate 3 i)) 1)
    (fun _ : Fin 1 => snocReal (frames t (finRotate 3 i) 0) 1) = _
  rw [triangle_bracket]
  fin_cases i <;> norm_num [frames, rotate_zero, rotate_one, rotate_two]

private theorem denominator_bracket (t : ℝ) (i : Fin 3) :
    bracket (snocReal (triangle i) 1) (snocReal (triangle (finRotate 3 i)) 1)
      (fun j : Fin 1 => snocReal (frames t i j) 1) = (![t, -2, 3] : Fin 3 → ℝ) i := by
  change bracket (snocReal (triangle i) 1) (snocReal (triangle (finRotate 3 i)) 1)
    (fun _ : Fin 1 => snocReal (frames t i 0) 1) = _
  rw [triangle_bracket]
  fin_cases i <;> norm_num [frames]

private theorem numerator_ne_zero (t : ℝ) (i : Fin 3) :
    bracket (snocReal (triangle i) 1) (snocReal (triangle (finRotate 3 i)) 1)
      (fun j : Fin 1 => snocReal (frames t (finRotate 3 i) j) 1) ≠ 0 := by
  rw [numerator_bracket]
  fin_cases i <;> norm_num

private theorem denominator_ne_zero (t : ℝ) (ht : t ≠ 0) (i : Fin 3) :
    bracket (snocReal (triangle i) 1) (snocReal (triangle (finRotate 3 i)) 1)
      (fun j : Fin 1 => snocReal (frames t i j) 1) ≠ 0 := by
  rw [denominator_bracket]
  fin_cases i <;> norm_num [ht]

private theorem coefficient_eq_prod (t : ℝ) :
    coefficient ⟨0, 1, triangle⟩ (frames t) =
      ∏ i : Fin 3, (![1, -3, 1] : Fin 3 → ℝ) i / (![t, -2, 3] : Fin 3 → ℝ) i := by
  unfold coefficient cevaCoefficient
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg₂ (· / ·) (numerator_bracket t i) (denominator_bracket t i)

private theorem coefficient_one : coefficient ⟨0, 1, triangle⟩ (frames 1) = 1 / 2 := by
  rw [coefficient_eq_prod 1]
  norm_num [Fin.prod_univ_three]

private theorem coefficient_two : coefficient ⟨0, 1, triangle⟩ (frames 2) = 1 / 4 := by
  rw [coefficient_eq_prod 2]
  norm_num [Fin.prod_univ_three]

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have hd : 1 ≤ (1 : ℕ) := le_rfl
  have hden := denominator_ne_zero 1 one_ne_zero
  have bad := (law (m := 0) (d := 1) hd triangle (frames 1) (numerator_ne_zero 1) hden).1
  have good := (affine_ceva_eq_prod_crossRatios (m := 0) (d := 1)
    hd triangle (frames 1) (numerator_ne_zero 1) hden).1
  have hz : (0 : ℝ) = coefficient ⟨0, 1, triangle⟩ (frames 1) := bad.trans good.symm
  rw [coefficient_one] at hz
  norm_num at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 1, triangle⟩, frames 1, frames 2, ?_⟩
  change coefficient ⟨0, 1, triangle⟩ (frames 1) ≠ coefficient ⟨0, 1, triangle⟩ (frames 2)
  rw [coefficient_one, coefficient_two]
  norm_num

def source : Registration arena (type_of% @affine_ceva_eq_prod_crossRatios) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_ceva_eq_prod_crossRatios, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_ceva_eq_prod_crossRatios) (Realization signature) Unit Unit where
  unitName := `CevaCrossRatio.affine_ceva_eq_prod_crossRatios.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Projective.CevaCrossRatio.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a q => coefficient a q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Projective.CevaCrossRatio
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      -- Seven binders and three lets lead to the left equation and its left operand.
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Projective.CevaCrossRatio
