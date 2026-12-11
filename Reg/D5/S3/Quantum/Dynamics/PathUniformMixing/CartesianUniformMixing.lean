import D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianUniformMixing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The joint normalization in native Cartesian path mixing. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianUniformMixing

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit NormedSpace
open CartesianPhaseOrbit
open scoped BigOperators

noncomputable section

private abbrev normalization : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization normalization :=
  realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e)

private def rejected : Realization normalization :=
  realize normalization (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := normalization
  Law R := ∀ {a p : ℕ}, 2 ≤ a → p.Prime → Odd p →
    let N := 2 ^ a - 1
    let M := p ^ 2 - 1
    ∃ (k : ℕ) (t w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ (1 + N ^ 2 / 4) * (1 + M ^ 2 / 4) ∧ Function.Injective t ∧
      (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      (∀ (r s : Fin N) (c d : Fin M),
        (∑ j, w j * (Real.cos ((eigenvalue r - eigenvalue s) * t j) *
          Real.cos ((eigenvalue c - eigenvalue d) * t j))) = targetMoment r s * targetMoment c d) ∧
      (∀ u v : Fin N × Fin M,
        (∑ j, w j * Complex.normSq (NormedSpace.exp (((t j : ℂ) * Complex.I) •
          cartesianPathAdjacency N M) u v)) = R.readout () () ((N : ℝ) * M))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨k, t, w, _, _, _, _, _, _, hm, hnative⟩ :=
    h (a := 3) (p := 3) (by decide) (by decide) (by decide)
  let u : Fin 7 × Fin 8 := (0, 0)
  have hz := hnative u u
  change (∑ j : Fin k, w j * Complex.normSq (NormedSpace.exp (((t j : ℂ) * Complex.I) •
    cartesianPathAdjacency 7 8) u u)) = 0 at hz
  have hentry := uniform_cartesian_average_of_product_moments (N := 7) (M := 8) t w hm u u
  have hbad := hz.symm.trans hentry
  norm_num at hbad

def normalizationFamily :
    Registration arena (type_of% @powerTwo_primeSquare_native_uniform_mixing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@powerTwo_primeSquare_native_uniform_mixing, rejected, rejected_fails⟩
  sensitivity := sensitivity _ _ _ rejected_fails
  dependence := by
    intro _
    refine ⟨(), 56, 120, ?_⟩
    change (1 : ℝ) / 56 ≠ 1 / 120
    norm_num

def normalizationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@powerTwo_primeSquare_native_uniform_mixing) (Realization normalization) Unit Unit where
  unitName := Lean.Name.str ``powerTwo_primeSquare_native_uniform_mixing "__information_unit"
  realizationName := ``normalizationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨normalizationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianUniformMixing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "arg", "arg", "arg", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev productMomentArena : Arena where
  signature := normalization
  Law R := ∀ {N M k : ℕ}, ∀ (t w : Fin k → ℝ),
    (∀ (r s : Fin N) (a b : Fin M),
      (∑ j, w j * (Real.cos ((eigenvalue r - eigenvalue s) * t j) *
        Real.cos ((eigenvalue a - eigenvalue b) * t j))) = targetMoment r s * targetMoment a b) →
    ∀ (u v : Fin N × Fin M),
    (∑ j, w j * Complex.normSq (exp (((t j : ℂ) * Complex.I) •
      cartesianPathAdjacency N M) u v)) = R.readout () () ((N : ℝ) * M)

private theorem product_moments_rejected_fails : ¬ productMomentArena.Law rejected := by
  intro h
  let t : Fin 1 → ℝ := fun _ => 0
  let w : Fin 1 → ℝ := fun _ => 1
  let u : Fin 1 × Fin 1 := (0, 0)
  have hm (r s a b : Fin 1) :
      (∑ j, w j * (Real.cos ((eigenvalue r - eigenvalue s) * t j) *
        Real.cos ((eigenvalue a - eigenvalue b) * t j))) = targetMoment r s * targetMoment a b := by
    simp [t, w, targetMoment, Subsingleton.elim r s, Subsingleton.elim a b]
  have hz := h t w hm u u
  change _ = 0 at hz
  have hentry := uniform_cartesian_average_of_product_moments t w hm u u
  have hbad := hz.symm.trans hentry
  norm_num at hbad

def productMomentFamily :
    Registration productMomentArena (type_of% @uniform_cartesian_average_of_product_moments) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_cartesian_average_of_product_moments, rejected, product_moments_rejected_fails⟩
  sensitivity := sensitivity _ _ _ product_moments_rejected_fails
  dependence := normalizationFamily.dependence

def productMomentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_cartesian_average_of_product_moments) (Realization normalization) Unit Unit where
  unitName := Lean.Name.str ``uniform_cartesian_average_of_product_moments "__information_unit"
  realizationName := ``productMomentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨productMomentArena⟩
  objectArena := .source ⟨productMomentArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source productMomentArena ⟨productMomentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normalization (fun _ _ n => 1 / n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianUniformMixing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianUniformMixing
