import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Zeros.PochhammerDeformation.Numerator

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Zeros.PochhammerDeformation.Numerator

open LeanInformationAudit Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Zeros.PochhammerDeformation.Numerator
open _root_.D5.S3.Zeros.PochhammerDeformation.QuadraticInterval (lOp lOp_definition)

noncomputable section

private abbrev signature : Signature where
  Params := Unit
  State _ := ℝ[X]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ[X]
  Anchor := Empty
  finiteAnchor := inferInstance

private def arena : Arena where
  signature := signature
  Law R := ∀ (a : ℝ) (_ha : 0 < a) (f g wf wg wfg : ℝ[X])
    (_hf : f ≠ 0) (_hg : g ≠ 0)
    (_hfSeries : weightedSeries a f = (wf : PowerSeries ℝ) * binomial (a + f.natDegree))
    (_hgSeries : weightedSeries a g = (wg : PowerSeries ℝ) * binomial (a + g.natDegree))
    (_hfgSeries : weightedSeries a (f * g) =
      (wfg : PowerSeries ℝ) * binomial (a + f.natDegree + g.natDegree))
    (_hfRoots : StrictNegative wf) (_hgRoots : StrictNegative wg),
    R.readout () () wfg ≠ 0 ∧ StrictNegative (R.readout () () wfg)

private def intervention : Realization signature :=
  realize signature (fun _ _ _ => X - 1) (fun e => nomatch e)

private theorem numerator_constant (c : ℝ) : numerator 1 (C c) = C c := by
  have hone : lOp 1 1 = 1 := by simpa using lOp_definition 1 (by norm_num) 0
  have hconstant : lOp 1 (C c) = C c := by
    calc
      lOp 1 (C c) = lOp 1 (c • (1 : ℝ[X])) := by rw [smul_eq_C_mul, mul_one]
      _ = C c := by rw [map_smul, hone, smul_eq_C_mul, mul_one]
  simp [numerator, homogeneous, hconstant]

private theorem intervention_rejected : ¬ arena.Law intervention := by
  intro law
  have hn : numerator 1 1 = 1 := by simpa using numerator_constant 1
  have hseries : weightedSeries 1 1 = ((1 : ℝ[X]) : PowerSeries ℝ) * binomial 1 := by
    simpa [hn] using numerator_series 1 (by norm_num) 1
  have hfactor : weightedSeries 1 1 =
      ((1 : ℝ[X]) : PowerSeries ℝ) * binomial (1 + (1 : ℝ[X]).natDegree) := by
    simpa using hseries
  have hproduct : weightedSeries 1 ((1 : ℝ[X]) * 1) =
      ((1 : ℝ[X]) : PowerSeries ℝ) *
        binomial (1 + (1 : ℝ[X]).natDegree + (1 : ℝ[X]).natDegree) := by
    simpa using hseries
  have good : StrictNegative (1 : ℝ[X]) := by simp [StrictNegative]
  have bad : StrictNegative (X - 1 : ℝ[X]) :=
    (law 1 (by norm_num) 1 1 1 1 1 one_ne_zero one_ne_zero
      hfactor hfactor hproduct good good).2
  have hroot : (1 : ℂ) ∈ (((X - 1 : ℝ[X]).map (algebraMap ℝ ℂ)).roots) := by
    have hne : (X - 1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ)
    simp [hne]
  have h := (bad 1 hroot).2
  norm_num at h

private def familyRegistration : Registration arena (type_of% (@openProblem2)) where
  actual := realize signature (fun _ _ wfg => wfg) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨openProblem2, intervention, intervention_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨intervention, ?_, rfl, intervention_rejected⟩
      intro j h
      change Unit at i j
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), numerator 1 (1 * 1), numerator 1 (1 * C 2), ?_⟩
    change numerator 1 (1 * 1) ≠ numerator 1 (1 * C 2)
    have hone : numerator 1 1 = 1 := by simpa using numerator_constant 1
    rw [one_mul, one_mul, hone, numerator_constant]
    intro h
    have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 0) h
    norm_num at hcoeff

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@openProblem2) (Realization signature) (ℝ[X]) Unit where
  unitName := `D5.S3.Zeros.PochhammerDeformation.Numerator.openProblem2.__information_unit
  realizationName := ``familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ wfg => wfg) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.PochhammerDeformation.Numerator
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end
end Reg.D5.S3.Zeros.PochhammerDeformation.Numerator
