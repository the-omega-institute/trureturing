import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.SequentialDecisionRisk.ExactAdjacentPoissonBayes
import Reg.Support.DependentFamily

/-! Source-bound observation of the marked likelihood at a parameter label. -/

namespace Reg.D5.S3.Estimation.SequentialDecisionRisk.ExactAdjacentPoissonBayes

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Estimation.SequentialDecisionRisk.ExactAdjacentPoissonBayes

noncomputable section

abbrev densitySignature : Signature where
  Params := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def densityActual : Realization densitySignature :=
  realize densitySignature (fun _ ⟨t, r, s, k⟩ L =>
    (t : ℝ) ^ (((r + s : ℕ) : ℝ) / (L : ℝ)) *
      (poissonBase t * (t : ℝ) ^ k / (k.factorial : ℝ))) (fun e => nomatch e)

def densityRejected : Realization densitySignature :=
  realize densitySignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev densityArena : Arena where
  signature := densitySignature
  Law R := ∀ (t r s k L : ℕ) (_ : 0 < t),
    R.readout () ⟨t, r, s, k⟩ L =
      powerDensity poissonBase ((k : ℝ) + ((r + s : ℕ) : ℝ) / (L : ℝ)) t /
        (k.factorial : ℝ)

private theorem densityRejected_fails : ¬ densityArena.Law densityRejected := by
  intro law
  have h := law 1 0 0 0 1 Nat.zero_lt_one
  have he : (0 : ℝ) = Real.exp (-1) := by
    simpa [densityRejected, realize, powerDensity, poissonBase] using h
  exact (ne_of_gt (Real.exp_pos (-1))) he.symm

def densityFamily : Registration densityArena (type_of% @endpoint_density) where
  actual := densityActual
  bridge := Iff.rfl
  variation := ⟨@endpoint_density, densityRejected, densityRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨densityRejected, ?_, rfl, densityRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨4, 1, 0, 0⟩, 1, 2, ?_⟩
    have he : (4 : ℝ) ^ (1 / 2 : ℝ) < (4 : ℝ) ^ (1 : ℝ) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 4)).2 (by norm_num)
    have h := mul_lt_mul_of_pos_right he (Real.exp_pos (-(4 : ℝ)))
    simpa [densityActual, realize, poissonBase] using h.ne'

def densityRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@endpoint_density) (Realization densitySignature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Estimation.SequentialDecisionRisk.ExactAdjacentPoissonBayes.densityUnit
  realizationName := ``densityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨densityArena⟩
  objectArena := .source ⟨densityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source densityArena ⟨densityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize densitySignature densityActual.readout densityActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.ExactAdjacentPoissonBayes
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Estimation.SequentialDecisionRisk.ExactAdjacentPoissonBayes
