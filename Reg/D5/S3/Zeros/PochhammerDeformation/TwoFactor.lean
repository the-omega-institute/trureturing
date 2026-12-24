import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Zeros.PochhammerDeformation.TwoFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Zeros.PochhammerDeformation.TwoFactor

open LeanInformationAudit Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Zeros.PochhammerDeformation.TwoFactor
open _root_.D5.S3.Zeros.PochhammerDeformation.QuadraticInterval

noncomputable section

private abbrev signature : Signature where
  Params := Σ _ : ℝ, ℝ[X]
  State _ := ℝ[X]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ[X]
  Anchor := Empty
  finiteAnchor := inferInstance

private def arena : Arena where
  signature := signature
  Law R := ∀ (a : ℝ) (_ha : 0 < a) (f g : ℝ[X])
    (_hf : f ≠ 0) (_hg : g ≠ 0)
    (_hF : RealRootsInUnitInterval (lOp a f)) (_hG : RealRootsInUnitInterval (lOp a g)),
    R.readout () ⟨a, f⟩ g ≠ 0 ∧ RealRootsInUnitInterval (R.readout () ⟨a, f⟩ g)

private def intervention : Realization signature :=
  realize signature (fun _ _ _ => X - 1) (fun e => nomatch e)

private theorem lOp_one (a : ℝ) (ha : 0 < a) : lOp a 1 = 1 := by
  simpa using lOp_definition a ha 0

private theorem intervention_rejected : ¬ arena.Law intervention := by
  intro law
  have good : RealRootsInUnitInterval (lOp 1 1) := by
    simp [RealRootsInUnitInterval, lOp_one 1 (by norm_num)]
  have bad : RealRootsInUnitInterval (X - 1 : ℝ[X]) :=
    (law 1 (by norm_num) 1 1 one_ne_zero one_ne_zero good good).2
  have hroot : (1 : ℂ) ∈ (((X - 1 : ℝ[X]).map (algebraMap ℝ ℂ)).roots) := by
    have hne : (X - 1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ)
    simp [hne]
  have h := (bad 1 hroot).2.2
  norm_num at h

private def familyRegistration : Registration arena (type_of% (@lOp_mul_preserves_unit_interval)) where
  actual := realize signature (fun _ p g => lOp p.1 (p.2 * g)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨lOp_mul_preserves_unit_interval, intervention, intervention_rejected⟩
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
    refine ⟨⟨1, 1⟩, (1 : ℝ[X]), C 2, ?_⟩
    change lOp 1 (1 * 1) ≠ lOp 1 (1 * C 2)
    rw [one_mul, one_mul]
    have htwo : lOp 1 (C 2) = C 2 := by
      calc
        lOp 1 (C 2) = lOp 1 ((2 : ℝ) • (1 : ℝ[X])) := by rw [smul_eq_C_mul, mul_one]
        _ = C 2 := by rw [map_smul, lOp_one 1 (by norm_num), smul_eq_C_mul, mul_one]
    rw [lOp_one 1 (by norm_num), htwo]
    intro h
    have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 0) h
    norm_num at hcoeff

def registration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@lOp_mul_preserves_unit_interval) (Realization signature) (ℝ[X]) Unit where
  unitName := `D5.S3.Zeros.PochhammerDeformation.TwoFactor.lOp_mul_preserves_unit_interval.__information_unit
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
  readout := some (realize signature (fun _ p g => lOp p.1 (p.2 * g)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.PochhammerDeformation.TwoFactor
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end
end Reg.D5.S3.Zeros.PochhammerDeformation.TwoFactor
