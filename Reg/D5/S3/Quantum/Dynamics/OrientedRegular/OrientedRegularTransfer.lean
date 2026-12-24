import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.AbelianWalk
import D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer
import Reg.Support.DependentFamily

/-! Source-bound audit of the rescaled return-time argument. -/

namespace Reg.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer

open _root_.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularRealization
open _root_.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit NormedSpace
open scoped Matrix Matrix.Norms.Operator
attribute [local instance 5] Classical.propDecidable

open private exp_rotation from D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.AbelianWalk

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

private abbrev signature : Signature where
  Params := ℕ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ r t => (r : ℝ) * t) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {Λ : Set (AddCircle (1 : ℝ))} (X : OrientedTimeRealization Λ),
    ∃ Y : OrientedTimeRealization Λ, ∃ d r : ℕ,
      letI := Y.finiteVertex
      letI := Y.decidableVertex
      letI := X.finiteVertex
      letI := X.decidableVertex
      0 < d ∧ Even r ∧ 2 ≤ r ∧ Y.period = X.period / r ∧
        (support Y.adjacency Y.signed).IsRegularOfDegree d ∧
        ∀ t, Transfers Y.adjacency Y.source Y.source t ↔
          Transfers X.adjacency X.source X.source (R.readout () r t)

-- The oriented K₂,₂ has a stationary component and a rotation of frequency two.
private def sampleAdj : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 1; 0, 0, 1, 1; -1, -1, 0, 0; -1, -1, 0, 0]

private theorem sampleSigned : IsSigned sampleAdj := by
  constructor <;> intro v w <;> fin_cases v <;> fin_cases w <;> norm_num [sampleAdj]

private theorem sampleConnected : (support sampleAdj sampleSigned).Connected := by
  have edge02 : (support sampleAdj sampleSigned).Adj 0 2 := by
    norm_num [support, sampleAdj]
  have edge12 : (support sampleAdj sampleSigned).Adj 1 2 := by
    norm_num [support, sampleAdj]
  have edge03 : (support sampleAdj sampleSigned).Adj 0 3 := by
    norm_num [support, sampleAdj]
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨0, fun b => ?_⟩
  fin_cases b
  · exact SimpleGraph.Reachable.rfl
  · exact edge02.reachable.trans edge12.symm.reachable
  · exact edge02.reachable
  · exact edge03.reachable

private def rotation : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • sampleAdj

private def projection : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2, -1/2, 0, 0; -1/2, 1/2, 0, 0; 0, 0, 1/2, -1/2; 0, 0, -1/2, 1/2]

private theorem sampleEntry (t : ℝ) :
    walk sampleAdj t 0 0 = ((1 / 2 + Real.cos (2 * t) / 2 : ℝ) : ℂ) := by
  have hmul : rotation * projection = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rotation, projection, sampleAdj, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.smul_apply, Complex.real_smul]
  have hsquare : rotation ^ 2 = -(1 - projection) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, rotation, projection, sampleAdj, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.smul_apply, Complex.real_smul, Matrix.one_apply]
  have hscalar : ((t : ℂ) • sampleAdj) = (2 * t) • rotation := by
    rw [rotation, smul_smul, show 2 * t * (1 / 2) = t by ring]
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
  rw [walk, hscalar]
  have hentry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0)
    (exp_rotation projection rotation hmul hsquare (2 * t))
  refine hentry.trans ?_
  simp [rotation, projection, sampleAdj, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

private theorem samplePhase : walk sampleAdj Real.pi 0 0 = 1 := by
  rw [sampleEntry, Real.cos_two_pi]
  norm_num

private theorem sampleLeast : LeastReturn sampleAdj 0 Real.pi := by
  refine ⟨⟨Real.pi_pos, by simp [Transfers, samplePhase]⟩, ?_⟩
  rintro t ⟨ht, htransfer⟩
  change Transfers sampleAdj 0 0 t at htransfer
  unfold Transfers at htransfer
  rw [sampleEntry, Complex.norm_real, Real.norm_eq_abs] at htransfer
  have hnonneg : 0 ≤ 1 / 2 + Real.cos (2 * t) / 2 := by
    linarith [Real.neg_one_le_cos (2 * t)]
  rw [abs_of_nonneg hnonneg] at htransfer
  have hcos : Real.cos (2 * t) = 1 := by linarith
  by_contra! hlt
  have heq := (Real.cos_eq_one_iff_of_lt_of_lt (x := 2 * t)
    (by linarith [Real.pi_pos]) (by linarith)).mp hcos
  linarith

private def sample : OrientedTimeRealization (normalizedTimes sampleAdj 0 Real.pi) where
  vertex := Fin 4
  finiteVertex := inferInstance
  decidableVertex := inferInstance
  adjacency := sampleAdj
  signed := sampleSigned
  connected := sampleConnected
  source := 0
  period := Real.pi
  leastReturn := sampleLeast
  phase := samplePhase
  times := rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨Y, d, r, _, _, _, _, _, returns⟩ := h sample
  let := Y.finiteVertex
  let := Y.decidableVertex
  have zeroReturn : Transfers sampleAdj 0 0 0 := by
    simp [Transfers, walk]
  have halfReturn : Transfers Y.adjacency Y.source Y.source (Y.period / 2) :=
    (returns (Y.period / 2)).mpr zeroReturn
  have hpositive : 0 < Y.period := Y.leastReturn.1.1
  have lower : Y.period ≤ Y.period / 2 :=
    Y.leastReturn.2 ⟨by linarith, halfReturn⟩
  linarith

def evidence : Registration arena (type_of% @regularize_oriented_time_realization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@regularize_oriented_time_realization, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨2, 0, 1, ?_⟩
    change (2 : ℝ) * 0 ≠ (2 : ℝ) * 1
    norm_num

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@regularize_oriented_time_realization) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer.regularize_oriented_time_realization.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r t => (r : ℝ) * t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer
