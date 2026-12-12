import D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The block constraint in the right phase closure. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit Set
open CartesianCyclotomicSeparation CartesianPhaseOrbit PrimePowerRelations PositiveOrbitTransfer
open scoped BigOperators

noncomputable section

private abbrev foldedSignature : Signature :=
  signature ℕ (fun _ => ℕ) (fun p => Set (PathIndex (p ^ 2) → Circle))

private abbrev foldedReadout : Unit → (p : ℕ) → ℕ → Set (PathIndex (p ^ 2) → Circle) :=
  fun _ p h => foldedPhaseTorus (p ^ 2) h

private def actual : Realization foldedSignature :=
  realize foldedSignature foldedReadout (fun e => nomatch e)

private def rejected : Realization foldedSignature :=
  realize foldedSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := foldedSignature
  Law R := ∀ {a p : ℕ}, p.Prime → Odd p →
    let leftOrbit (t : ℝ) (i : PositiveIndex (2 ^ a)) :=
      Circle.exp (positiveFrequency (2 ^ a) i * t)
    let rightOrbit := phaseOrbit (p ^ 2)
    let joint := closure ((fun t => (leftOrbit t, rightOrbit t)) '' Ioi 0)
    joint = closure (leftOrbit '' Ioi 0) ×ˢ closure (rightOrbit '' Ioi 0) ∧
      joint = (univ : Set (PositiveIndex (2 ^ a) → Circle)) ×ˢ R.readout () p p

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := (h (a := 3) (p := 3) (by decide) (by decide)).2
  have hnonempty : (closure ((fun t : ℝ =>
      ((fun i : PositiveIndex 8 => Circle.exp (positiveFrequency 8 i * t)), phaseOrbit 9 t)) ''
      Ioi 0)).Nonempty :=
    ⟨_, subset_closure ⟨1, by norm_num, rfl⟩⟩
  change _ = (univ : Set (PositiveIndex 8 → Circle)) ×ˢ
    (∅ : Set (PathIndex 9 → Circle)) at he
  have hfalse := he ▸ hnonempty
  simp at hfalse

def foldedFamily : Registration arena (type_of% @closure_positive_joint_phaseOrbit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@closure_positive_joint_phaseOrbit, rejected, rejected_fails⟩
  sensitivity := sensitivity _ _ _ rejected_fails
  dependence := by
    intro _
    refine ⟨3, 1, 3, ?_⟩
    let i : PathIndex 9 := ⟨1, by decide⟩
    let z (j : PathIndex 9) : Circle := if j = i then Circle.exp Real.pi else 1
    have hone : z ∈ foldedPhaseTorus 9 1 := by
      intro r hr
      have h := Finset.mem_Icc.mp hr
      omega
    have hthree : z ∉ foldedPhaseTorus 9 3 := by
      intro hz
      have he := hz 1 (by decide)
      have hi : i ∈ Finset.univ.filter (fun j : PathIndex 9 => foldedResidue 3 j.val = 1) := by
        decide
      rw [Finset.prod_eq_single_of_mem i hi] at he
      · have hc := congrArg ((↑) : Circle → ℂ) he
        have hneg : Circle.exp Real.pi = z i := by simp [z]
        rw [← hneg, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at hc
        norm_num at hc
      · intro j _ hji
        simp [z, hji]
    intro he
    change foldedPhaseTorus 9 1 = foldedPhaseTorus 9 3 at he
    exact hthree (he ▸ hone)

def foldedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@closure_positive_joint_phaseOrbit) (Realization foldedSignature) Unit Unit where
  unitName := Lean.Name.str ``closure_positive_joint_phaseOrbit "__information_unit"
  realizationName := ``foldedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨foldedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize foldedSignature foldedReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit
