import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.IntegerSeparation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.IntegerSeparation

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations
open _root_.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.IntegerSeparation
open scoped Quaternion

private abbrev signature : Signature where
  Params := Unit
  State _ := Address × Address
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ p => |outputOverlap rationalUnit p.1 p.2|) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law r := ∀ (p : Address × Address), p.1 ≠ p.2 →
    r.readout () () p ≤ 17/18

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have bad : (1 : ℚ) ≤ 17/18 := h ((0,0),(0,1)) (by decide)
  norm_num at bad

private theorem diagonal_overlap : |outputOverlap rationalUnit (0,0) (0,0)| = 1 := by
  have h : outputOverlap rationalUnit (0,0) (0,0) = 1 := by
    unfold outputOverlap
    rw [Quaternion.star_mul_self]
    decide +kernel
  rw [h,abs_one]

def source : Registration arena (type_of% @rationalUnit_overlap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rationalUnit_overlap, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j h
      change Unit at i j
      exact False.elim (h (Subsingleton.elim j i))
    · intro e
      exact nomatch e
  dependence := by
    intro _
    obtain ⟨p,_,hp⟩ := rationalUnit_overlap_attained
    refine ⟨(), p, ((0,0),(0,0)), ?_⟩
    intro h
    change |outputOverlap rationalUnit p.1 p.2| =
      |outputOverlap rationalUnit (0,0) (0,0)| at h
    rw [hp, diagonal_overlap] at h
    norm_num at h

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rationalUnit_overlap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.IntegerSeparation.rationalUnit_overlap.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.IntegerSeparation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ p => |outputOverlap rationalUnit p.1 p.2|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.IntegerSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.IntegerSeparation
