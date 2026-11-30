import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Recovery.NoncommutingQubit.PetzMidpointCoherentOverlap

/-! The real conditional overlap is an observation of the complex contraction. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Recovery.NoncommutingQubit.PetzMidpointCoherentOverlap

open Matrix LeanInformationAudit
open scoped ComplexOrder MatrixOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.PetzMidpointCoherentOverlap
open _root_.RHLinalg (rtrace)

universe u

private abbrev Params :=
  Σ n : Type u, Fintype n × DecidableEq n × Matrix n n ℂ × Matrix n n ℂ

private abbrev State (p : Params.{u}) := Matrix p.1 p.1 ℂ

private abbrev signature := Reg.Support.UniverseSingleReadout.signature
  Params.{u} State (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature
    (fun _ p Z => @rtrace p.1 ℂ p.2.1 _ (p.2.2.2.1 * Z * p.2.2.2.2))
    (fun e => nomatch e)

private def constantReadout : Realization signature.{u} :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {n : Type u} [f : Fintype n] [d : DecidableEq n]
      (A B Z : Matrix n n ℂ) (_hA : A.PosSemidef) (_hB : B.PosSemidef)
      (_hleft : Zᴴ * Z ≤ 1) (_hright : Z * Zᴴ ≤ 1),
    R.readout () ⟨n, f, d, A, B⟩ Z ≤
      Real.sqrt (rtrace ((A * A) * midpointEffect Z)) *
        Real.sqrt (rtrace ((B * B) * midpointEffect Z))

private theorem constantReadout_breaks : ¬ arena.{u}.Law constantReadout := by
  intro h
  have h' := h (n := PUnit.{u + 1}) 0 0 0 Matrix.PosSemidef.zero Matrix.PosSemidef.zero
    (by simp) (by simp)
  norm_num [constantReadout, realize, rtrace] at h'

def overlapReadout : Registration arena.{u} (type_of% @coherent_midpoint_overlap.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coherent_midpoint_overlap.{u}, constantReadout, constantReadout_breaks⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constantReadout
    constantReadout_breaks
  dependence := by
    intro _
    let p : Params.{u} := ⟨PUnit.{u + 1}, inferInstance, inferInstance, 1, 1⟩
    refine ⟨p, 0, 1, ?_⟩
    change rtrace ((1 : Matrix PUnit PUnit ℂ) * 0 * 1) ≠
      rtrace ((1 : Matrix PUnit PUnit ℂ) * 1 * 1)
    simp [rtrace, Matrix.trace_one]

def overlapAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@coherent_midpoint_overlap.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `PetzMidpointCoherentOverlap.coherent_midpoint_overlap.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.NoncommutingQubit.PetzMidpointCoherentOverlap.overlapReadout
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨overlapReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p Z => @rtrace p.1 ℂ p.2.1 _ (p.2.2.2.1 * Z * p.2.2.2.2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.NoncommutingQubit.PetzMidpointCoherentOverlap
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Recovery.NoncommutingQubit.PetzMidpointCoherentOverlap
