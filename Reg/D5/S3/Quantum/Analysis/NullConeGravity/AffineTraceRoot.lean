import D5.S3.Quantum.Analysis.NullConeGravity.AffineTraceRoot
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source-equivalent registration for the affine trace row. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.AffineTraceRoot

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.AffineTraceRoot
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped NNReal

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature TraceModel
    (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p t => traceFunction p t) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ model : TraceModel,
      let observe := R.readout () model
      let p := model.coefficients
      let E := model.energy
      ∀ L : ℝ≥0, LipschitzWith L E → |p.c| *(L : ℝ) < p.b →
        let gap := p.b-|p.c| *(L : ℝ)
        (∀ s t : ℝ, s ≤ t →
          gap*(t-s) ≤ observe t-observe s ∧
          observe t-observe s ≤ (p.b+|p.c| *(L : ℝ))*(t-s)) ∧
        (∀ t v : ℝ, HasDerivAt E v (p.d+p.c*t) →
          HasDerivAt observe (p.b+p.c*v) t ∧
          gap ≤ p.b+p.c*v ∧ p.b+p.c*v ≤ p.b+|p.c| *(L : ℝ)) ∧
        ∃ r : ℝ, observe r = 0 ∧ (∀ t, observe t = 0 → t = r) ∧
          (∀ t, gap* |t-r| ≤ |observe t|) ∧
          (∀ (p' : TraceCoefficients) (E' : ℝ → ℝ) (r' : ℝ),
            traceFunction ⟨p',E'⟩ r' = 0 →
            gap* |r-r'| ≤
              |p.b-p'.b| * |r'| + |p.k-p'.k| +
              (L : ℝ)*(|p.d-p'.d|+|p.c-p'.c| * |r'|) +
              |E (p'.d+p'.c*r') - E' (p'.d+p'.c*r')|)

private abbrev sample : TraceCoefficients := ⟨2,0,1,0⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hLip : LipschitzWith 1 (id : ℝ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp
  have hh := (h ⟨sample,id⟩ 1 hLip
    (by norm_num [sample])).1 0 1 (by norm_num)
  have bad := hh.1
  change ((2 : ℝ)-|(1 : ℝ)| * ↑(1 : ℝ≥0))*(1-0) ≤ 0-0 at bad
  norm_num at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨sample,id⟩, 0, 1, ?_⟩
  change traceFunction ⟨sample,id⟩ 0 ≠ traceFunction ⟨sample,id⟩ 1
  norm_num [traceFunction, sample]

def source : Registration arena (type_of% @affine_trace_root) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨affine_trace_root, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_trace_root) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.AffineTraceRoot.affine_trace_root.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.AffineTraceRoot.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => traceFunction p t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.AffineTraceRoot
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.AffineTraceRoot
