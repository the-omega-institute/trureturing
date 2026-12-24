import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.DiophantineApproximation.FixedProbeCollision
import Reg.Support.SingleDependentReadout

/-! Replacing the bounded range length by a constant breaks the bound on separating probes. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.DiophantineApproximation.FixedProbeCollision
open LeanInformationAudit
namespace Reg.D5.S3.Arith.DiophantineApproximation.FixedProbeCollision
noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature := realize signature (fun _ _ n => n) (fun e => nomatch e)
def constant : Realization signature := realize signature (fun _ _ _ => 729) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {k N : ℕ} (a : Fin k → ℕ) (_ha : ∀ i, a i ≤ N),
    (27 ^ 2 ^ (k + 1) ≤ N → ∃ d, 1 ≤ d ∧ 2 * d ≤ N ∧ ∀ i, a i % d = a i % (2 * d)) ∧
    (Set.InjOn (fun d i => a i % d) (Set.Icc 1 N) →
      R.readout () () N < 27 ^ 2 ^ (k + 1) ∧
        (2 ≤ N → Real.logb 2 (Real.logb 27 N) - 1 < k))

private theorem constant_fails : ¬arena.Law constant := by
  intro law
  have h : (729 : ℕ) < 27 ^ 2 ^ (0 + 1) :=
    ((law (k := 0) (N := 1) (fun i => i.elim0) (fun i => i.elim0)).2 (by simp)).1
  norm_num at h

def family : Registration arena (type_of% @fixed_probe_collision) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_probe_collision, constant, constant_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual constant constant_fails
  dependence := by
    intro i
    exact ⟨(), (0 : ℕ), (1 : ℕ), (zero_ne_one : (0 : ℕ) ≠ 1)⟩

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.Arith.DiophantineApproximation.FixedProbeCollision.fixed_probe_collision)
    (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.DiophantineApproximation.FixedProbeCollision.unit
  realizationName := `Reg.D5.S3.Arith.DiophantineApproximation.FixedProbeCollision.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.DiophantineApproximation.FixedProbeCollision
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.DiophantineApproximation.FixedProbeCollision
