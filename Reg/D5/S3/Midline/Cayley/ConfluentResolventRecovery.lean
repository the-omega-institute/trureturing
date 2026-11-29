import D5.S3.Midline.Cayley.ConfluentResolventRecovery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

/-!
# Jet-order readout for single-node resolvent recovery
-/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Midline.Cayley.ConfluentResolventRecovery
open _root_.D5.S3.Midline.Cayley.ConfluentResolventRecovery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)
def actual : Realization signature :=
  realize signature (fun _ _ n => n - 1) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (P Q : ℝ[X]) (n : ℕ) (a : ℝ),
    2 ≤ n → P.natDegree ≤ n → Q.natDegree ≤ n →
    P.coeff n = Q.coeff n → P.coeff (n - 1) = Q.coeff (n - 1) →
    P.eval a ≠ 0 → ((Polynomial.derivative^[n - 1]) P).eval a ≠ 0 →
    (∀ k < R.readout () () n, ((Polynomial.derivative^[k])
      (Q.derivative * P - Q * P.derivative)).eval a = 0) → P = Q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let P : ℝ[X] := X^2 + 2*X + 1
  let Q : ℝ[X] := X^2 + 2*X + 2
  have hpdeg : P.natDegree ≤ 2 := by dsimp [P]; compute_degree
  have hqdeg : Q.natDegree ≤ 2 := by dsimp [Q]; compute_degree
  have he := h P Q 2 0 (by norm_num) hpdeg hqdeg
    (by norm_num [P, Q, coeff_add, coeff_mul, coeff_one])
    (by norm_num [P, Q, coeff_add, coeff_mul, coeff_one])
    (by norm_num [P])
    (by norm_num [P, Function.iterate_succ_apply, derivative_add, derivative_mul,
      derivative_pow])
    (by intro k hk; change k < 0 at hk; omega)
  have hc := congrArg (fun S : ℝ[X] => S.coeff 0) he
  norm_num [P, Q] at hc

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 2, ?_⟩
  change (0 : ℕ) - 1 ≠ 2 - 1
  norm_num

def family : Registration arena (type_of% (@eq_of_stationary_jets_at)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_of_stationary_jets_at, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@eq_of_stationary_jets_at) (Realization signature) Unit Unit := {
  unitName :=
    `D5.S3.Midline.Cayley.ConfluentResolventRecovery.eq_of_stationary_jets_at.__information_unit
  realizationName := `Reg.D5.S3.Midline.Cayley.ConfluentResolventRecovery.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n - 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Midline.Cayley.ConfluentResolventRecovery
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "domain", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Midline.Cayley.ConfluentResolventRecovery
