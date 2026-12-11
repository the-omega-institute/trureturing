import D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the maximum observed norm in both sharp bounds. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout

open _root_.D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev pairSignature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun _ => UnitAddCircle) (fun _ => ℝ)

def pairActual : Realization pairSignature :=
  realize pairSignature (fun _ pq x => max ‖pq.1 • x‖ ‖pq.2 • x‖) (fun e => nomatch e)

private def pairZero : Realization pairSignature :=
  realize pairSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev pairArena : Arena where
  signature := pairSignature
  Law R := ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q →
    ∃ u v : ℤ, (p : ℤ) * u + (q : ℤ) * v = 1 ∧
      2 * |u - v| ≤ (p : ℤ) + (q : ℤ) ∧ |u| + |v| = |u - v| ∧
      IsLeast {C : ℤ | ∃ a b : ℤ, (p : ℤ) * a + (q : ℤ) * b = 1 ∧ |a| + |b| = C}
        |u - v| ∧
      IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x : UnitAddCircle, ‖x‖ ≤ C * R.readout () ⟨p, q⟩ x}
        (↑(|u - v|) : ℝ) ∧
      let x : UnitAddCircle := ((↑(|u - v|) : ℝ) / ((p : ℝ) + (q : ℝ)) : ℝ)
      x ≠ 0 ∧ ‖x‖ = (↑(|u - v|) : ℝ) / ((p : ℝ) + (q : ℝ)) ∧
        ‖p • x‖ = 1 / ((p : ℝ) + (q : ℝ)) ∧ ‖q • x‖ = 1 / ((p : ℝ) + (q : ℝ))

private theorem pairZeroFails : ¬ pairArena.Law pairZero := by
  intro law
  obtain ⟨u, v, _, _, _, _, hfactor, hne, _⟩ :=
    law (p := 1) (q := 1) Nat.one_pos Nat.one_pos (by simp)
  let x : UnitAddCircle := ((↑(|u - v|) : ℝ) / ((↑(1 : ℕ) : ℝ) + ↑(1 : ℕ)) : ℝ)
  have h := hfactor.1.2 x
  change ‖x‖ ≤ (↑(|u - v|) : ℝ) * 0 at h
  rw [mul_zero, norm_le_zero_iff] at h
  exact hne h

private theorem pairDepends : ObservationalDependence pairSignature pairActual := by
  intro _
  obtain ⟨u, v, _, _, _, _, _, _, _, hp, _⟩ :=
    coprime_pair_sharp_inverse_factor (p := 1) (q := 1) Nat.one_pos Nat.one_pos (by simp)
  let x : UnitAddCircle := ((↑(|u - v|) : ℝ) / ((↑(1 : ℕ) : ℝ) + ↑(1 : ℕ)) : ℝ)
  refine ⟨⟨1, 1⟩, x, 0, ?_⟩
  change max ‖(1 : ℕ) • x‖ ‖(1 : ℕ) • x‖ ≠
    max ‖(1 : ℕ) • (0 : UnitAddCircle)‖ ‖(1 : ℕ) • (0 : UnitAddCircle)‖
  rw [hp]
  norm_num

def pairEvidence : Registration pairArena (type_of% @coprime_pair_sharp_inverse_factor) where
  actual := pairActual
  bridge := Iff.rfl
  variation := ⟨@coprime_pair_sharp_inverse_factor, pairZero, pairZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity pairArena.Law
    pairActual pairZero pairZeroFails
  dependence := pairDepends

def pairAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@coprime_pair_sharp_inverse_factor) (Realization pairSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout.pairUnit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout.pairEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSignature (fun _ pq x => max ‖pq.1 • x‖ ‖pq.2 • x‖)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev tripleSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => UnitAddCircle) (fun _ => ℝ)

def tripleActual : Realization tripleSignature :=
  realize tripleSignature (fun _ _ x => max ‖3 • x‖ (max ‖5 • x‖ ‖7 • x‖)) (fun e => nomatch e)

private def tripleZero : Realization tripleSignature :=
  realize tripleSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev tripleArena : Arena where
  signature := tripleSignature
  Law R :=
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x : UnitAddCircle, ‖x‖ ≤ C * R.readout () () x} 2 ∧
    IsLeast {C : ℤ | ∃ a b c : ℤ, 3 * a + 5 * b + 7 * c = 1 ∧ |a| + |b| + |c| = C} 3 ∧
    let x : UnitAddCircle := ((2 : ℝ) / 5 : ℝ)
    x ≠ 0 ∧ ‖x‖ = 2 / 5 ∧ ‖3 • x‖ = 1 / 5 ∧ ‖5 • x‖ = 0 ∧ ‖7 • x‖ = 1 / 5

private theorem tripleZeroFails : ¬ tripleArena.Law tripleZero := by
  intro law
  have h := law.1.1.2 (↑((2 : ℝ) / 5) : UnitAddCircle)
  change ‖(↑((2 : ℝ) / 5) : UnitAddCircle)‖ ≤ (2 : ℝ) * 0 at h
  rw [law.2.2.2.1] at h
  norm_num at h

private theorem tripleDepends : ObservationalDependence tripleSignature tripleActual := by
  intro _
  obtain ⟨_, _, _, _, h₃, h₅, h₇⟩ := three_five_seven_sharp_inverse_factor
  let x : UnitAddCircle := ((2 : ℝ) / 5 : ℝ)
  refine ⟨(), x, 0, ?_⟩
  change max ‖3 • x‖ (max ‖5 • x‖ ‖7 • x‖) ≠
    max ‖3 • (0 : UnitAddCircle)‖ (max ‖5 • (0 : UnitAddCircle)‖ ‖7 • (0 : UnitAddCircle)‖)
  rw [h₃, h₅, h₇]
  norm_num

def tripleEvidence : Registration tripleArena (type_of% three_five_seven_sharp_inverse_factor) where
  actual := tripleActual
  bridge := Iff.rfl
  variation := ⟨three_five_seven_sharp_inverse_factor, tripleZero, tripleZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity tripleArena.Law
    tripleActual tripleZero tripleZeroFails
  dependence := tripleDepends

def tripleAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    three_five_seven_sharp_inverse_factor (Realization tripleSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout.tripleUnit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout.tripleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨tripleArena⟩
  objectArena := .source ⟨tripleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tripleArena ⟨tripleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tripleSignature (fun _ _ x => max ‖3 • x‖ (max ‖5 • x‖ ‖7 • x‖))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout
