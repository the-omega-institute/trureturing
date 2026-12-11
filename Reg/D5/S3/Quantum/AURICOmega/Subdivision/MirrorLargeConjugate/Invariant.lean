import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Common

/-! Source-realized audit of the invariant set of the large conjugate module: the norm of the
multiplier `τ` in the hypothesis `‖τ‖ ≤ 1/3`. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Metric

/-! ### `largeConj_invariant`: the norm of `τ` -/

namespace Invariant

/-- No parameter. State: the multiplier `τ`. Observation: its norm. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

/-- The norm of the multiplier. -/
def actual : Realization family :=
  realize family (fun _ _ τ => ‖τ‖) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law R := ∀ {τ : ℂ}, R.readout () () τ ≤ 1/3 →
    (1 : ℂ) ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1 ∧
      (2 : ℂ) ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1 ∧
      (∀ s ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1,
        τ * s + 2 ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1) ∧
      (∀ s ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1,
        2 / (s + 1) ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1) ∧
      ∀ s ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1,
        1/2 ≤ s.re ∧ s.re ≤ 3 ∧ |s.im| ≤ 1 ∧ ‖s‖ ≤ 3

/-- With the constant value `0`, `τ = 1` passes the hypothesis; then `3` lies in the disc about
`2` and is sent to `5`, whose real part exceeds the bound `3` of the last clause. -/
theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨-, -, hh, -, hb⟩ := h (τ := 1) (by norm_num [rejected, realize])
  have h3 : (3 : ℂ) ∈ closedBall (11/12 : ℂ) (5/12) ∪ closedBall (2 : ℂ) 1 := by
    right
    rw [mem_closedBall, dist_eq_norm]
    have : (3 : ℂ) - 2 = 1 := by norm_num
    rw [this, norm_one]
  have := (hb _ (hh _ h3)).2.1
  norm_num at this

private theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  rw [norm_zero, norm_one]
  exact zero_ne_one

def source : Registration arena (type_of% @largeConj_invariant) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @largeConj_invariant,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@largeConj_invariant) (Realization family) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.largeConj_invariant.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate.Invariant.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Invariant

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLargeConjugate
