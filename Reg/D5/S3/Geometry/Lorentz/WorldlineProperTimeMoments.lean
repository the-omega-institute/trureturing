import D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments

noncomputable section

universe u

private abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ s => Real.sqrt (1 - s)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (m : E) (s : ℝ),
    (∀ h : ℝ, (‖m‖ ^ 2 ≤ s ∧ s ≤ 1 ∧ lower ‖m‖ s ≤ h ∧ h ≤ R.readout () () s) ↔
      ∃ e : E, ‖e‖ = 1 ∧ ∃ p : List (ℝ × E), p.length ≤ 5 ∧ Causal p ∧
        (∀ z ∈ p, 0 < z.1 ∧ ∃ r : ℝ, z.2 = r • e) ∧
        weightedSum p id = m ∧ weightedSum p (fun v => ‖v‖ ^ 2) = s ∧ properTime p = h) ∧
    ((∃ p : List (ℝ × E), Causal p ∧ weightedSum p id = m ∧
        weightedSum p (fun v => ‖v‖ ^ 2) = s) ↔ ‖m‖ ^ 2 ≤ s ∧ s ≤ 1) ∧
    (‖m‖ ^ 2 ≤ s → s ≤ 1 → lower ‖m‖ s ≤ Real.sqrt (1 - s)) ∧
    ∀ p : List (ℝ × E), Causal p → weightedSum p id = m →
      weightedSum p (fun v => ‖v‖ ^ 2) = s →
      lower ‖m‖ s ≤ properTime p ∧ properTime p ≤ Real.sqrt (1 - s) ∧
      (properTime p = Real.sqrt (1 - s) ↔ ∀ z ∈ p, 0 < z.1 → ‖z.2‖ ^ 2 = s) ∧
      (properTime p = lower ‖m‖ s ↔ ∀ z ∈ p, 0 < z.1 →
        if ‖m‖ ≤ s then ‖z.2‖ = 0 ∨ ‖z.2‖ = 1 else
          (‖z.2‖ = (‖m‖ - s) / (1 - ‖m‖) ∨ ‖z.2‖ = 1) ∧
          z.2 = ‖z.2‖ • NormedSpace.normalize m)

private instance liftInner : InnerProductSpace ℝ (ULift.{u} ℝ) where
  __ := (inferInstance : NormedSpace ℝ (ULift.{u} ℝ))
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℝ) x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let m : ULift.{u} ℝ := 0
  have hw := ((properTime_moments m 0).1 1).mp (by norm_num [m, lower])
  have hbad := ((h m 0).1 1).mpr hw
  have himpossible : (1 : ℝ) ≤ -1 := hbad.2.2.2
  norm_num at himpossible

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change Real.sqrt (1 - 0) ≠ Real.sqrt (1 - 1)
  norm_num

def source : Registration arena.{u} (type_of% @properTime_moments.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@properTime_moments.{u}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@properTime_moments.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments.properTime_moments.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => Real.sqrt (1 - s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Direction

private abbrev signature : Signature where
  Params := Σ E : Type u, NormedAddCommGroup E
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p m => @norm p.1 p.2.toNorm m) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {E : Type u} [inst : NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (m : E), ∃ e : E, ‖e‖ = 1 ∧ R.readout () ⟨E, inst⟩ m • e = m

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨e, _, he⟩ := law (ULift.up (1 : ℝ) : ULift.{u} ℝ)
  change (0 : ℝ) • e = ULift.up (1 : ℝ) at he
  have h := congrArg ULift.down he
  simpa using h

def source : Registration arena.{u} (type_of% @direction.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@direction.{u}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨⟨ULift.{u} ℝ, inferInstance⟩, ULift.up 0, ULift.up 1, ?_⟩
    change ‖(0 : ℝ)‖ ≠ ‖(1 : ℝ)‖
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@direction.{u}) (Realization signature.{u}) (Type u) Unit where
  unitName := `D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments.direction.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments.Direction.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p m => @norm p.1 p.2.toNorm m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Direction

end
end Reg.D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments
