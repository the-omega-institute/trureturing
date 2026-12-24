import D5.S3.Geometry.FiniteGeometry.PolarityAbsolutePoints
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the line assigned to a point in the counts of absolute points. -/

namespace Reg.D5.S3.Geometry.FiniteGeometry.PolarityAbsolutePoints

open _root_.D5.S3.Geometry.FiniteGeometry.PolarityAbsolutePoints
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open Configuration LeanInformationAudit

noncomputable section

universe u v

private abbrev Params := Σ P : Type u, Σ L : Type v, P → L

private abbrev lineSignature := signature Params.{u, v} (fun p => p.1) (fun p => p.2.1)

private def actual : Realization lineSignature.{u, v} :=
  realize lineSignature (fun _ p x => p.2.2 x) (fun e => nomatch e)

private abbrev Pt := ULift.{u} (Fin 7)
private abbrev Ln := ULift.{v} (Fin 7)

/-- The plane of order two from the difference set `{0, 1, 3}` modulo seven. -/
private def meets (a b : Fin 7) : Prop := a + b = 0 ∨ a + b = 1 ∨ a + b = 3

private instance (a b : Fin 7) : Decidable (meets a b) := by unfold meets; infer_instance

private instance incidence : Membership Pt.{u} Ln.{v} := ⟨fun l p => meets p.down l.down⟩

private theorem common : ∀ l m : Fin 7, ∃ p, meets p l ∧ meets p m := by decide

private theorem meets_comm : ∀ a b : Fin 7, meets a b → meets b a := by decide

private theorem exists_off : ∀ p : Fin 7, ∃ l, ¬ meets p l := by decide

private instance seven : ProjectivePlane Pt.{u} Ln.{v} where
  exists_point l := by
    obtain ⟨p, hp⟩ := (by decide : ∀ l : Fin 7, ∃ p, ¬ meets p l) l.down
    exact ⟨⟨p⟩, hp⟩
  exists_line p := by
    obtain ⟨l, hl⟩ := exists_off p.down
    exact ⟨⟨l⟩, hl⟩
  eq_or_eq {p₁ p₂ l₁ l₂} h₁ h₂ h₃ h₄ :=
    ((by decide : ∀ p₁ p₂ l₁ l₂ : Fin 7, meets p₁ l₁ → meets p₂ l₁ → meets p₁ l₂ →
      meets p₂ l₂ → p₁ = p₂ ∨ l₁ = l₂) _ _ _ _ h₁ h₂ h₃ h₄).imp ULift.ext_iff.mpr
      ULift.ext_iff.mpr
  mkPoint {l m} _ := ⟨(common l.down m.down).choose⟩
  mkPoint_ax {l m} _ := (common l.down m.down).choose_spec
  mkLine {p q} _ := ⟨(common p.down q.down).choose⟩
  mkLine_ax {p q} _ := (common p.down q.down).choose_spec.imp (meets_comm _ _) (meets_comm _ _)
  exists_config := ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨6⟩, ⟨2⟩, by
    change ¬ meets 0 6 ∧ ¬ meets 0 2 ∧ ¬ meets 1 3 ∧ meets 1 6 ∧ meets 1 2 ∧
      ¬ meets 2 3 ∧ meets 2 6 ∧ ¬ meets 2 2
    decide⟩

private theorem order_seven : ProjectivePlane.order Pt.{u} Ln.{v} = 2 := by
  have h := ProjectivePlane.card_points Pt.{u} Ln.{v}
  rw [Fintype.card_ulift, Fintype.card_fin] at h
  nlinarith

private def line (p : Pt.{u}) : Ln.{v} := ⟨p.down⟩

private theorem line_comm (p q : Pt.{u}) (h : p ∈ line.{u, v} q) : q ∈ line.{u, v} p :=
  meets_comm _ _ h

private def off (p : Pt.{u}) : Ln.{v} := ⟨(exists_off p.down).choose⟩

open scoped Classical in
/-- On the plane of order two, replace the assigned line by one that avoids the point. -/
private def avoiding : Realization lineSignature.{u, v} :=
  realize lineSignature (fun _ p x =>
    if h : p.1 = Pt.{u} ∧ p.2.1 = Ln.{v} then cast h.2.symm (off (cast h.1 x)) else p.2.2 x)
    (fun e => nomatch e)

private theorem avoiding_apply (p : Pt.{u}) :
    (avoiding.{u, v}.readout () ⟨Pt, Ln, line⟩ p : Ln.{v}) = off p :=
  dite_eq_left (⟨rfl, rfl⟩ : Pt.{u} = Pt.{u} ∧ Ln.{v} = Ln.{v})

private theorem avoiding_card : Nat.card {p : Pt.{u} // p ∈
    (avoiding.{u, v}.readout () ⟨Pt, Ln, line⟩ p : Ln.{v})} = 0 := by
  have : IsEmpty {p : Pt.{u} // p ∈
      (avoiding.{u, v}.readout () ⟨Pt, Ln, line⟩ p : Ln.{v})} := ⟨fun ⟨p, hp⟩ => by
    rw [avoiding_apply] at hp
    exact (exists_off p.down).choose_spec hp⟩
  exact Nat.card_of_isEmpty

private theorem dependence : ObservationalDependence lineSignature.{u, v} actual := by
  intro _
  refine ⟨⟨Pt, Ln, line⟩, ⟨0⟩, ⟨1⟩, fun h => ?_⟩
  have h1 : (⟨0⟩ : Ln.{v}) = ⟨1⟩ := h
  have h2 : (0 : Fin 7) = 1 := congrArg ULift.down h1
  revert h2
  decide

private abbrev correlationArena : Arena where
  signature := lineSignature.{u, v}
  Law R := ∀ {P : Type u} {L : Type v} [Membership P L] [ProjectivePlane P L] [Finite P]
    (φ ψ : P → L), (∀ p q, p ∈ φ q → q ∈ ψ p) →
    (ProjectivePlane.order P L : ℤ) ∣
      ((Nat.card {p // p ∈ (R.readout () ⟨P, L, φ⟩ p : L)} : ℤ) - 1) ^ 2

private theorem correlation_rejected : ¬ correlationArena.{u, v}.Law avoiding := by
  intro h
  have h1 := h (P := Pt.{u}) (L := Ln.{v}) line line line_comm
  rw [avoiding_card, order_seven] at h1
  revert h1
  decide

def correlationSource : Registration correlationArena.{u, v}
    (type_of% @correlation_absolute_point_count.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨correlation_absolute_point_count, avoiding, correlation_rejected⟩
  sensitivity := sensitivity correlationArena.Law actual avoiding correlation_rejected
  dependence := dependence

def correlationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@correlation_absolute_point_count.{u, v}) (Realization lineSignature.{u, v}) Unit Unit where
  unitName := .str ``correlation_absolute_point_count "audit"
  realizationName := ``correlationSource
  realizationSource := none
  generated := false
  arena := .source ⟨correlationArena⟩
  objectArena := .source ⟨correlationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source correlationArena ⟨correlationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lineSignature (fun _ p x => p.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.PolarityAbsolutePoints
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg",
        "fn", "arg", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev polarityArena : Arena where
  signature := lineSignature.{u, v}
  Law R := ∀ {P : Type u} {L : Type v} [Membership P L] [ProjectivePlane P L] [Finite P]
    (φ : P → L), (∀ p q, p ∈ φ q → q ∈ φ p) →
    (¬ IsSquare (ProjectivePlane.order P L) →
      Nat.card {p // p ∈ (R.readout () ⟨P, L, φ⟩ p : L)} = ProjectivePlane.order P L + 1) ∧
      ∀ s, ProjectivePlane.order P L = s ^ 2 →
        ∃ k, Nat.card {p // p ∈ φ p} = s ^ 2 + 1 + 2 * k * s ∧ 2 * k + s ≤ s ^ 2

private theorem polarity_rejected : ¬ polarityArena.{u, v}.Law avoiding := by
  intro h
  have h1 := (h (P := Pt.{u}) (L := Ln.{v}) line line_comm).1 (by
    rw [order_seven]
    rintro ⟨r, hr⟩
    have : r ≤ 2 := by nlinarith
    interval_cases r <;> omega)
  rw [avoiding_card] at h1
  omega

def polaritySource : Registration polarityArena.{u, v}
    (type_of% @absolute_point_count.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨absolute_point_count, avoiding, polarity_rejected⟩
  sensitivity := sensitivity polarityArena.Law actual avoiding polarity_rejected
  dependence := dependence

def polarityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@absolute_point_count.{u, v}) (Realization lineSignature.{u, v}) Unit Unit where
  unitName := .str ``absolute_point_count "audit"
  realizationName := ``polaritySource
  realizationSource := none
  generated := false
  arena := .source ⟨polarityArena⟩
  objectArena := .source ⟨polarityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source polarityArena ⟨polaritySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lineSignature (fun _ p x => p.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.PolarityAbsolutePoints
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body",
        "fn", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.FiniteGeometry.PolarityAbsolutePoints
