import D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.PinwheelCovering.TeamDensity

/-! Audit the density measurement used by the four-period covering bound. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperBound

open _root_.D5.S3.Combinatorics.PinwheelCovering
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.D5.S3.Combinatorics.PinwheelCovering.TeamDensity

namespace threshold

universe u

abbrev signature : Signature.{u + 1, u, 0, 0, 0} where
  Params := Σ α : Type u, Fintype α
  State p := p.1 → ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p periods => @density p.1 p.2 periods) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

def arena : Arena.{u + 1, u, 0, 0, 0} where
  signature := signature
  Law R := ∀ {α : Type u} [inst : Fintype α] (p : α → ℕ),
    (∀ i, 0 < p i) → (Finset.univ.image p).card ≤ 4 →
    (139 / 120 : ℚ) ≤ R.readout () ⟨α, inst⟩ p → Schedulable p

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let p : ULift.{u} (Fin 1) → ℕ := fun _ => 2
  have hcard : (Finset.univ.image p).card ≤ 4 := Finset.card_image_le.trans (by simp)
  have hbad : Schedulable p := h p (fun _ => by decide) hcard (by norm_num [rejected, realize])
  exact ScheduleReadout.constant_large
    (by simp : Fintype.card (ULift.{u} (Fin 1)) < 2) hbad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨ULift.{u} (Fin 1), inferInstance⟩, (fun _ => 1), (fun _ => 2), ?_⟩
  norm_num [actual, realize, density]

def family : Registration arena.{u} (type_of% @four_period_threshold.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fun p hp hc hd => four_period_threshold p hp hc hd, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim (α := Unit) j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_period_threshold.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.PinwheelCovering.four_period_threshold.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperBound.threshold.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end threshold

namespace exactCutoff

abbrev signature : Signature.{1, 0, 0, 0, 0} where
  Params := Σ α : Type, Fintype α
  State p := p.1 → ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature :=
  realize signature (fun _ p periods => @realDensity p.1 p.2 periods) (fun e => nomatch e)

noncomputable def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

noncomputable def arena : Arena.{1, 0, 0, 0, 0} where
  signature := signature
  Law R := IsLeast {cutoff : ℝ | ∀ {α : Type} [inst : Fintype α] (p : α → ℕ),
    (∀ i, 0 < p i) → (Finset.univ.image p).card ≤ 4 →
    cutoff ≤ R.readout () ⟨α, inst⟩ p → SchedulableOnPositiveSlots p} (139 / 120)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let p : Fin 1 → ℕ := fun _ => 2
  have hcard : (Finset.univ.image p).card ≤ 4 := Finset.card_image_le.trans (by simp)
  have hvalid := h.1
  change ∀ {α : Type} [inst : Fintype α] (p : α → ℕ),
    (∀ i, 0 < p i) → (Finset.univ.image p).card ≤ 4 →
    (139 / 120 : ℝ) ≤ rejected.readout () ⟨α, inst⟩ p → SchedulableOnPositiveSlots p at hvalid
  obtain ⟨assign, separated⟩ := hvalid p (fun _ => by decide) hcard (by norm_num [rejected, realize])
  have hgap := separated (s := ⟨1, by decide⟩) (t := ⟨2, by decide⟩)
    (by decide) (Subsingleton.elim _ _)
  change (2 : ℤ) ≤ 2 - 1 at hgap
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨Fin 1, inferInstance⟩, (fun _ => 1), (fun _ => 2), ?_⟩
  norm_num [actual, realize, realDensity]

noncomputable def family :
    Registration arena (type_of% @jalan_conjecture_eight_one_four_periods) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨jalan_conjecture_eight_one_four_periods, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro other h
      exact (h (Subsingleton.elim (α := Unit) other role)).elim
    · intro e
      exact nomatch e
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jalan_conjecture_eight_one_four_periods) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.PinwheelCovering.jalan_conjecture_eight_one_four_periods.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperBound.exactCutoff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperBound
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end exactCutoff

end Reg.D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperBound
