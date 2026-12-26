import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.WeightClasses
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of row holonomies and of the number of classes in the classification theorems. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.WeightClasses

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open _root_.D5.S3.LatticeGauge.KleinGrid.GaugeForm
open _root_.D5.S3.LatticeGauge.KleinGrid.WeightClasses
open private refHor_ref from D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open private exists_klein_weight exists_torus_weight from D5.S3.LatticeGauge.KleinGrid.WeightClasses

/-- The reference weight on `K_{2,2}`, which is a real weight. -/
private noncomputable def refSigns :
    {s : KleinFluxWeight 2 2 // ∀ u v, s.hor u v ∈ signs ∧ s.ver u v ∈ signs} :=
  ⟨refWeight 2 2 (by decide), refHor_ref 2⟩

/-- The reference weight on the `2 × 2` torus, which is a real weight. -/
private noncomputable def refTorusSigns :
    {s : TorusFluxWeight 2 2 // ∀ u v, s.hor u v ∈ signs ∧ s.ver u v ∈ signs} :=
  ⟨refTorusWeight 2 2 (by decide), refHor_ref 2⟩

namespace KleinClasses

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : Set ℂ, Σ _ : ℕ, ℕ) (fun p => {s : KleinFluxWeight p.2.1 p.2.2 // ∀ u v,
        s.hor u v ∈ p.1 ∧ s.ver u v ∈ p.1}) (fun _ => ℂ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨_, n, _⟩ s => rowHol n s.1.hor 0) (fun e => nomatch e)

/-- The product along row `0` is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (S : Set ℂ) [IsPhaseGroup S] (n m : ℕ) [NeZero n] [NeZero m],
    (∀ (s : KleinFluxWeight n m) (v : ℤ),
      rowHol n s.hor v = (-1) ^ ((n : ℤ) * v) * rowHol n s.hor 0) ∧
    ∃ e : Quotient (kleinSetoid S n m) ≃ {h : S // (h : ℂ) ^ 2 = (-1) ^ (n * m)} × S,
      ∀ s, ((e (Quotient.mk _ s)).1 : ℂ) = R.readout () ⟨S, n, m⟩ s ∧
        ((e (Quotient.mk _ s)).2 : ℂ) = colHol m s.1.ver

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨-, e, he⟩ := law signs 2 2
  have h1 := (e (Quotient.mk _ refSigns)).1.2
  rw [(he refSigns).1] at h1
  norm_num [rejected, realize] at h1

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨s, h1, -, h2⟩ := exists_klein_weight (n := 2) (m := 2) (S := signs) inferInstance
    (h := 1) (κ := 1) (Or.inl rfl) (by norm_num) (Or.inl rfl)
  obtain ⟨t, h3, -, h4⟩ := exists_klein_weight (n := 2) (m := 2) (S := signs) inferInstance
    (h := -1) (κ := 1) (Or.inr rfl) (by norm_num) (Or.inl rfl)
  refine ⟨⟨signs, 2, 2⟩, ⟨s, h2⟩, ⟨t, h4⟩, ?_⟩
  change rowHol 2 s.hor 0 ≠ rowHol 2 t.hor 0
  rw [h1, h3]
  norm_num

noncomputable def source : Registration arena (type_of% @klein_classes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_classes, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_classes)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_classes "__information_unit"
  realizationName := ``source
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
    (realize signature (fun _ ⟨_, n, _⟩ s => rowHol n s.1.hor 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.WeightClasses
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinClasses

namespace TorusClasses

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : Set ℂ, Σ _ : ℕ, ℕ) (fun p => {s : TorusFluxWeight p.2.1 p.2.2 // ∀ u v,
        s.hor u v ∈ p.1 ∧ s.ver u v ∈ p.1}) (fun _ => ℂ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨_, n, _⟩ s => rowHol n s.1.hor 0) (fun e => nomatch e)

/-- The product along row `0` is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (S : Set ℂ) [IsPhaseGroup S] (n m : ℕ) [NeZero n] [NeZero m],
    (Odd (n * m) → IsEmpty (TorusFluxWeight n m)) ∧
    (∀ (s : TorusFluxWeight n m) (v : ℤ),
      rowHol n s.hor v = (-1) ^ ((n : ℤ) * v) * rowHol n s.hor 0) ∧
    (Even (n * m) → ∃ e : Quotient (torusSetoid S n m) ≃ S × S,
      ∀ s, ((e (Quotient.mk _ s)).1 : ℂ) = R.readout () ⟨S, n, m⟩ s ∧
        ((e (Quotient.mk _ s)).2 : ℂ) = colHol m s.1.ver)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨e, he⟩ := (law signs 2 2).2.2 (by decide)
  have h1 := (e (Quotient.mk _ refTorusSigns)).1.2
  rw [(he refTorusSigns).1] at h1
  norm_num [rejected, realize, signs] at h1

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨s, h1, -, h2⟩ := exists_torus_weight (n := 2) (m := 2) (S := signs) inferInstance
    (by decide) (h := 1) (h' := 1) (Or.inl rfl) (Or.inl rfl)
  obtain ⟨t, h3, -, h4⟩ := exists_torus_weight (n := 2) (m := 2) (S := signs) inferInstance
    (by decide) (h := -1) (h' := 1) (Or.inr rfl) (Or.inl rfl)
  refine ⟨⟨signs, 2, 2⟩, ⟨s, h2⟩, ⟨t, h4⟩, ?_⟩
  change rowHol 2 s.hor 0 ≠ rowHol 2 t.hor 0
  rw [h1, h3]
  norm_num

noncomputable def source : Registration arena (type_of% @torus_classes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@torus_classes, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@torus_classes)
    (Realization signature) Unit Unit where
  unitName := .str ``torus_classes "__information_unit"
  realizationName := ``source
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
    (realize signature (fun _ ⟨_, n, _⟩ s => rowHol n s.1.hor 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.WeightClasses
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg",
        "body", "body", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TorusClasses

namespace CardRealClasses

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (ℕ) (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ n m => Nat.card (Quotient (kleinSetoid signs n m))) (fun e => nomatch e)

/-- The number of real classes on the Klein-bottle grid is replaced by one. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ) [NeZero n] [NeZero m],
    R.readout () n m = (if Even (n * m) then 4 else 0) ∧
    Nat.card (Quotient (torusSetoid signs n m)) = (if Even (n * m) then 4 else 0)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law 1 1).1
  norm_num [rejected, realize] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(1 : ℕ), (1 : ℕ), (2 : ℕ), ?_⟩
  change Nat.card (Quotient (kleinSetoid signs 1 1)) ≠ Nat.card (Quotient (kleinSetoid signs 1 2))
  rw [(card_real_classes 1 1).1, (card_real_classes 1 2).1]
  norm_num

noncomputable def source : Registration arena (type_of% @card_real_classes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_real_classes, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_real_classes)
    (Realization signature) Unit Unit where
  unitName := .str ``card_real_classes "__information_unit"
  realizationName := ``source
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
    (realize signature (fun _ n m =>
      Nat.card (Quotient (kleinSetoid signs n m))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.WeightClasses
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CardRealClasses

end Reg.D5.S3.LatticeGauge.KleinGrid.WeightClasses
