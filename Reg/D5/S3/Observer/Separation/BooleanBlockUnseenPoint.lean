import D5.S3.Observer.Separation.BooleanBlockUnseenPoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registrations for unseen-point inference. -/

namespace Reg.D5.S3.Observer.Separation.BooleanBlockUnseenPoint

open _root_.D5.S3.Observer.Separation.BooleanBlockUnseenPoint
open _root_.D5.S3.Observer.Separation.FixedBlockBoolean (Realized)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v w

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, I → Type v
private abbrev Word (P : Params.{u, v}) := (i : P.1) → P.2 i

set_option linter.checkUnivs false in
private abbrev pointSig := signature Params.{u, v} Word Word
private def pointActual : Realization pointSig.{u, v} :=
  realize pointSig (fun _ _ q => q) (fun e => nomatch e)
private def representative {P : Params.{u, v}} (q : Word P) : Word P :=
  Classical.choice ⟨q⟩
private def pointRejected : Realization pointSig.{u, v} :=
  realize pointSig (fun _ _ q => representative q) (fun e => nomatch e)

private abbrev Test : Params.{u, v} :=
  ⟨ULift.{u} Unit, fun _ => ULift.{v} Bool⟩

private abbrev TestLabels := ULift.{w} Bool

private def zeroPoint : Word Test.{u, v} := fun _ => ⟨false⟩

private def flip (q : Word Test.{u, v}) : Word Test.{u, v} := fun i => ⟨!(q i).down⟩

private theorem flip_ne (q : Word Test.{u, v}) : flip q ≠ q := by
  intro h
  have h' := congrArg ULift.down (congrFun h ⟨()⟩)
  change (!(q ⟨()⟩).down) = (q ⟨()⟩).down at h'
  cases hq : (q ⟨()⟩).down <;> simp [hq] at h'

private def shown : Word Test.{u, v} := representative zeroPoint

private def label : Word Test.{u, v} → TestLabels.{w} := fun _ => ⟨false⟩

private def sampleMap : Realized Test.{u, v}.2 TestLabels.{w} :=
  ⟨label, (fun _ _ => false), (fun _ => ⟨false⟩), rfl⟩

private theorem only_shown :
    ¬ (answers ({shown} : Set (Word Test.{u, v})) label shown).Nontrivial := by
  rintro ⟨a, ⟨F, hF, ha⟩, b, ⟨G, hG, hb⟩, hne⟩
  exact hne (ha.symm.trans ((hF shown rfl).trans ((hG shown rfl).symm.trans hb)))

private theorem point_dep :
    ∃ (P : pointSig.{u, v}.Params) (a b : pointSig.{u, v}.State P),
      pointActual.{u, v}.readout () P a ≠ pointActual.{u, v}.readout () P b :=
  ⟨Test, flip zeroPoint, zeroPoint, flip_ne _⟩

namespace Three

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := pointSig.{u, v}
  Law R :=
    ∀ {I : Type u} {X : I → Type v} {Y : Type w} [Nontrivial Y]
      (S : Finset ((i : I) → X i)) (L : ((i : I) → X i) → Y) (q : (i : I) → X i),
      q ∉ S → S.card ≤ 3 → ∀ F : Realized X Y, (∀ p ∈ S, F.val p = L p) →
      (answers (↑S) L (R.readout () ⟨I, X⟩ q)).Nontrivial

private theorem bad : ¬ arena.{u, v, w}.Law pointRejected.{u, v} := by
  intro H
  have hh := H (X := Test.{u, v}.2) {shown.{u, v}} label.{u, v, w} (flip shown)
    (by simpa using flip_ne shown) (by simp) sampleMap (fun _ _ => rfl)
  change (answers (↑({shown} : Finset (Word Test.{u, v}))) label shown).Nontrivial at hh
  exact only_shown (by simpa only [Finset.coe_singleton] using hh)

def source : Registration arena.{u, v, w} (type_of% @three_samples_ambiguous.{u, v, w}) where
  actual := pointActual
  bridge := Iff.rfl
  variation := ⟨@three_samples_ambiguous.{u, v, w}, pointRejected, bad⟩
  sensitivity := sensitivity arena.Law pointActual pointRejected bad
  dependence := fun _ => point_dep

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_samples_ambiguous.{u, v, w}) (Realization pointSig.{u, v}) Unit Unit where
  unitName := .str ``three_samples_ambiguous "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pointSig (fun _ _ q => q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockUnseenPoint
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Three

namespace Blocks

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := pointSig.{u, v}
  Law R :=
    ∀ {I : Type u} {X : I → Type v} {Y : Type w} [Nontrivial Y]
      {S : Set ((i : I) → X i)} {L : ((i : I) → X i) → Y} {q : (i : I) → X i},
      q ∉ S → ¬ HasForcingBlocks X → ∀ F : Realized X Y, (∀ p ∈ S, F.val p = L p) →
      (answers S L (R.readout () ⟨I, X⟩ q)).Nontrivial

private theorem bad : ¬ arena.{u, v, w}.Law pointRejected.{u, v} := by
  intro H
  have hn : ¬ HasForcingBlocks Test.{u, v}.2 := by
    rintro ⟨i, j, h, _, _⟩
    exact h (Subsingleton.elim _ _)
  have hh := H (X := Test.{u, v}.2) (S := {shown.{u, v}}) (L := label.{u, v, w}) (q := flip shown)
    (by simpa using flip_ne shown) hn sampleMap (fun _ _ => rfl)
  exact only_shown hh

def source : Registration arena.{u, v, w} (type_of% @ambiguous_without_forcing_blocks.{u, v, w}) where
  actual := pointActual
  bridge := Iff.rfl
  variation := ⟨@ambiguous_without_forcing_blocks.{u, v, w}, pointRejected, bad⟩
  sensitivity := sensitivity arena.Law pointActual pointRejected bad
  dependence := fun _ => point_dep

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ambiguous_without_forcing_blocks.{u, v, w}) (Realization pointSig.{u, v}) Unit Unit where
  unitName := .str ``ambiguous_without_forcing_blocks "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pointSig (fun _ _ q => q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockUnseenPoint
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Blocks

namespace Budget

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization sig := realize sig (fun _ _ n => n) (fun e => nomatch e)
private def rejected : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {I : Type u} {X : I → Type v} {Y : Type w} [Nontrivial Y]
      (q : (i : I) → X i) (y : Y) (k : ℕ),
      (∃ S : Finset ((i : I) → X i), S.card ≤ k ∧ q ∉ S ∧
        ∃ L : ((i : I) → X i) → Y, answers (↑S) L q = {y}) ↔
      4 ≤ R.readout () () k ∧ HasForcingBlocks X

private theorem bad : ¬ arena.{u, v, w}.Law rejected := by
  intro H
  let X : ULift.{u} (Fin 2) → Type v := fun _ => ULift.{v} (Fin 3)
  let q : (i : ULift.{u} (Fin 2)) → X i := fun _ => ⟨0⟩
  have h : HasForcingBlocks X :=
    ⟨⟨0⟩, ⟨1⟩, by decide, ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, by decide, by decide, by decide⟩, inferInstance⟩
  have y : TestLabels.{w} := ⟨false⟩
  have ha := (sharp_point_budget q y 4).2 ⟨le_rfl, h⟩
  have hr := (H q y 4).1 ha
  change 4 ≤ (0 : ℕ) ∧ HasForcingBlocks X at hr
  omega

def source : Registration arena.{u, v, w} (type_of% @sharp_point_budget.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_point_budget.{u, v, w}, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_point_budget.{u, v, w}) (Realization sig) Unit Unit where
  unitName := .str ``sharp_point_budget "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockUnseenPoint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Budget

end

end Reg.D5.S3.Observer.Separation.BooleanBlockUnseenPoint
