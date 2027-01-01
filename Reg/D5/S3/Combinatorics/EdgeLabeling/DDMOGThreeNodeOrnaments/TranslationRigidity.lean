import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.FinCases

/-! Actual base-order input controls the shifted signed sum; erasing it on the
coefficient side destroys the identity even for a constant three-position row. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity

open _root_.D5.S3.Combinatorics.EdgeLabeling
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open Finset
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law Q := ∀ {p L : ℕ} [NeZero L] (n : ℕ) (o : Positions p L → ℤ) (a : ℤ),
    sideSum n o a = (Q.readout () () n : ℤ) * ((signedOffsets o a).card : ℤ) + sideSum 0 o a

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law (p := 1) (L := 3) 1 (fun _ => 0) 0
  change sideSum 1 (fun _ : Positions 1 3 => 0) 0 =
    (0 : ℤ) * ((signedOffsets (fun _ : Positions 1 3 => 0) 0).card : ℤ) +
      sideSum 0 (fun _ : Positions 1 3 => 0) 0 at h
  exact (by decide : ¬ sideSum 1 (fun _ : Positions 1 3 => 0) 0 =
    (0 : ℤ) * ((signedOffsets (fun _ : Positions 1 3 => 0) 0).card : ℤ) +
      sideSum 0 (fun _ : Positions 1 3 => 0) 0) h

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(), 0, 1, by decide⟩

def affineFamily : Registration arena (type_of% @sideSum_affine) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sideSum_affine, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def affineRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sideSum_affine) (Realization signature) Unit Unit where
  unitName := .str ``sideSum_affine "__information_unit"
  realizationName := ``affineFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨affineFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace Rows

private def row : Positions 1 4 → ℤ := fun x => (![1, 3, 2, 4] : Fin 4 → ℤ) x.2

private theorem row_consecutive : IsConsecutiveLabeling row := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ _
    fin_cases i; fin_cases j <;> decide
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    have hk : i = k := Subsingleton.elim _ _
    subst k
    fin_cases j <;> fin_cases l <;> simp_all [row]
  · intro z hz
    have h : 1 ≤ z ∧ z ≤ 4 := by simpa [Set.mem_Icc, Positions] using hz
    have hz : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨(0,0), Set.mem_univ _, by decide⟩
    · exact ⟨(0,2), Set.mem_univ _, by decide⟩
    · exact ⟨(0,1), Set.mem_univ _, by decide⟩
    · exact ⟨(0,3), Set.mem_univ _, by decide⟩

private theorem row_magnitudes : magnitudes row = {1} := by decide

private theorem row_stable : StableRows 1 row := by
  refine ⟨row_consecutive, by rw [row_magnitudes]; decide, ?_⟩
  intro a ha
  have h : a = 1 := by simpa [row_magnitudes] using ha
  subst a
  decide

private theorem row_fit (n : ℕ) (hn : 1 ≤ n) : ∀ a ∈ magnitudes row, a ≤ (n : ℤ) := by
  intro a ha
  have h : a = 1 := by simpa [row_magnitudes] using ha
  omega

private theorem row_at (n : ℕ) (hn : 1 ≤ n) : CycleLabelAt 1 n row :=
  cycleLabelAt_of_stable row_stable (row_fit n hn)

private theorem zero_not_consecutive : ¬ IsConsecutiveLabeling (fun _ : Positions 1 4 => (0 : ℤ)) := by
  intro h
  have hz := h.mapsTo (Set.mem_univ (0,0))
  simp [Positions] at hz

private def baseLabel (n : ℕ) (x : Fin n) : ℤ := (x.val : ℤ) + 1
private theorem base1 : IsDDMLabeling (⊥ : Digraph (Fin 1)) (baseLabel 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, 0, ?_⟩
  · intro i _; fin_cases i; decide
  · intro i _ j _ _; exact Subsingleton.elim _ _
  · intro z hz
    have h : z = 1 := by simp at hz; omega
    exact ⟨0, Set.mem_univ _, by simp [baseLabel, h]⟩
  · intro i; simp [weight]
private theorem base2 : IsDDMLabeling (⊥ : Digraph (Fin 2)) (baseLabel 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, 0, ?_⟩
  · intro i _; fin_cases i <;> decide
  · intro i _ j _ h
    fin_cases i <;> fin_cases j <;> simp_all [baseLabel]
  · intro z hz
    have h : z = 1 ∨ z = 2 := by simp [Set.mem_Icc] at hz; omega
    rcases h with rfl | rfl
    · exact ⟨0, Set.mem_univ _, by decide⟩
    · exact ⟨1, Set.mem_univ _, by decide⟩
  · intro i; simp [weight]
private theorem baseAsymm (n : ℕ) : Std.Asymm (⊥ : Digraph (Fin n)).Adj :=
  asymm_def.mpr (by simp)

private abbrev RowParams := Σ _ : ℕ, ℕ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature RowParams
    (fun p => Positions p.1 p.2 → ℤ) (fun p => Positions p.1 p.2 → ℤ)
private def actual : Realization signature :=
  realize signature (fun _ _ o => o) (fun e => nomatch e)
private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)
private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1,4⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  intro h
  exact (by decide : (0 : ℤ) ≠ 1) (congrFun h (0,0))

namespace TwoOrders

private abbrev arena : Arena where
  signature := signature
  Law Q := ∀ {p L : ℕ} [NeZero L] {s n₁ n₂ : ℕ} {o : Positions p L → ℤ},
      n₁ ≠ n₂ → CycleLabelAt s n₁ o → CycleLabelAt s n₂ o →
      StableRows s (Q.readout () ⟨p,L⟩ o)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law (n₁ := 1) (n₂ := 2) (by decide) (row_at 1 le_rfl) (row_at 2 (by decide))
  exact zero_not_consecutive h.1

def family : Registration arena (type_of% @stable_of_two_orders) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_of_two_orders, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_of_two_orders) (Realization signature) Unit Unit where
  unitName := .str ``stable_of_two_orders "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ o => o) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TwoOrders

namespace Fitting

private abbrev arena : Arena where
  signature := signature
  Law Q := ∀ {p L : ℕ} [NeZero L] {s n : ℕ} {o : Positions p L → ℤ},
      StableRows s o → (∀ a ∈ magnitudes o, a ≤ (n : ℤ)) →
      CycleLabelAt s n (Q.readout () ⟨p,L⟩ o)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law row_stable (row_fit 1 le_rfl)
  exact zero_not_consecutive h.1

def family : Registration arena (type_of% @cycleLabelAt_of_stable) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cycleLabelAt_of_stable, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cycleLabelAt_of_stable) (Realization signature) Unit Unit where
  unitName := .str ``cycleLabelAt_of_stable "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ o => o) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fitting

namespace IffOrders

private abbrev arena : Arena where
  signature := signature
  Law Q := ∀ {p L : ℕ} [NeZero L] {s : ℕ} (o : Positions p L → ℤ),
      StableRows s (Q.readout () ⟨p,L⟩ o) ↔
      ∃ n₁ n₂ : ℕ, n₁ ≠ n₂ ∧ CycleLabelAt s n₁ o ∧ CycleLabelAt s n₂ o

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law row).mpr ⟨1, 2, by decide, row_at 1 le_rfl, row_at 2 (by decide)⟩
  exact zero_not_consecutive h.1

def family : Registration arena (type_of% @stable_iff_two_orders) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_iff_two_orders, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_iff_two_orders) (Realization signature) Unit Unit where
  unitName := .str ``stable_iff_two_orders "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ o => o) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IffOrders

namespace Attachment

private abbrev arena : Arena where
  signature := signature
  Law Q := ∀ {p L : ℕ} [NeZero L] {V : Type} [Fintype V] {s : ℕ}
      {G : Digraph V} {g : V → ℤ}, 3 ≤ L → Std.Asymm G.Adj → IsDDMLabeling G g →
      ∀ {o : Positions p L → ℤ}, StableRows s o →
      (∀ a ∈ magnitudes o, a ≤ (Fintype.card V : ℤ)) →
      UnshiftedAttachment s G g (cycles p L)
        (shiftedLabels (Fintype.card V) (Q.readout () ⟨p,L⟩ o))

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law (by decide : 3 ≤ 4) (baseAsymm 1) base1 row_stable
    (by simpa using row_fit 1 le_rfl)
  have bad := h.1.mapsTo (Set.mem_univ (0,0))
  change (1 : ℤ) ∈ Set.Icc 2 5 at bad
  exact (by decide : ¬ ((1 : ℤ) ∈ Set.Icc 2 5)) bad

def family : Registration arena (type_of% @attachment_of_stable) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@attachment_of_stable, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attachment_of_stable) (Realization signature) Unit Unit where
  unitName := .str ``attachment_of_stable "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ o => o) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attachment

namespace TwoAttachments

private abbrev arena : Arena where
  signature := signature
  Law Q := ∀ {p L : ℕ} [NeZero L] {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
      {s : ℕ} {G₁ : Digraph V₁} {G₂ : Digraph V₂} {g₁ : V₁ → ℤ} {g₂ : V₂ → ℤ},
      3 ≤ L → Std.Asymm G₁.Adj → Std.Asymm G₂.Adj →
      IsDDMLabeling G₁ g₁ → IsDDMLabeling G₂ g₂ → Fintype.card V₁ ≠ Fintype.card V₂ →
      ∀ {o : Positions p L → ℤ},
        UnshiftedAttachment s G₁ g₁ (cycles p L) (shiftedLabels (Fintype.card V₁) o) →
        UnshiftedAttachment s G₂ g₂ (cycles p L) (shiftedLabels (Fintype.card V₂) o) →
        StableRows s (Q.readout () ⟨p,L⟩ o)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h₁ := attachment_of_stable (by decide : 3 ≤ 4) (baseAsymm 1) base1 row_stable
    (by simpa using row_fit 1 le_rfl)
  have h₂ := attachment_of_stable (by decide : 3 ≤ 4) (baseAsymm 2) base2 row_stable
    (by simpa using row_fit 2 (by decide))
  have h := law (by decide : 3 ≤ 4) (baseAsymm 1) (baseAsymm 2) base1 base2
    (by decide) h₁ h₂
  exact zero_not_consecutive h.1

def family : Registration arena (type_of% @stable_of_two_attachments) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_of_two_attachments, erased, erased_fails⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_of_two_attachments) (Realization signature) Unit Unit where
  unitName := .str ``stable_of_two_attachments "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ o => o) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg"]
      stateBinder := 18
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TwoAttachments

end Rows

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
