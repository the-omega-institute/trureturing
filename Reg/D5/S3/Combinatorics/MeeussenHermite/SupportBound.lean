import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.MeeussenHermite.SupportBound

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.MeeussenHermite.SupportBound

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.MeeussenHermite

noncomputable section
universe u

private def triple : Multiset (ULift.{u} Unit) :=
  ULift.up () ::ₘ ULift.up () ::ₘ ULift.up () ::ₘ 0

private def pair : Multiset (ULift.{u} Unit) :=
  ULift.up () ::ₘ ULift.up () ::ₘ 0

private theorem card_pair : pair.{u}.card = 2 := rfl
private theorem card_triple : triple.{u}.card = 3 := rfl

private theorem empty_skeleton {α : Type u} [DecidableEq α] :
    IsSkeleton (∅ : Finset (Multiset α)) := by
  simp [IsSkeleton, IsExtraIdeal, skeleton]

namespace activeAxes_le_forcedAudit

abbrev signature : Signature where
  Params := Σ α : Type u, DecidableEq α
  State p := Finset (Multiset p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} [inst : DecidableEq α] [Fintype α] (K : Finset (Multiset α)),
      IsSkeleton K → R.readout () ⟨α, inst⟩ K ≤ (forcedQuadratics K).card

def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ p K => (@activeAxes p.1 p.2 K).card) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have he : IsSkeleton (∅ : Finset (Multiset (ULift.{u} Unit))) := empty_skeleton
  have h₀ := h ∅ he
  change 1 ≤ (forcedQuadratics (∅ : Finset (Multiset (ULift.{u} Unit)))).card at h₀
  simp [forcedQuadratics] at h₀

def familyRegistration : Registration arena.{u} (type_of% (@activeAxes_le_forced.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@activeAxes_le_forced, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} Unit, inferInstance⟩, ∅, {pair}, ?_⟩
    change (activeAxes (∅ : Finset (Multiset (ULift.{u} Unit)))).card ≠ (activeAxes {pair.{u}}).card
    simp [activeAxes, pair]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@activeAxes_le_forced.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.activeAxes_le_forced.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.SupportBound.activeAxes_le_forcedAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p K => (@activeAxes p.1 p.2 K).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.SupportBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end activeAxes_le_forcedAudit

namespace activeAxes_lt_cardAudit

abbrev signature : Signature where
  Params := Type u
  State p := Finset (Multiset p)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} [DecidableEq α] [Fintype α] (K : Finset (Multiset α)),
      IsSkeleton K → K.Nonempty → (activeAxes K).card < R.readout () α K

def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ K => K.card) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let K : Finset (Multiset (ULift.{u} Unit)) := {pair, triple}
  have hk : IsSkeleton K := by
    have hle : pair.{u} ≤ triple.{u} := by
      exact Multiset.le_cons_self _ _
    refine ⟨?_, Finset.ext fun x => ?_⟩
    · intro x hx
      have hx' : x = pair.{u} ∨ x = triple.{u} := by simpa [K] using hx
      have hxt : x ≤ triple.{u} := hx'.elim (fun hx => hx ▸ hle) (fun hx => hx ▸ le_rfl)
      refine ⟨hx'.elim (fun hx => hx ▸ card_pair.ge) (fun hx => hx ▸ (by decide : 2 ≤ 3)), ?_⟩
      intro y hy hy₂
      have hyt := hy.trans hxt
      have hy₃ : y.card ≤ 3 := by simpa [card_triple] using Multiset.card_le_card hyt
      by_cases h₂ : y.card = 2
      · have hye : y = pair.{u} := by
          apply Multiset.ext.mpr
          intro a
          have ha : a = ULift.up () := Subsingleton.elim _ _
          subst a
          rw [Multiset.count_eq_card.mpr (fun i _ => Subsingleton.elim _ _),
            Multiset.count_eq_card.mpr (fun i _ => Subsingleton.elim _ _), h₂, card_pair]
        simp [K, hye]
      · have hye := Multiset.eq_of_le_of_card_le hyt (by rw [card_triple]; omega)
        simp [K, hye]
    · rw [mem_skeleton]
      exact ⟨And.left, fun hx =>
        ⟨hx, triple, by simp [K], by simp [card_triple],
          (show x = pair.{u} ∨ x = triple.{u} by simpa [K] using hx).elim
            (fun he => he ▸ hle) (fun he => he ▸ le_rfl)⟩⟩
  have hnon : K.Nonempty := ⟨pair, by simp [K]⟩
  exact Nat.not_lt_zero _ (h K hk hnon)

def familyRegistration : Registration arena.{u} (type_of% (@activeAxes_lt_card.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@activeAxes_lt_card, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, ∅, {pair}, ?_⟩
    change (∅ : Finset (Multiset (ULift.{u} Unit))).card ≠ ({pair} : Finset _).card
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@activeAxes_lt_card.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.activeAxes_lt_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.SupportBound.activeAxes_lt_cardAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ K => K.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.SupportBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end activeAxes_lt_cardAudit

end

end Reg.D5.S3.Combinatorics.MeeussenHermite.SupportBound
