/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recovery of both normal subgroup factors in a product of coprime-order groups. -/

import D5.S3.FiniteGroups.SubgroupConjugacyRatio
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.Index

namespace D5.S3.FiniteGroups.NormalSubgroupOrders

open D5.S3.FiniteGroups.SubgroupConjugacyRatio (subgroupProductEquiv)

set_option autoImplicit false

/-- Das's property D: order distinguishes normal subgroups. -/
def PropertyD (G : Type*) [Group G] : Prop :=
  ∀ U V : Subgroup G, U.Normal → V.Normal → Nat.card U = Nat.card V → U = V

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

omit [Finite G] [Finite H] in
private theorem card_prod (U : Subgroup G) (V : Subgroup H) :
    Nat.card (U.prod V) = Nat.card U * Nat.card V :=
  (Nat.card_congr (U.prodEquiv V).toEquiv).trans (Nat.card_prod _ _)

omit [Finite G] [Finite H] in
private theorem left_card (coprime : (Nat.card G).Coprime (Nat.card H))
    (U : Subgroup G) (V : Subgroup H) :
    (Nat.card (U.prod V)).gcd (Nat.card G) = Nat.card U := by
  rw [card_prod, Nat.mul_comm]
  exact Nat.gcd_mul_of_coprime_of_dvd
    (coprime.symm.coprime_dvd_left (Subgroup.card_subgroup_dvd_card V))
    (Subgroup.card_subgroup_dvd_card U)

omit [Finite G] [Finite H] in
private theorem right_card (coprime : (Nat.card G).Coprime (Nat.card H))
    (U : Subgroup G) (V : Subgroup H) :
    (Nat.card (U.prod V)).gcd (Nat.card H) = Nat.card V := by
  rw [card_prod]
  exact Nat.gcd_mul_of_coprime_of_dvd
    (coprime.coprime_dvd_left (Subgroup.card_subgroup_dvd_card U))
    (Subgroup.card_subgroup_dvd_card V)

/-- Each factor of a subgroup of a coprime-order product is recovered in order by a gcd. -/
theorem coprime_projection_orders (coprime : (Nat.card G).Coprime (Nat.card H))
    (U : Subgroup (G × H)) :
    Nat.card (U.map (MonoidHom.fst G H)) = (Nat.card U).gcd (Nat.card G) ∧
    Nat.card (U.map (MonoidHom.snd G H)) = (Nat.card U).gcd (Nat.card H) := by
  have split : (U.map (MonoidHom.fst G H)).prod (U.map (MonoidHom.snd G H)) = U :=
    (subgroupProductEquiv coprime).symm_apply_apply U
  exact ⟨(left_card coprime _ _).symm.trans (congrArg (fun K : Subgroup (G × H) =>
    (Nat.card K).gcd (Nat.card G)) split),
    (right_card coprime _ _).symm.trans (congrArg (fun K : Subgroup (G × H) =>
      (Nat.card K).gcd (Nat.card H)) split)⟩

/-- Property D is preserved and reflected by products of finite groups of coprime orders. -/
theorem propertyD_prod_iff (coprime : (Nat.card G).Coprime (Nat.card H)) :
    PropertyD (G × H) ↔ PropertyD G ∧ PropertyD H := by
  constructor
  · intro hD
    constructor
    · intro U V hU hV he
      have hU' : (U.prod (⊤ : Subgroup H)).Normal := by
        let := hU
        infer_instance
      have hV' : (V.prod (⊤ : Subgroup H)).Normal := by
        let := hV
        infer_instance
      have h := hD _ _ hU' hV' (by rw [card_prod, card_prod, he])
      have hp : (U, (⊤ : Subgroup H)) = (V, ⊤) :=
        (subgroupProductEquiv coprime).symm.injective h
      exact congrArg Prod.fst hp
    · intro U V hU hV he
      have hU' : ((⊤ : Subgroup G).prod U).Normal := by
        let := hU
        infer_instance
      have hV' : ((⊤ : Subgroup G).prod V).Normal := by
        let := hV
        infer_instance
      have h := hD _ _ hU' hV' (by rw [card_prod, card_prod, he])
      have hp : ((⊤ : Subgroup G), U) = (⊤, V) :=
        (subgroupProductEquiv coprime).symm.injective h
      exact congrArg Prod.snd hp
  · rintro ⟨hG, hH⟩ U V hU hV he
    have hfst : Function.Surjective (MonoidHom.fst G H) := fun g => ⟨(g, 1), rfl⟩
    have hsnd : Function.Surjective (MonoidHom.snd G H) := fun h => ⟨(1, h), rfl⟩
    have hUcard := coprime_projection_orders coprime U
    have hVcard := coprime_projection_orders coprime V
    apply (subgroupProductEquiv coprime).injective
    exact Prod.ext
      (hG _ _ (hU.map _ hfst) (hV.map _ hfst)
        (hUcard.1.trans ((congrArg (fun n => n.gcd (Nat.card G)) he).trans hVcard.1.symm)))
      (hH _ _ (hU.map _ hsnd) (hV.map _ hsnd)
        (hUcard.2.trans ((congrArg (fun n => n.gcd (Nat.card H)) he).trans hVcard.2.symm)))

end D5.S3.FiniteGroups.NormalSubgroupOrders
