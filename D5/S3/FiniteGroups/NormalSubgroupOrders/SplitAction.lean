/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/SplitAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normal subgroup coordinates for a cyclic action with a fixed-point-free generator. -/

import D5.S3.FiniteGroups.NormalSubgroupOrders.CoprimeProduct
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.Basic

namespace D5.S3.FiniteGroups.NormalSubgroupOrders

open D5.S3.FiniteGroups.SubgroupConjugacyRatio (subgroupProductEquiv)
open MonoidHom SemidirectProduct

set_option autoImplicit false

section NormalSubgroups

variable {V A Q : Type*} [CommGroup V] [CommGroup A] [CommGroup Q]
variable (action : Q →* MulAut V)

/-- The action on the first factor extends trivially over the central factor. -/
def withCentralFactor : Q →* MulAut (V × A) where
  toFun q := (action q).prodCongr (MulEquiv.refl A)
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact Prod.ext (by change action 1 x.1 = x.1; simp) rfl
  map_mul' q r := by
    apply MulEquiv.ext
    intro x
    exact Prod.ext (by change action (q * r) x.1 = action q (action r x.1); simp) rfl

abbrev Extension := (V × A) ⋊[withCentralFactor (A := A) action] Q

private def kernelInclusion : V →* Extension (A := A) action :=
  SemidirectProduct.inl.comp {
    toFun v := (v, 1)
    map_one' := rfl
    map_mul' _ _ := Prod.ext rfl (one_mul _).symm }

private def centralComplement : A × Q →* Extension (A := A) action where
  toFun x := ⟨(1, x.1), x.2⟩
  map_one' := rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · exact Prod.ext (by change 1 = (1 : V) * action x.2 1; simp) rfl
    · rfl

private theorem mul_coordinates (x y : Extension (A := A) action) :
    (x * y).left = (x.left.1 * action x.right y.left.1, x.left.2 * y.left.2) := rfl

private theorem conjugation (x y : Extension (A := A) action) :
    x * y * x⁻¹ =
      ⟨(action x.right y.left.1 * (x.left.1 / action y.right x.left.1), y.left.2), y.right⟩ := by
  have hright : x.right * y.right * x.right⁻¹ = y.right := by
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  apply SemidirectProduct.ext
  · apply Prod.ext
    · change (x.left.1 * action x.right y.left.1) *
          action (x.right * y.right) (action x.right⁻¹ x.left.1⁻¹) = _
      change _ = action x.right y.left.1 * (x.left.1 / action y.right x.left.1)
      rw [← MulAut.mul_apply, ← map_mul, hright, map_inv, div_eq_mul_inv, mul_assoc,
        mul_left_comm x.left.1]
    · change x.left.2 * y.left.2 * x.left.2⁻¹ = y.left.2
      rw [mul_right_comm, mul_inv_cancel, one_mul]
  · exact hright

variable [Finite V]

/-- A normal subgroup splits off the fixed-point-free factor. Its other coordinates
form a subgroup of the complement, and the complement acts trivially on the quotient
of the fixed-point-free factor by its intersection with the normal subgroup. -/
private theorem normal_coordinates_aux (c : Q) (hfree : FixedPointFree (action c))
    (N : Subgroup (Extension (A := A) action)) (hN : N.Normal) :
    let U := N.comap (kernelInclusion (A := A) action)
    let B := N.comap (centralComplement (A := A) action)
    (∀ q v, v ∈ U → action q v ∈ U) ∧
      (∀ x : Extension (A := A) action, x ∈ N ↔ x.left.1 ∈ U ∧ (x.left.2, x.right) ∈ B) ∧
      (∀ z ∈ B, ∀ v : V, v / action z.2 v ∈ U) := by
  dsimp only
  let U := N.comap (kernelInclusion (A := A) action)
  let B := N.comap (centralComplement (A := A) action)
  have stable (q : Q) (v : V) (hv : v ∈ U) : action q v ∈ U := by
    have h := hN.conj_mem _ hv (inr q)
    rw [conjugation] at h
    change (SemidirectProduct.inl (action q v, 1) : Extension (A := A) action) ∈ N
    simpa [kernelInclusion] using h
  have split (x : Extension (A := A) action) (hx : x ∈ N) :
      x.left.1 ∈ U := by
    have h := hN.conj_mem x hx (inr c)
    have hconj : (inr c : Extension (A := A) action) * x * (inr c)⁻¹ =
        kernelInclusion action ((commutatorMap (action c) x.left.1)⁻¹) * x := by
      rw [conjugation]
      apply SemidirectProduct.ext
      · apply Prod.ext
        · change action c x.left.1 * (1 / action x.right 1) =
            (x.left.1 / action c x.left.1)⁻¹ * action 1 x.left.1
          simp [div_eq_mul_inv, mul_assoc]
        · exact (one_mul _).symm
      · exact (one_mul _).symm
    rw [hconj, N.mul_mem_cancel_right hx, map_inv, N.inv_mem_iff] at h
    have hsurj : Function.Surjective (fun u : U =>
        (⟨commutatorMap (action c) u, U.div_mem u.property (stable c u u.property)⟩ : U)) := by
      apply Finite.surjective_of_injective
      intro u v huv
      exact Subtype.ext (hfree.commutatorMap_injective (congrArg Subtype.val huv))
    obtain ⟨u, hu⟩ := hsurj ⟨_, h⟩
    have hu' : (u : V) = x.left.1 :=
      hfree.commutatorMap_injective (congrArg Subtype.val hu)
    exact hu' ▸ u.property
  have decomp (x : Extension (A := A) action) :
      kernelInclusion action x.left.1 * centralComplement action (x.left.2, x.right) = x := by
    apply SemidirectProduct.ext
    · exact Prod.ext (by change x.left.1 * action 1 1 = x.left.1; simp) (one_mul _)
    · exact one_mul _
  refine ⟨stable, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hx' := split x hx
      refine ⟨hx', ?_⟩
      change centralComplement action (x.left.2, x.right) ∈ N
      rw [← N.mul_mem_cancel_left (show kernelInclusion action x.left.1 ∈ N from hx'), decomp]
      exact hx
    · rintro ⟨hv, hB⟩
      exact decomp x ▸ N.mul_mem hv hB
  · intro z hz v
    have h := hN.conj_mem _ hz (kernelInclusion action v)
    have he : kernelInclusion action v * centralComplement action z *
        (kernelInclusion action v)⁻¹ =
        kernelInclusion action (v / action z.2 v) * centralComplement action z := by
      rw [conjugation]
      apply SemidirectProduct.ext
      · apply Prod.ext
        · change action 1 1 * (v / action z.2 v) = (v / action z.2 v) * action 1 1
          simp
        · exact (one_mul _).symm
      · exact (one_mul _).symm
    rwa [he, N.mul_mem_cancel_right (show centralComplement action z ∈ N from hz)] at h

variable [Finite A] [Finite Q]

/-- Normal subgroups have independent coordinates in the fixed-point-free factor,
the central factor and the acting factor when the last two have coprime orders. -/
theorem normal_coordinates (c : Q) (hfree : FixedPointFree (action c))
    (hcop : (Nat.card A).Coprime (Nat.card Q))
    (N : Subgroup (Extension (A := A) action)) (hN : N.Normal) :
    ∃ (U : Subgroup V) (C : Subgroup A) (B : Subgroup Q),
      (∀ q v, v ∈ U → action q v ∈ U) ∧
      (∀ x : Extension (A := A) action, x ∈ N ↔ x.left.1 ∈ U ∧ x.left.2 ∈ C ∧ x.right ∈ B) ∧
      (∀ q ∈ B, ∀ v : V, v / action q v ∈ U) := by
  obtain ⟨stable, split, comm⟩ := normal_coordinates_aux (A := A) action c hfree N hN
  let D := N.comap (centralComplement (A := A) action)
  let e := subgroupProductEquiv hcop
  have hD : (e D).1.prod (e D).2 = D := e.symm_apply_apply D
  refine ⟨_, (e D).1, (e D).2, stable, ?_, ?_⟩
  · intro x
    rw [split]
    change (_ ∧ (x.left.2, x.right) ∈ D) ↔ _
    exact and_congr_right fun _ => (congrArg
      (fun S : Subgroup (A × Q) => (x.left.2, x.right) ∈ S) hD.symm).to_iff
  · intro q hq v
    have hm : (1, q) ∈ D := by
      rw [← hD]
      exact ⟨(e D).1.one_mem, hq⟩
    exact comm (1, q) hm v

omit [Finite V] [Finite A] [Finite Q] in
/-- Coordinate membership describes a normal subgroup whenever the first coordinate
is invariant and contains all commutators with the chosen acting subgroup. -/
theorem normal_of_coordinates (N : Subgroup (Extension (A := A) action))
    (U : Subgroup V) (C : Subgroup A) (B : Subgroup Q)
    (stable : ∀ q v, v ∈ U → action q v ∈ U)
    (split : ∀ x : Extension (A := A) action, x ∈ N ↔ x.left.1 ∈ U ∧ x.left.2 ∈ C ∧ x.right ∈ B)
    (comm : ∀ q ∈ B, ∀ v : V, v / action q v ∈ U) :
    N.Normal := by
  constructor
  intro x hx g
  obtain ⟨hv, hc, hb⟩ := (split x).mp hx
  rw [conjugation, split]
  exact ⟨U.mul_mem (stable _ _ hv) (comm _ hb _), hc, hb⟩

omit [Finite V] [Finite A] [Finite Q] in
/-- The order of a subgroup with independent coordinates is their product. -/
theorem card_of_coordinates (N : Subgroup (Extension (A := A) action))
    (U : Subgroup V) (C : Subgroup A) (B : Subgroup Q)
    (split : ∀ x : Extension (A := A) action, x ∈ N ↔ x.left.1 ∈ U ∧ x.left.2 ∈ C ∧ x.right ∈ B) :
    Nat.card N = Nat.card U * Nat.card C * Nat.card B := by
  let e : N ≃ U × (C × B) :=
    { toFun x := (⟨x.val.left.1, ((split x).mp x.property).1⟩,
        ⟨x.val.left.2, ((split x).mp x.property).2.1⟩,
        ⟨x.val.right, ((split x).mp x.property).2.2⟩)
      invFun x := ⟨⟨(x.1.val, x.2.1.val), x.2.2.val⟩, (split _).mpr
        ⟨x.1.property, x.2.1.property, x.2.2.property⟩⟩
      left_inv x := rfl
      right_inv x := rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.mul_assoc]

end NormalSubgroups

section Orders

variable {p q f i i' t t' j j' : ℕ}

/-- Prime valuations followed by quotient and remainder recover all three exponents. -/
theorem recover_exponents (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ht : t < f) (ht' : t' < f)
    (h : p ^ (f * i + t) * q ^ j = p ^ (f * i' + t') * q ^ j') :
    i = i' ∧ t = t' ∧ j = j' := by
  have hval (a b : ℕ) :
      (p ^ a * q ^ b).factorization p = a ∧ (p ^ a * q ^ b).factorization q = b := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Finsupp.add_apply, Finsupp.add_apply]
    simp [hp.factorization_pow, hq.factorization_pow, hpq, Ne.symm hpq]
  have ha := (hval (f * i + t) j).1.symm.trans
    ((congrArg (fun n : ℕ => n.factorization p) h).trans (hval (f * i' + t') j').1)
  have hb := (hval (f * i + t) j).2.symm.trans
    ((congrArg (fun n : ℕ => n.factorization q) h).trans (hval (f * i' + t') j').2)
  have hrem := congrArg (fun n : ℕ => n % f) ha
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at hrem
  have hmul : f * i = f * i' := Nat.add_right_cancel (hrem ▸ ha)
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt ht) hmul, hrem, hb⟩

end Orders

end D5.S3.FiniteGroups.NormalSubgroupOrders
