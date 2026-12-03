/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/SimpleProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normal subgroups and their orders in finite products of nonabelian simple groups. -/

import D5.S3.FiniteGroups.NormalSubgroupOrders.CoprimeProduct
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Normal subgroups of products of nonabelian simple groups

A nonidentity coordinate of an element of a normal subgroup produces a nontrivial
commutator supported on that coordinate. Simplicity then gives the whole factor.
-/

open scoped BigOperators commutatorElement

namespace D5.S3.FiniteGroups.NormalSubgroupOrders

set_option autoImplicit false

variable {ι : Type*} (S : ι → Type*) [∀ i, Group (S i)]

/-- The coordinate subproduct supported on the indices in `s`. -/
def coordinateSubproduct (s : Finset ι) : Subgroup (∀ i, S i) :=
  Subgroup.pi {i | i ∉ s} fun _ => ⊥

private theorem mem_coordinateSubproduct {s : Finset ι} {x : ∀ i, S i} :
    x ∈ coordinateSubproduct S s ↔ ∀ i, i ∉ s → x i = 1 := by
  simp [coordinateSubproduct, Subgroup.mem_pi]

/-- Every coordinate subproduct is normal in the full product. -/
theorem coordinateSubproduct_normal (s : Finset ι) : (coordinateSubproduct S s).Normal where
  conj_mem x hx g := by
    rw [mem_coordinateSubproduct] at hx ⊢
    intro i hi
    simp [Pi.mul_apply, Pi.inv_apply, hx i hi]

/-- Each nontrivial coordinate can be recovered from its coordinate subproduct. -/
theorem coordinateSubproduct_injective [∀ i, Nontrivial (S i)] :
    Function.Injective (coordinateSubproduct S) := by
  classical
  intro s t h
  have subset_of_eq (a b : Finset ι) (hab : coordinateSubproduct S a =
      coordinateSubproduct S b) : a ⊆ b := by
    intro i hi
    by_contra hib
    obtain ⟨x, hx⟩ := exists_ne (1 : S i)
    have hsingle : Pi.mulSingle i x ∈ coordinateSubproduct S a := by
      rw [mem_coordinateSubproduct]
      intro j hj
      exact Pi.mulSingle_eq_of_ne (fun e : j = i => hj (e.symm ▸ hi)) _
    rw [hab] at hsingle
    exact hx (by simpa using (mem_coordinateSubproduct S).mp hsingle i hib)
  exact Finset.Subset.antisymm (subset_of_eq s t h) (subset_of_eq t s h.symm)

/-- The order of a coordinate subproduct is the product of the selected factor orders. -/
theorem card_coordinateSubproduct [∀ i, Finite (S i)] (s : Finset ι) :
    Nat.card (coordinateSubproduct S s) = ∏ i ∈ s, Nat.card (S i) := by
  classical
  let e : coordinateSubproduct S s ≃ (∀ i : s, S i) :=
    { toFun := fun x i => x.val i
      invFun := fun y => ⟨fun i => if hi : i ∈ s then y ⟨i, hi⟩ else 1,
        (mem_coordinateSubproduct S).mpr fun i hi => dite_eq_right hi⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ s
        · exact dite_eq_left hi
        · exact (dite_eq_right hi).trans ((mem_coordinateSubproduct S).mp x.property i hi).symm
      right_inv := by
        intro y
        funext i
        exact dite_eq_left i.property }
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_coe_sort s (fun i => Nat.card (S i))

variable [∀ i, IsSimpleGroup (S i)]

private theorem mulSingle_mem_of_active [DecidableEq ι] (nonabelian : ∀ i, ¬ IsMulCommutative (S i))
    (N : Subgroup (∀ i, S i)) [N.Normal] (i : ι) {x : ∀ i, S i} (hx : x ∈ N)
    (hxi : x i ≠ 1) (z : S i) : Pi.mulSingle i z ∈ N := by
  have center_bot : Subgroup.center (S i) = ⊥ :=
    (Subgroup.Normal.eq_bot_or_eq_top (Subgroup.center (S i))).resolve_right
      (fun h => nonabelian i (Subgroup.center_eq_top_iff.mp h))
  have not_central : x i ∉ Subgroup.center (S i) := by
    simpa [center_bot] using hxi
  obtain ⟨y, hy⟩ := not_forall.mp (mt Subgroup.mem_center_iff.mpr not_central)
  let K := N.comap (MonoidHom.mulSingle S i)
  let : K.Normal := Subgroup.normal_comap _
  have hcomm : ⁅y, x i⁆ ∈ K := by
    change Pi.mulSingle i ⁅y, x i⁆ ∈ N
    have hsingle : Pi.mulSingle i ⁅y, x i⁆ = ⁅Pi.mulSingle i y, x⁆ := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [commutatorElement_def, Pi.mul_apply, Pi.inv_apply]
      · simp [commutatorElement_def, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hj]
    rw [hsingle]
    exact N.mul_mem ((inferInstance : N.Normal).conj_mem x hx (Pi.mulSingle i y)) (N.inv_mem hx)
  have htop : K = ⊤ := (Subgroup.Normal.eq_bot_or_eq_top K).resolve_left fun h => by
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
    exact hy hcomm
  change z ∈ K
  simp [htop]

/-- The support of a normal subgroup consists of the coordinates on which some element is
nonidentity. Each such coordinate contributes the entire simple factor. -/
theorem existsUnique_coordinateSubproduct [Finite ι] (nonabelian : ∀ i, ¬ IsMulCommutative (S i))
    (N : Subgroup (∀ i, S i)) [N.Normal] :
    ∃! s : Finset ι, coordinateSubproduct S s = N := by
  classical
  let := Fintype.ofFinite ι
  let s := Finset.univ.filter fun i => ∃ x ∈ N, x i ≠ 1
  have hs : coordinateSubproduct S s = N := by
    apply le_antisymm
    · intro x hx
      apply Subgroup.pi_mem_of_mulSingle_mem x
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨y, hy, hyi⟩ : ∃ y ∈ N, y i ≠ 1 := by simpa [s] using hi
        exact mulSingle_mem_of_active S nonabelian N i hy hyi (x i)
      · rw [(mem_coordinateSubproduct S).mp hx i hi, Pi.mulSingle_one]
        exact N.one_mem
    · intro x hx
      apply (mem_coordinateSubproduct S).mpr
      intro i hi
      by_contra hxi
      exact hi (by simpa [s] using (show ∃ y ∈ N, y i ≠ 1 from ⟨x, hx, hxi⟩))
  exact ⟨s, hs, fun t ht => coordinateSubproduct_injective S (ht.trans hs.symm)⟩

/-- Das's Problem 7.3 for finite products of finite nonabelian simple groups. -/
theorem propertyD_pi_iff_subset_order_injective [Finite ι] [∀ i, Finite (S i)]
    (nonabelian : ∀ i, ¬ IsMulCommutative (S i)) :
    PropertyD (∀ i, S i) ↔ Function.Injective (fun s : Finset ι => ∏ i ∈ s, Nat.card (S i)) := by
  constructor
  · intro hD s t hst
    apply coordinateSubproduct_injective S
    exact hD _ _ (coordinateSubproduct_normal S s) (coordinateSubproduct_normal S t)
      (by simpa only [card_coordinateSubproduct] using hst)
  · intro hinj N M hN hM hcard
    let := hN
    let := hM
    obtain ⟨s, rfl, _⟩ := existsUnique_coordinateSubproduct S nonabelian N
    obtain ⟨t, rfl, _⟩ := existsUnique_coordinateSubproduct S nonabelian M
    exact congrArg (coordinateSubproduct S)
      (hinj (by simpa only [card_coordinateSubproduct] using hcard))

end D5.S3.FiniteGroups.NormalSubgroupOrders
