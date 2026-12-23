/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderCohenMacaulay
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/PreorderCohenMacaulay
   mirror-E: none(waiver:symbolic-finite-preorder-proof)
   anchors: []
   utility: none
   digest: Prove Cohen–Macaulayness of preorder lattice-point posets. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.PreorderShelling
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Cohen–Macaulayness of preorder lattice-point posets

This proves the second clause of Question 4.6 of Athanasiadis and Chapoton,
*Polytopes and posets associated to preorders* (arXiv:2605.26916v1, p. 13).
The proof uses the shelling of `PreorderShelling.result`. At each facet, a
cycle below the top cardinality can be filled on its new faces using a cone
vertex outside the restriction face. The correction leaves a cycle
supported on the preceding facets. The same argument applies to each link.
-/

open Finset

namespace ShellingLinks

variable {V ι : Type*} [DecidableEq V] [LT ι]

/-- The pairwise ridge condition used in the existing pure shelling. -/
private def RidgeCondition (facet : ι → Finset V) : Prop :=
  ∀ ⦃i j⦄, i < j → ∃ k < j, ∃ v ∈ facet j, v ∉ facet i ∧
    facet k ∩ facet j = (facet j).erase v

/-- The faces enumerated by a family of facets. -/
private def IsFace (facet : ι → Finset V) (S : Finset V) : Prop :=
  ∃ i, S ⊆ facet i

private def LinkIndex (facet : ι → Finset V) (Q : Finset V) :=
  {i : ι // Q ⊆ facet i}

private instance (facet : ι → Finset V) (Q : Finset V) : LT (LinkIndex facet Q) :=
  ⟨fun i j => i.val < j.val⟩

private def linkFacet (facet : ι → Finset V) (Q : Finset V) (i : LinkIndex facet Q) : Finset V :=
  facet i.val \ Q

omit [LT ι] in
private theorem link_face_iff {facet : ι → Finset V} {Q S : Finset V} :
    IsFace (linkFacet facet Q) S ↔ Disjoint Q S ∧ IsFace facet (Q ∪ S) := by
  constructor
  · rintro ⟨i, hS⟩
    refine ⟨disjoint_left.mpr ?_, i.val, union_subset i.property ?_⟩
    · exact fun v hvQ hvS => (mem_sdiff.mp (hS hvS)).2 hvQ
    · exact fun _ hvS => (mem_sdiff.mp (hS hvS)).1
  · rintro ⟨hDisj, i, hUnion⟩
    have hQ : Q ⊆ facet i := subset_union_left.trans hUnion
    have hS : S ⊆ facet i := subset_union_right.trans hUnion
    exact ⟨⟨i, hQ⟩, fun _ hv => mem_sdiff.mpr ⟨hS hv,
      fun hvQ => disjoint_left.mp hDisj hvQ hv⟩⟩

private theorem link_ridge {facet : ι → Finset V} (hRidge : RidgeCondition facet) (Q : Finset V) :
    RidgeCondition (linkFacet facet Q) := by
  intro i j hij
  obtain ⟨k, hkj, v, hvj, hvi, hR⟩ := hRidge (show i.val < j.val from hij)
  have hvQ : v ∉ Q := fun hv => hvi (i.property hv)
  have hQk : Q ⊆ facet k := by
    intro x hxQ
    have hx : x ∈ (facet j.val).erase v :=
      mem_erase.mpr ⟨fun heq => hvQ (heq ▸ hxQ), j.property hxQ⟩
    rw [← hR] at hx
    exact (mem_inter.mp hx).1
  refine ⟨⟨k, hQk⟩, hkj, v, mem_sdiff.mpr ⟨hvj, hvQ⟩, ?_, ?_⟩
  · exact fun hv => hvi (mem_sdiff.mp hv).1
  · ext x
    change x ∈ (facet k \ Q) ∩ (facet j.val \ Q) ↔ x ∈ (facet j.val \ Q).erase v
    have hx := Finset.ext_iff.mp hR x
    simp only [mem_inter, mem_erase, mem_sdiff] at hx ⊢
    tauto

omit [LT ι] in
private theorem link_card {facet : ι → Finset V} {rank : ℕ}
    (hCard : ∀ i, (facet i).card = rank) (Q : Finset V) (i : LinkIndex facet Q) :
    (linkFacet facet Q i).card = rank - Q.card := by
  rw [linkFacet, card_sdiff_of_subset i.property, hCard]

/-- The set of vertices whose opposite ridges already occur. -/
private noncomputable def restriction (facet : ι → Finset V) (j : ι) : Finset V := by
  classical
  exact (facet j).filter fun v => ∃ i < j, facet i ∩ facet j = (facet j).erase v

/-- The faces introduced at a given step form the interval from the restriction face to the facet. -/
private theorem new_face_iff {facet : ι → Finset V} (hRidge : RidgeCondition facet)
    {j : ι} {S : Finset V} (hS : S ⊆ facet j) :
    (∀ i < j, ¬ S ⊆ facet i) ↔ restriction facet j ⊆ S := by
  classical
  constructor
  · intro hNew v hv
    obtain ⟨_, i, hij, hR⟩ := mem_filter.mp hv
    by_contra hvS
    apply hNew i hij
    intro x hx
    have hxR : x ∈ (facet j).erase v :=
      mem_erase.mpr ⟨fun heq => hvS (heq ▸ hx), hS hx⟩
    rw [← hR] at hxR
    exact (mem_inter.mp hxR).1
  · intro hRestr i hij hOld
    obtain ⟨k, hkj, v, hvj, hvi, hR⟩ := hRidge hij
    exact hvi (hOld (hRestr (mem_filter.mpr ⟨hvj, k, hkj, hR⟩)))

/-- A facet that introduces a face of strictly lower rank has a vertex outside its restriction. -/
private theorem exists_vertex_outside_restriction {facet : ι → Finset V}
    (hRidge : RidgeCondition facet) {j : ι} {S : Finset V}
    (hS : S ⊆ facet j) (hSize : S.card < (facet j).card) (hNew : ∀ i < j, ¬ S ⊆ facet i) :
    ∃ v ∈ facet j, v ∉ restriction facet j := by
  classical
  have hRS := (new_face_iff hRidge hS).mp hNew
  by_contra! h
  exact (not_le_of_gt hSize) (card_le_card fun _ hv => hRS (h _ hv))

end ShellingLinks

namespace ShellingChains

variable {V R : Type*} [LinearOrder V] [CommRing R]

/-- Sign for an insertion into an ordered face. -/
private def sign (S : Finset V) (v : V) : R :=
  (-1) ^ (S.filter (· < v)).card

private theorem sign_square (S : Finset V) (v : V) :
    (sign S v : R) * sign S v = 1 := by
  rw [sign, ← mul_pow]
  simp

private theorem sign_insert_of_lt (S : Finset V) {v w : V} (hv : v ∉ S) (h : v < w) :
    (sign (insert v S) w : R) = -sign S w := by
  unfold sign
  rw [filter_insert, ite_eq_left h, card_insert_of_notMem (fun hm => hv (mem_filter.mp hm).1),
    pow_succ, mul_neg_one]

private theorem sign_insert_of_not_lt (S : Finset V) {v w : V} (h : ¬ v < w) :
    (sign (insert v S) w : R) = sign S w := by
  simp only [sign, filter_insert, ite_eq_right h]

private theorem sign_pair (S : Finset V) {v w : V} (hv : v ∉ S) (hw : w ∉ S)
    (hne : v ≠ w) :
    (sign S v : R) * sign (insert v S) w =
      -(sign S w * sign (insert w S) v) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [sign_insert_of_lt S hv h, sign_insert_of_not_lt S h.not_gt]
    ring
  · rw [sign_insert_of_not_lt S h.not_gt, sign_insert_of_lt S hw h]
    ring

variable [Fintype V]

/-- Augmented boundary on face coefficients, extended by zero off the complex. -/
private def boundary (c : Finset V → R) (S : Finset V) : R :=
  ∑ v ∈ univ \ S, sign S v * c (insert v S)

/-- Insertion of the cone vertex with its incidence sign. -/
private def cone (v : V) (c : Finset V → R) (S : Finset V) : R :=
  if v ∈ S then sign (S.erase v) v * c (S.erase v) else 0

private theorem boundary_add (c e : Finset V → R) (S : Finset V) :
    boundary (c + e) S = boundary c S + boundary e S := by
  simp only [boundary, Pi.add_apply, mul_add, sum_add_distrib]

private theorem boundary_sub (c e : Finset V → R) (S : Finset V) :
    boundary (c - e) S = boundary c S - boundary e S := by
  simp only [boundary, Pi.sub_apply, mul_sub, sum_sub_distrib]

private theorem boundary_squared (c : Finset V → R) (S : Finset V) :
    boundary (boundary c) S = 0 := by
  let U := univ \ S
  let term (p : V × V) : R :=
    sign S p.1 * sign (insert p.1 S) p.2 * c (insert p.2 (insert p.1 S))
  let pairs := (U ×ˢ U).filter fun p => p.1 ≠ p.2
  have hExpand : boundary (boundary c) S = ∑ p ∈ pairs, term p := by
    simp only [boundary, mul_sum]
    dsimp only [pairs]
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro v _
    rw [sdiff_insert]
    have he : U.erase v = U.filter fun w => v ≠ w := by
      ext w
      simp only [mem_erase, mem_filter]
      tauto
    rw [he, sum_filter]
    simp only [term, mul_assoc]
  rw [hExpand]
  have hswap (p : V × V) (hp : p ∈ pairs) : p.swap ∈ pairs := by
    simp only [pairs, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at *
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  apply sum_involution (fun p _ => p.swap)
  · intro p hp
    have hm := mem_filter.mp hp
    have hUV := mem_product.mp hm.1
    have h1 := (mem_sdiff.mp hUV.1).2
    have h2 := (mem_sdiff.mp hUV.2).2
    simp only [term, Prod.fst_swap, Prod.snd_swap]
    rw [sign_pair S h1 h2 hm.2, insert_comm p.2 p.1]
    ring
  · intro p hp _
    exact fun hf => (mem_filter.mp hp).2 (congrArg Prod.snd hf)
  · intro p _
    exact Prod.swap_swap p
  · exact hswap

private theorem cone_identity (v : V) (c : Finset V → R) (S : Finset V) :
    boundary (cone v c) S + cone v (boundary c) S = c S := by
  by_cases hv : v ∈ S
  · let T := S.erase v
    have hvT : v ∉ T := notMem_erase v S
    have hin : insert v T = S := insert_erase hv
    let U := univ \ S
    have hvU : v ∉ U := fun hu => (mem_sdiff.mp hu).2 hv
    have hU : (univ : Finset V) \ T = insert v U := sdiff_erase (mem_univ v)
    have erase_coface (w : V) (hw : w ∈ U) : (insert w S).erase v = insert w T := by
      have hne : w ≠ v := fun h => (mem_sdiff.mp hw).2 (h ▸ hv)
      exact erase_insert_of_ne hne
    have hcone : cone v (boundary c) S =
        c S + ∑ w ∈ U, sign T v * (sign T w * c (insert w T)) := by
      simp only [cone, ite_eq_left hv]
      change sign T v * boundary c T = _
      rw [boundary, hU, sum_insert hvU, mul_add, mul_sum, ← mul_assoc, sign_square,
        one_mul, hin]
    have hbound : boundary (cone v c) S =
        -(∑ w ∈ U, sign T v * (sign T w * c (insert w T))) := by
      rw [boundary, ← sum_neg_distrib]
      apply sum_congr rfl
      intro w hw
      have hwS := (mem_sdiff.mp hw).2
      have hwT : w ∉ T := fun ht => hwS (erase_subset _ _ ht)
      have hne : w ≠ v := fun h => hwS (h ▸ hv)
      have hs : (sign (insert v T) w : R) * sign (insert w T) v =
          -(sign T v * sign T w) := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [sign_insert_of_lt T hwT h, sign_insert_of_not_lt T h.not_gt]
          ring
        · rw [sign_insert_of_lt T hvT h, sign_insert_of_not_lt T h.not_gt]
          ring
      rw [cone, ite_eq_left (mem_insert_of_mem hv), erase_coface w hw, ← mul_assoc, ← hin, hs]
      ring
    rw [hcone, hbound]
    abel
  · rw [cone, ite_eq_right hv, add_zero, boundary, sum_eq_single v]
    · simp only [cone, mem_insert_self, ite_true, erase_insert hv, ← mul_assoc, sign_square,
        one_mul]
    · intro w _ hwv
      simp [cone, mem_insert, Ne.symm hwv, hv]
    · intro hn
      exact (hn (mem_sdiff.mpr ⟨mem_univ _, hv⟩)).elim

end ShellingChains

open ShellingChains ShellingLinks

namespace ShellingVanishing

variable {V R : Type*} [LinearOrder V] [Fintype V] [CommRing R]

/-- A coefficient function concentrated on faces of one cardinality. -/
private def SupportedAt (faces : Finset V → Prop) (n : ℕ) (c : Finset V → R) : Prop :=
  ∀ S, c S ≠ 0 → S.card = n ∧ faces S

omit [LinearOrder V] [Fintype V] in
private theorem add_supported {P : Finset V → Prop} {n : ℕ} {c e : Finset V → R}
    (hc : SupportedAt P n c) (he : SupportedAt P n e) : SupportedAt P n (c + e) := by
  intro S hn
  by_cases h : c S = 0
  · exact he S (by simpa [h] using hn)
  · exact hc S h

private theorem boundary_support {P : Finset V → Prop} {n : ℕ} {c : Finset V → R}
    (hd : ∀ ⦃S T⦄, S ⊆ T → P T → P S) (hc : SupportedAt P n c)
    {S : Finset V} (hn : boundary c S ≠ 0) : S.card + 1 = n ∧ P S := by
  classical
  have existsTerm : ∃ v ∈ univ \ S, c (insert v S) ≠ 0 := by
    by_contra! h
    apply hn
    unfold boundary
    exact sum_eq_zero fun v hv => by rw [h v hv, mul_zero]
  obtain ⟨v, hv, hcoeff⟩ := existsTerm
  have hc' := hc _ hcoeff
  exact ⟨(card_insert_of_notMem (mem_sdiff.mp hv).2).symm.trans hc'.1,
    hd (subset_insert _ _) hc'.2⟩

private def prefixFace {m : ℕ} (facet : Fin m → Finset V) (k : ℕ) (S : Finset V) : Prop :=
  ∃ i : Fin m, i.val < k ∧ S ⊆ facet i

omit [LinearOrder V] [Fintype V] in
private theorem prefix_mono {m k l : ℕ} {facet : Fin m → Finset V} {S : Finset V}
    (hkl : k ≤ l) (h : prefixFace facet k S) : prefixFace facet l S :=
  let ⟨i, hi, hS⟩ := h
  ⟨i, hi.trans_le hkl, hS⟩

omit [LinearOrder V] [Fintype V] in
private theorem prefix_downward {m k : ℕ} {facet : Fin m → Finset V} {S T : Finset V}
    (hST : S ⊆ T) (hT : prefixFace facet k T) : prefixFace facet k S :=
  let ⟨i, hi, hTi⟩ := hT
  ⟨i, hi, hST.trans hTi⟩

omit [LinearOrder V] [Fintype V] in
private theorem prefix_succ {m k : ℕ} {facet : Fin m → Finset V} (hk : k < m) (S : Finset V) :
    prefixFace facet (k + 1) S ↔ prefixFace facet k S ∨ S ⊆ facet ⟨k, hk⟩ := by
  constructor
  · rintro ⟨i, hi, hS⟩
    by_cases hlt : i.val < k
    · exact Or.inl ⟨i, hlt, hS⟩
    · have hEq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
      exact Or.inr (hEq ▸ hS)
  · rintro (h | h)
    · exact prefix_mono (Nat.le_succ _) h
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self _, h⟩

/-- Every augmented cycle in a pure shelling bounds below the top cardinality. -/
private theorem prefix_vanishing {m rank n : ℕ} {facet : Fin m → Finset V}
    (hRidge : RidgeCondition facet) (hCard : ∀ i, (facet i).card = rank) (hn : n < rank)
    (k : ℕ) (hk : k ≤ m) (c : Finset V → R) (hc : SupportedAt (prefixFace facet k) n c)
    (hCycle : ∀ S, boundary c S = 0) :
    ∃ pre : Finset V → R, SupportedAt (prefixFace facet k) (n + 1) pre ∧
      ∀ S, boundary pre S = c S := by
  classical
  induction k generalizing c with
  | zero =>
    have hzero (S : Finset V) : c S = 0 := by
      by_contra h
      obtain ⟨i, hi, _⟩ := (hc S h).2
      omega
    exact ⟨0, fun _ h => (h rfl).elim, fun S => by simp [boundary, hzero]⟩
  | succ k ih =>
    have hkm : k < m := Nat.lt_of_succ_le hk
    let j : Fin m := ⟨k, hkm⟩
    let newer (S : Finset V) : Prop := S ⊆ facet j ∧ ¬ prefixFace facet k S
    let current (S : Finset V) : R := if newer S then c S else 0
    have restrict_iff {S : Finset V} (hS : S ⊆ facet j) :
        ¬ prefixFace facet k S ↔ restriction facet j ⊆ S := by
      simpa only [prefixFace, not_exists, not_and, Fin.lt_def, j] using new_face_iff hRidge hS
    have liftPrev {prev : Finset V → R} (hp : SupportedAt (prefixFace facet k) (n + 1) prev) :
        SupportedAt (prefixFace facet (k + 1)) (n + 1) prev :=
      fun S h => ⟨(hp S h).1, prefix_mono (Nat.le_succ _) (hp S h).2⟩
    by_cases active : ∃ S, c S ≠ 0 ∧ newer S
    · obtain ⟨S₀, hc₀, hNew₀⟩ := active
      have hSmall : S₀.card < (facet j).card := by rw [(hc S₀ hc₀).1, hCard]; exact hn
      obtain ⟨v, hv, hvr⟩ := exists_vertex_outside_restriction hRidge hNew₀.1 hSmall
        (by simpa [prefixFace, newer, Fin.lt_def, j] using hNew₀.2)
      let lifted := cone v current
      have hlift : SupportedAt (prefixFace facet (k + 1)) (n + 1) lifted := by
        intro S hs
        have hvS : v ∈ S := by
          by_contra hb
          exact hs (by simp [lifted, cone, hb])
        have hcur : current (S.erase v) ≠ 0 := by
          intro he
          exact hs (by simp [lifted, cone, hvS, he])
        have hNew : newer (S.erase v) := by
          by_contra h
          exact hcur (by simp [current, h])
        have hcoeff : c (S.erase v) ≠ 0 := by simpa [current, hNew] using hcur
        refine ⟨(card_erase_add_one hvS).symm.trans (congrArg (· + 1) (hc _ hcoeff).1), ?_⟩
        refine (prefix_succ hkm S).mpr (Or.inr ?_)
        rw [← insert_erase hvS]
        exact insert_subset hv hNew.1
      have hLocal {S : Finset V} (hS : newer S) : boundary current S = 0 := by
        rw [← hCycle S]
        unfold boundary
        apply sum_congr rfl
        intro w _
        congr 1
        by_cases hNew : newer (insert w S)
        · simp [current, hNew]
        · simp only [current, ite_eq_right hNew]
          by_contra! h
          have hp := (prefix_succ hkm _).mp ((hc _ (Ne.symm h)).2)
          exact hp.elim (fun hp' => hS.2 (prefix_downward (subset_insert _ _) hp'))
            (fun hsub => hNew ⟨hsub, fun hp' =>
              hS.2 (prefix_downward (subset_insert _ _) hp')⟩)
      have hFill {S : Finset V} (hS : newer S) : boundary lifted S = c S := by
        have hC : cone v (boundary current) S = 0 := by
          by_cases h : v ∈ S
          · have hs : (S.erase v) ⊆ facet j := (erase_subset _ _).trans hS.1
            have hr : restriction facet j ⊆ S.erase v := by
              intro x hx
              exact mem_erase.mpr ⟨fun he => hvr (he ▸ hx), (restrict_iff hS.1).mp hS.2 hx⟩
            have hL := hLocal ⟨hs, (restrict_iff hs).mpr hr⟩
            simp [cone, h, hL]
          · simp [cone, h]
        have hIdentity := cone_identity v current S
        simpa [lifted, hC, current, hS] using hIdentity
      have hRemaining : SupportedAt (prefixFace facet k) n (c - boundary lifted) := by
        intro S hs
        have hs' : S.card = n ∧ prefixFace facet (k + 1) S := by
          by_cases he : c S = 0
          · have hbd : boundary lifted S ≠ 0 := by simpa [he] using hs
            have h := boundary_support (fun _ _ => prefix_downward) hlift hbd
            exact ⟨Nat.succ.inj h.1, h.2⟩
          · exact hc S he
        refine ⟨hs'.1, ?_⟩
        by_contra h
        have hb := (prefix_succ hkm S).mp hs'.2
        have hNew : newer S := ⟨hb.resolve_left h, h⟩
        exact hs (by simp [hFill hNew])
      have hRemainCycle (S : Finset V) : boundary (c - boundary lifted) S = 0 := by
        rw [boundary_sub, hCycle, boundary_squared, sub_zero]
      obtain ⟨prev, hp, hPrev⟩ := ih (Nat.le_of_lt hkm) _ hRemaining hRemainCycle
      refine ⟨lifted + prev, add_supported hlift (liftPrev hp), fun S => ?_⟩
      rw [boundary_add, hPrev]
      exact add_sub_cancel _ _
    · have hEarlier : SupportedAt (prefixFace facet k) n c := by
        intro S hs
        refine ⟨(hc S hs).1, ?_⟩
        by_contra h
        have hb := (prefix_succ hkm S).mp (hc S hs).2
        exact active ⟨S, hs, hb.resolve_left h, h⟩
      obtain ⟨prev, hp, hPrev⟩ := ih (Nat.le_of_lt hkm) _ hEarlier hCycle
      exact ⟨prev, liftPrev hp, hPrev⟩

private theorem vanishing {m rank n : ℕ} {facet : Fin m → Finset V}
    (hRidge : RidgeCondition facet) (hCard : ∀ i, (facet i).card = rank) (hn : n < rank)
    (c : Finset V → R) (hc : SupportedAt (ShellingLinks.IsFace facet) n c)
    (hCycle : ∀ S, boundary c S = 0) :
    ∃ pre : Finset V → R, SupportedAt (ShellingLinks.IsFace facet) (n + 1) pre ∧
      ∀ S, boundary pre S = c S := by
  have hP : prefixFace facet m = ShellingLinks.IsFace facet := by
    funext S
    apply propext
    constructor
    · rintro ⟨i, _, h⟩
      exact ⟨i, h⟩
    · rintro ⟨i, h⟩
      exact ⟨i, i.isLt, h⟩
  exact hP ▸ prefix_vanishing hRidge hCard hn m le_rfl c (hP.symm ▸ hc) hCycle

end ShellingVanishing

open ShellingChains ShellingVanishing

namespace SparseShelling

variable {V R : Type*} [CommRing R]

private abbrev Simplex (P : Finset V → Prop) (n : ℕ) := {S : Finset V // P S ∧ S.card = n}

/-- Boundary in the frozen target's sparse coordinates and orientation. -/
private noncomputable def sparseBoundary (r : V → V → Prop) {P : Finset V → Prop} {n : ℕ}
    (c : Simplex P (n + 1) →₀ R) (S : Simplex P n) : R := by
  classical
  exact c.sum fun T a =>
    ∑ v ∈ T.val, if T.val.erase v = S.val then
      (-1 : R) ^ (T.val.filter fun w => r w v ∧ w ≠ v).card * a
    else 0

variable [LinearOrder V] [Fintype V]

private noncomputable def dense {P : Finset V → Prop} {n : ℕ}
    (c : Simplex P n →₀ R) (S : Finset V) : R := by
  classical
  exact if h : P S ∧ S.card = n then c ⟨S, h⟩ else 0

omit [LinearOrder V] [Fintype V] in
private theorem dense_support {P : Finset V → Prop} {n : ℕ} (c : Simplex P n →₀ R) :
    SupportedAt P n (dense c) := by
  intro S hc
  by_cases h : P S ∧ S.card = n
  · exact h.symm
  · exact (hc (by simp [dense, h])).elim

private noncomputable def sparse (P : Finset V → Prop) (n : ℕ) (c : Finset V → R) :
    Simplex P n →₀ R :=
  Finsupp.equivFunOnFinite.symm fun S => c S.val

omit [LinearOrder V] in
private theorem dense_sparse {P : Finset V → Prop} {n : ℕ} {c : Finset V → R}
    (hc : SupportedAt P n c) : dense (sparse P n c) = c := by
  classical
  funext S
  by_cases h : P S ∧ S.card = n
  · simp [dense, h, sparse]
  · have hz : c S = 0 := by
      by_contra hne
      exact h (hc S hne).symm
    simp [dense, h, hz]

private theorem boundary_eq_sparse {r : V → V → Prop} {P : Finset V → Prop}
    (horder : ∀ T, P T → ∀ v ∈ T, ∀ w ∈ T, w < v ↔ r w v ∧ w ≠ v)
    {n : ℕ} (c : Simplex P (n + 1) →₀ R) (S : Simplex P n) :
    sparseBoundary r c S = boundary (dense c) S.val := by
  classical
  let : Fintype (Simplex P (n + 1)) := Fintype.ofFinite _
  let term (T : Simplex P (n + 1)) (v : V) : R :=
    if v ∈ T.val ∧ T.val.erase v = S.val then sign T.val v * c T else 0
  have expand : sparseBoundary r c S = ∑ T, ∑ v : V, term T v := by
    unfold sparseBoundary
    rw [Finsupp.sum_fintype _ _ (by intros; simp)]
    apply sum_congr rfl
    intro T _
    calc
      _ = ∑ v ∈ T.val, term T v := by
        apply sum_congr rfl
        intro v hv
        have hf : (T.val.filter fun w => r w v ∧ w ≠ v) =
            T.val.filter (· < v) := by
          apply filter_congr
          intro w hw
          exact (horder _ T.property.1 v hv w hw).symm
        have hErase : @Finset.erase V (Classical.decEq V) T.val v = T.val.erase v :=
          congrArg (fun inst => @Finset.erase V inst T.val v) (Subsingleton.elim _ _)
        simp only [hErase, ← hf, term, sign, hv, true_and]
        split_ifs
        · apply congrArg (fun k : ℕ => (-1 : R) ^ k * c T)
          apply congrArg Finset.card
          ext x
          simp only [mem_filter]
        · rfl
      _ = _ := sum_subset (subset_univ _) (fun v _ hv => by simp [term, hv])
  rw [expand, sum_comm, boundary]
  have inside_zero (v : V) (hv : v ∈ S.val) : (∑ T, term T v) = 0 := by
    apply sum_eq_zero
    intro T _
    apply ite_eq_right
    rintro ⟨_, he⟩
    exact notMem_erase v T.val (he.symm ▸ hv)
  calc
    _ = ∑ v ∈ univ \ S.val, ∑ T, term T v := by
      symm
      apply sum_subset sdiff_subset
      intro v _ hv
      exact inside_zero v (by simpa using hv)
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      have hvS : v ∉ S.val := (mem_sdiff.mp hv).2
      let E := insert v S.val
      have hcard : E.card = n + 1 := by rw [card_insert_of_notMem hvS, S.property.2]
      have signE : (sign E v : R) = sign S.val v := by
        simp [sign, E, filter_insert]
      have eq_of_erased (T : Simplex P (n + 1)) (hT : v ∈ T.val)
          (he : T.val.erase v = S.val) : T.val = E := by
        change T.val = insert v S.val
        rw [← he, insert_erase hT]
      by_cases hP : P E
      · let T₀ : Simplex P (n + 1) := ⟨E, hP, hcard⟩
        rw [sum_eq_single T₀]
        · have ht : T₀.val.erase v = S.val := erase_insert hvS
          simp only [term, T₀, E, mem_insert_self, true_and]
          rw [ite_eq_left (show (insert v S.val).erase v = S.val from ht),
            (show sign (insert v S.val) v = (sign S.val v : R) from signE)]
          simp only [dense, dite_eq_left (show P (insert v S.val) ∧
            (insert v S.val).card = n + 1 from ⟨hP, hcard⟩)]
        · intro T _ hne
          apply ite_eq_right
          rintro ⟨hT, he⟩
          exact hne (Subtype.ext (eq_of_erased T hT he))
        · simp
      · have h : ¬ (P E ∧ E.card = n + 1) := fun hp => hP hp.1
        change (∑ T, term T v) = sign S.val v * dense c E
        rw [show dense c E = 0 by simp [dense, h], mul_zero]
        apply sum_eq_zero
        intro T _
        apply ite_eq_right
        rintro ⟨hT, he⟩
        exact hP (eq_of_erased T hT he ▸ T.property.1)

private theorem cycle_zero {P : Finset V → Prop}
    (hDown : ∀ ⦃S T⦄, S ⊆ T → P T → P S)
    (c : Simplex P 0 →₀ R) (S : Finset V) : boundary (dense c) S = 0 := by
  by_contra hz
  have h := (boundary_support hDown (dense_support c) hz).1
  omega

private theorem cycle_succ {r : V → V → Prop} {P : Finset V → Prop} {n : ℕ}
    (hDown : ∀ ⦃S T⦄, S ⊆ T → P T → P S)
    (horder : ∀ T, P T → ∀ v ∈ T, ∀ w ∈ T, w < v ↔ r w v ∧ w ≠ v)
    (c : Simplex P (n + 1) →₀ R)
    (hCycle : ∀ S : Simplex P n, sparseBoundary r c S = 0)
    (S : Finset V) : boundary (dense c) S = 0 := by
  by_contra hz
  obtain ⟨hCard, hS⟩ := boundary_support hDown (dense_support c) hz
  let T : Simplex P n := ⟨S, hS, Nat.succ.inj hCard⟩
  exact hz ((boundary_eq_sparse horder c T).symm.trans (hCycle T))

private theorem solve {m rank n : ℕ} {facet : Fin m → Finset V} {r : V → V → Prop}
    (hRidge : ShellingLinks.RidgeCondition facet) (hCard : ∀ i, (facet i).card = rank)
    {P : Finset V → Prop} (hP : ∀ S, P S ↔ ShellingLinks.IsFace facet S)
    (horder : ∀ T, P T → ∀ v ∈ T, ∀ w ∈ T, w < v ↔ r w v ∧ w ≠ v)
    (hTop : ∃ S, P S ∧ n < S.card) (c : Simplex P n →₀ R)
    (hCycle : ∀ S, boundary (dense c) S = 0) :
    ∃ pre : Simplex P (n + 1) →₀ R, ∀ S : Simplex P n, sparseBoundary r pre S = c S := by
  classical
  have hfaces : P = ShellingLinks.IsFace facet := funext fun S => propext (hP S)
  have hn : n < rank := by
    obtain ⟨S, hS, hn⟩ := hTop
    obtain ⟨i, hi⟩ := (hP S).mp hS
    exact hn.trans_le ((card_le_card hi).trans_eq (hCard i))
  have hc := dense_support c
  obtain ⟨pre, hpre, hboundary⟩ := vanishing hRidge hCard hn (dense c) (hfaces ▸ hc) hCycle
  refine ⟨sparse P (n + 1) pre, fun S => ?_⟩
  rw [boundary_eq_sparse horder, dense_sparse (hfaces.symm ▸ hpre), hboundary]
  simp [dense, S.property]

end SparseShelling

universe u v

namespace PreorderCohenMacaulay

@[instance_reducible]
private noncomputable def strictOrder {I : Type*} (r : I → I → Prop)
    (hr : IsStrictTotalOrder I r) : LinearOrder I := by
  classical
  have hasym (a b : I) (h : r a b) (h' : r b a) : False :=
    hr.irrefl a (hr.trans a b a h h')
  exact
    { le := fun a b => r a b ∨ a = b
      lt := r
      le_refl := fun _ => Or.inr rfl
      le_trans := by
        rintro a b c (hab | rfl) (hbc | rfl)
        · exact Or.inl (hr.trans a b c hab hbc)
        · exact Or.inl hab
        · exact Or.inl hbc
        · exact Or.inr rfl
      le_antisymm := by
        rintro a b (h | h) h'
        · rcases h' with h' | rfl
          · exact (hasym a b h h').elim
          · rfl
        · exact h
      le_total := by
        intro a b
        by_cases h : r a b
        · exact Or.inl (Or.inl h)
        by_cases h' : r b a
        · exact Or.inr (Or.inl h')
        exact Or.inl (Or.inr (hr.trichotomous a b h h'))
      lt_iff_le_not_ge := by
        intro a b
        refine ⟨fun h => ⟨Or.inl h, ?_⟩, fun ⟨hle, hne⟩ => ?_⟩
        · rintro (h' | rfl)
          · exact hasym a b h h'
          · exact hr.irrefl _ h
        · rcases hle with h | rfl
          · exact h
          · exact (hne (Or.inr rfl)).elim
      toDecidableLE := Classical.decRel _ }

variable {E : Type u} [Fintype E] [Preorder E]

private abbrev Vertex := PreorderShelling.Vertex E

private def isFace (S : Finset (Vertex (E := E))) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a.val ≤ b.val ∨ b.val ≤ a.val

private def linkFace (Q S : Finset (Vertex (E := E))) : Prop := by
  classical
  exact Disjoint Q S ∧ isFace (Q ∪ S)

private theorem isFace_iff {S : Finset (Vertex (E := E))} :
    isFace S ↔ ∃ i : PreorderShelling.Facet (PreorderShelling.orderComplex (E := E)), S ⊆ i.val := by
  classical
  constructor
  · intro h
    have hs : IsChain (· ≤ ·) (S : Set (Vertex (E := E))) :=
      fun a ha b hb _ => h a ha b hb
    obtain ⟨M, hM, hSub⟩ := hs.exists_maxChain
    obtain ⟨w, hw⟩ := (PreorderShelling.isMaxChain_iff_exists_word M).mp hM
    let i := PreorderShelling.wordFacetEquiv w
    refine ⟨i, ?_⟩
    have hei := PreorderShelling.wordFacetEquiv_symm_val i
    dsimp only [i] at hei ⊢
    rw [Equiv.symm_apply_apply] at hei
    rw [← hei]
    intro a ha
    have ham := hSub (show a ∈ (S : Set (Vertex (E := E))) from ha)
    change a ∈ (PreorderShelling.facet w : Set (Vertex (E := E)))
    rw [hw]
    exact ham
  · rintro ⟨i, hi⟩ a ha b hb
    by_cases h : a = b
    · exact Or.inl (h ▸ le_rfl)
    · exact i.property.1.2 (hi ha) (hi hb) h

private noncomputable def targetBoundary (point : (E → ℕ) → Prop)
    {R : Type v} [CommRing R] {P : Finset (Subtype point) → Prop} {n : ℕ}
    (chain : SparseShelling.Simplex P (n + 1) →₀ R) (face : SparseShelling.Simplex P n) : R := by
  classical
  exact chain.sum fun simplex coefficient =>
    ∑ vertex ∈ simplex.val,
      if simplex.val.erase vertex = face.val then
        let earlier := simplex.val.filter fun w => w.val ≤ vertex.val ∧ w ≠ vertex
        (-1 : R) ^ earlier.card * coefficient
      else 0

omit [Preorder E] in
private theorem targetBoundary_eq (point : (E → ℕ) → Prop)
    {R : Type v} [CommRing R] {P : Finset (Subtype point) → Prop} {n : ℕ}
    (chain : SparseShelling.Simplex P (n + 1) →₀ R) (face : SparseShelling.Simplex P n) :
    targetBoundary point chain face =
      SparseShelling.sparseBoundary (fun a b : Subtype point => a.val ≤ b.val) chain face := by
  classical
  unfold targetBoundary SparseShelling.sparseBoundary Finsupp.sum
  apply sum_congr rfl
  intro simplex _
  apply sum_congr rfl
  intro vertex _
  have hErase :
      @Finset.erase (Subtype point) (Classical.decEq _) simplex.val vertex =
        simplex.val.erase vertex :=
    congrArg (fun inst => @Finset.erase (Subtype point) inst simplex.val vertex)
      (Subsingleton.elim _ _)
  simp only [hErase]

private noncomputable def CohenMacaulayFor (point : (E → ℕ) → Prop) (R : Type v)
    [CommRing R] : Prop := by
  classical
  let V := Subtype point
  let isChain (S : Finset V) := ∀ a ∈ S, ∀ b ∈ S, a.val ≤ b.val ∨ b.val ≤ a.val
  exact ∀ Q : Finset V, isChain Q →
    let P (S : Finset V) := Disjoint Q S ∧ isChain (Q ∪ S)
    let Below (n : ℕ) := ∃ S : Finset V, P S ∧ n < S.card
    let IsBoundary (n : ℕ) (chain : SparseShelling.Simplex P n →₀ R) :=
      ∃ preimage : SparseShelling.Simplex P (n + 1) →₀ R,
        ∀ face : SparseShelling.Simplex P n, targetBoundary point preimage face = chain face
    (Below 0 → ∀ chain : SparseShelling.Simplex P 0 →₀ R, IsBoundary 0 chain) ∧
      ∀ n : ℕ, Below (n + 1) → ∀ chain : SparseShelling.Simplex P (n + 1) →₀ R,
        (∀ face : SparseShelling.Simplex P n, targetBoundary point chain face = 0) →
          IsBoundary (n + 1) chain

private theorem cmOver (R : Type v) [CommRing R] :
    CohenMacaulayFor (MatrixEhrhartZeta.Point (E := E) 1) R := by
  classical
  intro Q _
  let V := Vertex (E := E)
  let r (a b : V) := a.val ≤ b.val
  let P (S : Finset V) := linkFace Q S
  let F := PreorderShelling.Facet (PreorderShelling.orderComplex (E := E))
  obtain ⟨hFinite, _, hCard, earlier, hOrder, hRidge⟩ := PreorderShelling.result E
  let : Finite F := hFinite
  let facet : F → Finset V := Subtype.val
  let : LinearOrder F := strictOrder earlier hOrder
  have hRidge' : ShellingLinks.RidgeCondition facet := by
    intro i j hij
    exact hRidge hij
  let I := ShellingLinks.LinkIndex facet Q
  let : LinearOrder I := LinearOrder.lift' (fun i : I => i.val) Subtype.val_injective
  let : Finite I := Finite.of_injective (fun i : I => i.val) Subtype.val_injective
  let : Fintype I := Fintype.ofFinite _
  let enumeration := Fintype.orderIsoFinOfCardEq I rfl
  let faces := ShellingLinks.linkFacet facet Q ∘ enumeration
  have hLink : ShellingLinks.RidgeCondition (ShellingLinks.linkFacet facet Q) :=
    ShellingLinks.link_ridge hRidge' Q
  have hR : ShellingLinks.RidgeCondition faces := by
    intro i j hij
    obtain ⟨k, hk, x, hx, hnot, he⟩ := hLink (enumeration.lt_iff_lt.mpr hij)
    refine ⟨enumeration.symm k, ?_, x, hx, hnot, ?_⟩
    · simpa using enumeration.symm.lt_iff_lt.mpr hk
    · simpa [faces] using he
  have hC (i) : (faces i).card = (Fintype.card E + 1) - Q.card :=
    ShellingLinks.link_card hCard Q (enumeration i)
  have hP (S) : P S ↔ ShellingLinks.IsFace faces S := by
    have hIndexed : ShellingLinks.IsFace faces S ↔
        ShellingLinks.IsFace (ShellingLinks.linkFacet facet Q) S := by
      constructor
      · rintro ⟨i, h⟩
        exact ⟨enumeration i, h⟩
      · rintro ⟨i, hi⟩
        exact ⟨enumeration.symm i, by simpa [faces] using hi⟩
    rw [hIndexed, ShellingLinks.link_face_iff]
    change (Disjoint Q S ∧ isFace (Q ∪ S)) ↔
      Disjoint Q S ∧ (∃ i : F, Q ∪ S ⊆ i.val)
    rw [isFace_iff]
  have hDown ⦃S T : Finset V⦄ (hs : S ⊆ T) (hT : P T) : P S := by
    obtain ⟨i, hi⟩ := (hP T).mp hT
    exact (hP S).mpr ⟨i, hs.trans hi⟩
  let extOrder : V →o LinearExtension V := toLinearExtension
  have extMono (a b : V) (h : r a b) : extOrder a ≤ extOrder b := extOrder.monotone h
  have extInjective : Function.Injective extOrder := fun _ _ h => h
  let verticesFintype : Fintype V := PreorderShelling.vertexFintype
  let verticesOrder : LinearOrder V := LinearOrder.lift' extOrder extInjective
  have hRordered : @ShellingLinks.RidgeCondition V _ verticesOrder.toDecidableEq _ faces := by
    have hDec : (inferInstance : DecidableEq V) = verticesOrder.toDecidableEq :=
      Subsingleton.elim _ _
    exact hDec ▸ hR
  have hOrient (T : Finset V) (hT : P T) (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) :
      extOrder y < extOrder x ↔ r y x ∧ y ≠ x := by
    have hcomp : r y x ∨ r x y :=
      hT.2 y (mem_union_right _ hy) x (mem_union_right _ hx)
    constructor
    · intro hlt
      refine ⟨hcomp.resolve_right (fun h => ?_), fun h => hlt.ne (congrArg extOrder h)⟩
      exact (not_le_of_gt hlt) (extMono _ _ h)
    · rintro ⟨hle, hne⟩
      exact lt_of_le_of_ne (extMono _ _ hle) (fun h => hne (extInjective h))
  constructor
  · intro hTop c
    obtain ⟨pre, hpre⟩ := @SparseShelling.solve V R _ verticesOrder verticesFintype _ _ 0 faces r
      hRordered hC P hP hOrient hTop c
      (@SparseShelling.cycle_zero V R _ verticesOrder verticesFintype P hDown c)
    exact ⟨pre, fun S => (targetBoundary_eq _ pre S).trans (hpre S)⟩
  · intro n hTop c hCycle
    have hCycle' (S : SparseShelling.Simplex P n) : SparseShelling.sparseBoundary r c S = 0 :=
      (targetBoundary_eq _ c S).symm.trans (hCycle S)
    obtain ⟨pre, hpre⟩ :=
      @SparseShelling.solve V R _ verticesOrder verticesFintype _ _ (n + 1) faces r
        hRordered hC P hP hOrient hTop c
        (@SparseShelling.cycle_succ V R _ verticesOrder verticesFintype r P n hDown hOrient c hCycle')
    exact ⟨pre, fun S => (targetBoundary_eq _ pre S).trans (hpre S)⟩

/-- The second clause of Question 4.6 in the coordinates of the lattice-point poset. -/
def claim : Prop := by
  classical
  exact ∀ (E : Type u) [Fintype E] [Preorder E] [Nonempty E],
    let Vertex := {a : E → ℕ //
      ∀ I : Finset E, (∀ ⦃x y : E⦄, x ≤ y → y ∈ I → x ∈ I) →
        ∑ x ∈ I, a x ≤ I.card}
    let IsFace (S : Finset Vertex) : Prop :=
      ∀ a ∈ S, ∀ b ∈ S, a.val ≤ b.val ∨ b.val ≤ a.val
    let CohenMacaulayOver (R : Type v) [CommRing R] : Prop :=
      ∀ F : Finset Vertex, IsFace F →
        let IsLinkFace (S : Finset Vertex) : Prop :=
          Disjoint F S ∧ IsFace (F ∪ S)
        -- A face with n vertices has simplicial degree n - 1.
        let Simplex (n : ℕ) := {S : Finset Vertex // IsLinkFace S ∧ S.card = n}
        let BelowTop (n : ℕ) : Prop :=
          ∃ S : Finset Vertex, IsLinkFace S ∧ n < S.card
        let boundaryCoefficient (n : ℕ) (chain : Simplex (n + 1) →₀ R)
            (face : Simplex n) : R :=
          chain.sum fun simplex coefficient =>
            ∑ vertex ∈ simplex.val,
              if simplex.val.erase vertex = face.val then
                let earlier := simplex.val.filter fun w => w.val ≤ vertex.val ∧ w ≠ vertex
                (-1 : R) ^ earlier.card * coefficient
              else 0
        let IsBoundary (n : ℕ) (chain : Simplex n →₀ R) : Prop :=
          ∃ preimage : Simplex (n + 1) →₀ R,
            ∀ face : Simplex n, boundaryCoefficient n preimage face = chain face
        (BelowTop 0 → ∀ chain : Simplex 0 →₀ R, IsBoundary 0 chain) ∧
        ∀ n : ℕ, BelowTop (n + 1) →
          ∀ chain : Simplex (n + 1) →₀ R,
            (∀ face : Simplex n, boundaryCoefficient n chain face = 0) →
            IsBoundary (n + 1) chain
    -- Lift the integers to the universe of the coefficient fields.
    CohenMacaulayOver (ULift.{v} ℤ) ∧
      ∀ (K : Type v) [Field K], CohenMacaulayOver K

/-- The lattice-point order complex is Cohen–Macaulay over the integers and every field. -/
theorem result : claim.{u, v} := by
  classical
  intro E _ _ _
  let point (a : E → ℕ) : Prop :=
    ∀ I : Finset E, (∀ ⦃x y : E⦄, x ≤ y → y ∈ I → x ∈ I) →
      ∑ x ∈ I, a x ≤ I.card
  have hPoint : MatrixEhrhartZeta.Point (E := E) 1 = point := by
    funext a
    simp only [MatrixEhrhartZeta.Point, MatrixEhrhartZeta.IsIdeal, one_mul, point]
  change CohenMacaulayFor point (ULift.{v} ℤ) ∧
    ∀ (K : Type v) [Field K], CohenMacaulayFor point K
  constructor
  · rw [← hPoint]
    exact cmOver _
  · intro K _
    rw [← hPoint]
    exact cmOver _

end PreorderCohenMacaulay
