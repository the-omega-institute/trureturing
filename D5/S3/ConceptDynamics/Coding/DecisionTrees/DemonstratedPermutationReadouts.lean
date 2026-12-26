/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts
   mirror-E: none(waiver:symbolic-permutation-readout-image)
   anchors: []
   utility: none
   digest: Exact image and cardinality of the two single-step and two composition observations at a demonstrated query. -/

import D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationOrder
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-! The image of the four observations of a pair of permutations at one query. -/

open Equiv
open D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationQueryOrder
open D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationOrder

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationReadouts

variable {I : Type*}

/-- The two first entries and both composed outputs at a fixed input. -/
def readings (x : I) (w : Input I) : I × I × I × I :=
  (w.1 x, w.2 x, target x w, target x w.swap)

/-- The consistency test for the specified rows at the query input. -/
def Compatible (x a b u v : I) : Prop :=
  u ≠ v ∧ (x = a ↔ b = u) ∧ (x = b ↔ a = v)

private abbrev Realized (d e x a b u v : I) : Prop :=
  ∃ w : Input I, readings x w = (a, b, u, v) ∧ Admissible d e x w

private theorem extend_equalities {J : Type*} [Finite J] (f g : J → I)
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ σ : Perm I, ∀ i, σ (f i) = g i := by
  classical
  let R := Set.range f
  let _ : Finite R := Finite.of_surjective _ (Set.codRestrict_range_surjective f)
  let k (r : R) : J := Classical.choose r.property
  have hk (r : R) : f (k r) = r.val := Classical.choose_spec r.property
  let φ (r : R) := g (k r)
  have hφ : Function.Injective φ := by
    intro a b hab
    exact Subtype.ext ((hk a).symm.trans (((h (k a) (k b)).mpr hab).trans (hk b)))
  obtain ⟨p, hp⟩ := Perm.exists_extending_pair Subtype.val φ Subtype.val_injective hφ
  refine ⟨p, fun i => ?_⟩
  let a : R := ⟨f i, ⟨i, rfl⟩⟩
  exact (hp a).trans ((h (k a) i).mp (hk a))

private theorem extend_four (x y z w a b c d : I)
    (h01 : x = y ↔ a = b) (h02 : x = z ↔ a = c) (h03 : x = w ↔ a = d)
    (h12 : y = z ↔ b = c) (h13 : y = w ↔ b = d) (h23 : z = w ↔ c = d) :
    ∃ σ : Perm I, σ x = a ∧ σ y = b ∧ σ z = c ∧ σ w = d := by
  let X : Fin 4 → I := ![x, y, z, w]
  let Y : Fin 4 → I := ![a, b, c, d]
  have h (i j : Fin 4) : X i = X j ↔ Y i = Y j := by
    fin_cases i <;> fin_cases j <;> dsimp [X, Y] <;> grind
  obtain ⟨σ, hσ⟩ := extend_equalities X Y h
  exact ⟨σ, hσ 0, hσ 1, hσ 2, hσ 3⟩

private theorem realize_rows (d e x a b u v m n p q : I)
    (hdx : d ≠ x) (h : Compatible x a b u v)
    (hp : p ≠ u) (hp' : p ≠ v) (hq : q ≠ u) (hq' : q ≠ v)
    (hpq : p ≠ q) (he : e = p ∨ e = q)
    (hm : m ≠ a) (hn : n ≠ b)
    (hbd : d = b ↔ m = v) (had : d = a ↔ n = u)
    (hxn : n = x ↔ q = a) (hxm : m = x ↔ p = b)
    (hdn : n = d ↔ q = m) (hdm : m = d ↔ p = n) :
    Realized d e x a b u v := by
  obtain ⟨A, hAx, hAb, hAd, hAn⟩ := extend_four x b d n a v m q h.2.2
    (by grind) (by grind) (by grind) (by grind) (by grind)
  obtain ⟨B, hBx, hBa, hBd, hBm⟩ := extend_four x a d m b u n p h.2.1
    (by grind) (by grind) (by grind) (by grind) (by grind)
  refine ⟨(A, B), by simp [readings, target, hAx, hAb, hBx, hBa], ?_⟩
  simp [Admissible, target, hAx, hAb, hAd, hAn, hBx, hBa, hBd, hBm]
  exact ⟨hp, hpq, hp', hq.symm, h.1, hq', he⟩

private theorem compatible_swap {x a b u v : I} (h : Compatible x a b u v) :
    Compatible x b a v u := ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem realized_swap {d e x a b u v : I} (h : Realized d e x a b u v) :
    Realized d e x b a v u := by
  obtain ⟨w, hw, ha⟩ := h
  refine ⟨w.swap, ?_, ?_⟩
  · simp only [readings, Prod.swap_swap, Prod.mk.injEq] at hw ⊢
    exact ⟨hw.2.1, hw.1, hw.2.2.2, hw.2.2.1⟩
  · simp only [Admissible, Prod.swap_swap] at ha ⊢
    exact ⟨ha.2.2.2.2.2.1, ha.2.1.symm, ha.2.2.2.1.symm, ha.2.2.1.symm,
      ha.2.2.2.2.1.symm, ha.1, ha.2.2.2.2.2.2.symm⟩

variable [Fintype I]

private theorem fresh {S : Finset I} (h : S.card < Fintype.card I) : ∃ z : I, z ∉ S := by
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ)
    (by simpa using h)
  exact ⟨z, hz⟩

section

variable [DecidableEq I]

private theorem no_fresh_five (hN : 5 ≤ Fintype.card I) (a b c d e : I)
    (h : ¬ ∃ z : I, z ∉ ({a,b,c,d,e} : Finset I)) :
    (∀ z : I, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e) ∧
    [a,b,c,d,e].Nodup := by
  have hcover : [a,b,c,d,e].toFinset = (Finset.univ : Finset I) := by
    ext z
    simp only [Finset.mem_univ, iff_true]
    by_contra! hz
    exact h ⟨z, by simpa using hz⟩
  have hn : [a,b,c,d,e].toFinset.card = [a,b,c,d,e].length := by
    have hle : [a,b,c,d,e].toFinset.card ≤ 5 := List.toFinset_card_le _
    rw [hcover, Finset.card_univ] at hle ⊢
    exact le_antisymm hle hN
  refine ⟨fun z => ?_, Multiset.toFinset_card_eq_card_iff_nodup.mp hn⟩
  have hz : z ∈ [a,b,c,d,e].toFinset := by simp [hcover]
  simpa using hz

private theorem outside_oriented (hN : 5 ≤ Fintype.card I) (d e x a b u v : I)
    (hdx : d ≠ x) (hda : d ≠ a) (hdb : d ≠ b) (hc : Compatible x a b u v)
    (heu : e ≠ u) (hev : e ≠ v) (hmx : e = b → x ≠ v)
    (hnor : ¬ ((u = x ∧ e = d) ∨ (u = d ∧ e = x))) :
    Realized d e x a b u v := by
  by_cases hfree : ∃ n : I, n ∉ ({b,u,e,x,d} : Finset I)
  · obtain ⟨m, hma, hmv, hmd, hmxx⟩ : ∃ m : I,
        m ≠ a ∧ m ≠ v ∧ m ≠ d ∧ (m = x ↔ e = b) := by
      by_cases heb : e = b
      · have hxa : x ≠ a := by intro h; exact heu (heb.trans (hc.2.1.mp h))
        exact ⟨x, hxa, hmx heb, hdx.symm, by simp [heb]⟩
      · obtain ⟨m, hm⟩ := fresh (S := {a,v,d,x}) (lt_of_le_of_lt Finset.card_le_four hN)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        exact ⟨m, hm.1, hm.2.1, hm.2.2.1, by simp [hm.2.2.2, heb]⟩
    by_cases hq : ∃ q : I, q ∉ ({a,m,u,v,e} : Finset I)
    · obtain ⟨n, hn⟩ := hfree
      obtain ⟨q, hq⟩ := hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn hq
      exact realize_rows d e x a b u v m n e q hdx hc heu hev hq.2.2.1 hq.2.2.2.1
        (Ne.symm hq.2.2.2.2) (Or.inl rfl) hma hn.1 (by simp [hdb,hmv]) (by simp [hda,hn.2.1])
        (by grind) hmxx (by grind) (by grind)
    · obtain ⟨_, hn⟩ := no_fresh_five hN a m u v e hq
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hn
      by_cases hx : x ≠ b ∧ x ≠ u ∧ x ≠ e
      · exact realize_rows d e x a b u v m x e a hdx hc heu hev hn.1.2.1 hn.1.2.2.1
          (Ne.symm hn.1.2.2.2) (Or.inl rfl) hma hx.1 (by simp [hdb,hmv])
          (by simp [hda,hx.2.1]) (by simp) hmxx (by grind) (by grind)
      · have hdue : d ≠ u ∧ d ≠ e := by
          have hxb : x ≠ b := fun heq => hn.1.2.2.1 (hc.2.2.mp heq)
          grind
        exact realize_rows d e x a b u v m d e m hdx hc heu hev hn.2.1.1 hn.2.1.2.1
          (Ne.symm hn.2.1.2.2) (Or.inl rfl) hma hdb (by simp [hdb,hmv])
          (by simp [hda,hdue.1]) (by grind) hmxx (by simp) (by grind)
  · obtain ⟨hcover, hn⟩ := no_fresh_five hN b u e x d hfree
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    have hv := hcover v
    have ha := hcover a
    have hva : a ≠ v := fun heq => hn.1.2.2.1 (hc.2.2.mpr heq).symm
    have hax : a ≠ x := fun heq => hn.1.1 (hc.2.1.mp heq.symm)
    by_cases hab : a = b
    · obtain ⟨m, hm⟩ := fresh (S := {a,v,d,x}) (lt_of_le_of_lt Finset.card_le_four hN)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact realize_rows d e x a b u v m x e a hdx hc heu hev (by grind) hva
        (by grind) (Or.inl rfl) hm.1 (by grind) (by grind) (by grind) (by simp)
        (by grind) (by grind) (by grind)
    · by_cases hvb : v = b
      · have hau : a = u ∨ a = e := by grind
        rcases hau with hau | hae
        · exact realize_rows d e x a b u v d e e x hdx hc heu hev
            (by grind) (by grind) (by grind) (Or.inl rfl)
            hda (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by simp)
        · apply realized_swap
          exact realize_rows d e x b a v u x d e x hdx (compatible_swap hc)
            hev heu (by grind) (by grind) (by grind) (Or.inl rfl)
            (by grind) hda (by grind) (by grind) (by grind) (by grind) (by simp) (by grind)
      · exact realize_rows d e x a b u v b d e b hdx hc heu hev
          (by grind) (by grind) (by grind) (Or.inl rfl) (Ne.symm hab) hdb
          (by grind) (by grind) (by grind) (by grind) (by simp) (by grind)


private theorem at_second_row (hN : 5 ≤ Fintype.card I) (e x a b u v : I)
    (hbx : b ≠ x) (hba : b ≠ a) (hc : Compatible x a b u v)
    (heu : e ≠ u) (hev : e ≠ v) : Realized b e x a b u v := by
  have hva : v ≠ a := by grind [Compatible]
  by_cases hvx : v = x
  · subst v
    obtain ⟨q, hqu, hqx, hqb, hqe⟩ : ∃ q : I, q ≠ u ∧ q ≠ x ∧ q ≠ b ∧
        (e = b ∨ e = q) := by
      by_cases h : e = b
      · obtain ⟨q, hq⟩ := fresh (S := {u,x,b}) (by
          exact lt_of_le_of_lt Finset.card_le_three (by omega))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        exact ⟨q, hq.1, hq.2.1, hq.2.2, Or.inl h⟩
      · exact ⟨e, heu, hev, h, Or.inr rfl⟩
    by_cases hqa : q = a
    · apply realize_rows b e x a b u x x x b q hbx hc <;> grind [Compatible]
    · obtain ⟨n, hn⟩ := fresh (S := {b,u,x}) (by
        exact lt_of_le_of_lt Finset.card_le_three (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      apply realize_rows b e x a b u x x n b q hbx hc <;> grind [Compatible]
  · by_cases hvb : v = b
    · subst v
      by_cases hex : e = x
      · subst e
        by_cases hau : a = u
        · obtain ⟨n, hn⟩ := fresh (S := {b,u,x}) (by
            exact lt_of_le_of_lt Finset.card_le_three (by omega))
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          apply realize_rows b x x a b u b b n n x hbx hc <;> grind [Compatible]
        · apply realize_rows b x x a b u b b x x a hbx hc <;> grind [Compatible]
      · obtain ⟨q, hq⟩ := fresh (S := {a,u,b,e}) (lt_of_le_of_lt Finset.card_le_four hN)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        apply realize_rows b e x a b u b b e e q hbx hc <;> grind [Compatible]
    · by_cases hea : e = a
      · obtain ⟨n, hn⟩ := fresh (S := {b,u,e,x}) (lt_of_le_of_lt Finset.card_le_four hN)
        obtain ⟨q, hq⟩ := fresh (S := {a,u,v,e}) (lt_of_le_of_lt Finset.card_le_four hN)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn hq
        apply realize_rows b e x a b u v v n e q hbx hc <;> grind [Compatible]
      · obtain ⟨p, hp⟩ := fresh (S := {b,u,v,e}) (lt_of_le_of_lt Finset.card_le_four hN)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        apply realize_rows b e x a b u v v v p e hbx hc <;> grind [Compatible]

private theorem at_both_of_forced (hN : 5 ≤ Fintype.card I) (d e x u : I)
    (hdx : d ≠ x) (hc : Compatible x d d u x) (heu : e ≠ u) (hex : e ≠ x) :
    Realized d e x d d u x := by
  obtain ⟨q, hqu, hqx, hqd, hqe⟩ : ∃ q : I, q ≠ u ∧ q ≠ x ∧ q ≠ d ∧
      (e = d ∨ e = q) := by
    by_cases h : e = d
    · obtain ⟨q, hq⟩ := fresh (S := {u,x,d}) (by
        exact lt_of_le_of_lt Finset.card_le_three (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      exact ⟨q, hq.1, hq.2.1, hq.2.2, Or.inl h⟩
    · exact ⟨e, heu, hex, h, Or.inr rfl⟩
  apply realize_rows d e x d d u x x u d q hdx hc <;> grind [Compatible]

private theorem at_both_rows (hN : 5 ≤ Fintype.card I) (d e x u v : I)
    (hdx : d ≠ x) (hc : Compatible x d d u v) (heu : e ≠ u) (hev : e ≠ v)
    (hbad : ¬ (e = d ∧ u ≠ x ∧ v ≠ x)) : Realized d e x d d u v := by
  by_cases hvx : v = x
  · subst v
    exact at_both_of_forced hN d e x u hdx hc heu hev
  · by_cases hux : u = x
    · subst u
      exact realized_swap (at_both_of_forced hN d e x v hdx (compatible_swap hc) hev heu)
    · obtain ⟨q, hq⟩ := fresh (S := {d,u,v,e}) (lt_of_le_of_lt Finset.card_le_four hN)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      apply realize_rows d e x d d u v v u e q hdx hc <;> grind [Compatible]

end

/-- The four observations come from a legal fixed demonstration exactly under
the partial-permutation consistency conditions and the single extra obstruction. -/
theorem fixed_readings_iff (hN : 5 ≤ Fintype.card I) (d e x a b u v : I) (hdx : d ≠ x) :
    (∃ w : Input I, readings x w = (a, b, u, v) ∧ Admissible d e x w) ↔
      Compatible x a b u v ∧ e ≠ u ∧ e ≠ v ∧
        ¬ (e = d ∧ d = a ∧ d = b ∧ u ≠ x ∧ v ≠ x) := by
  classical
  constructor
  · rintro ⟨⟨A, B⟩, hr, ha⟩
    simp only [readings, target, Prod.swap_prod_mk, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    simp only [Admissible, target, Prod.swap_prod_mk] at ha
    obtain ⟨hpu, hpq, hpv, huq, huv, hqv, hep | heq⟩ := ha
    · refine ⟨⟨huv, ?_, ?_⟩, hep.trans_ne hpu, hep.trans_ne hpv, ?_⟩
      · exact ⟨congrArg B, fun h => B.injective h⟩
      · exact ⟨congrArg A, fun h => A.injective h⟩
      · rintro ⟨hed, hda, hdb, hux, hvx⟩
        apply hvx
        apply B.injective
        change B (A (B x)) = B x
        rw [← hdb, ← hep, hed]
    · refine ⟨⟨huv, ?_, ?_⟩, heq.trans_ne huq.symm, heq.trans_ne hqv, ?_⟩
      · exact ⟨congrArg B, fun h => B.injective h⟩
      · exact ⟨congrArg A, fun h => A.injective h⟩
      · rintro ⟨hed, hda, hdb, hux, hvx⟩
        apply hux
        apply A.injective
        change A (B (A x)) = A x
        rw [← hda, ← heq, hed]
  · rintro ⟨hc, heu, hev, hbad⟩
    by_cases hdb : d = b
    · subst b
      by_cases hda : d = a
      · subst a
        exact at_both_rows hN d e x u v hdx hc heu hev (by grind)
      · exact at_second_row hN e x a d u v hdx hda hc heu hev
    · by_cases hda : d = a
      · subst a
        exact realized_swap (at_second_row hN e x b d v u hdx hdb (compatible_swap hc) hev heu)
      · by_cases hflip : e = b ∧ v = x
        · apply realized_swap
          apply outside_oriented hN d e x b a v u hdx hdb hda (compatible_swap hc) hev heu
          all_goals grind [Compatible]
        · by_cases hnor : (u = x ∧ e = d) ∨ (u = d ∧ e = x)
          · apply realized_swap
            apply outside_oriented hN d e x b a v u hdx hdb hda (compatible_swap hc) hev heu
            all_goals grind [Compatible]
          · exact outside_oriented hN d e x a b u v hdx hda hdb hc heu hev (by grind) hnor

/-- If the demonstration answer can vary, the image is independent of the
choice of the distinct demonstration input. -/
theorem variable_answer_readings_iff (hN : 5 ≤ Fintype.card I) (d x a b u v : I) (hdx : d ≠ x) :
    (∃ e : I, ∃ w : Input I, readings x w = (a, b, u, v) ∧ Admissible d e x w) ↔
      Compatible x a b u v := by
  classical
  constructor
  · rintro ⟨e, h⟩
    exact ((fixed_readings_iff hN d e x a b u v hdx).mp h).1
  · intro hc
    obtain ⟨e, he⟩ := fresh (S := {u,v,d}) (by
      exact lt_of_le_of_lt Finset.card_le_three (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    exact ⟨e, (fixed_readings_iff hN d e x a b u v hdx).mpr
      ⟨hc, he.1, he.2.1, fun h => he.2.2 h.1⟩⟩


open scoped BigOperators

/-- Distinct quadruples that occur for the fixed demonstration input, with
either allowed demonstration answer. -/
noncomputable def image (d x : I) : Finset (I × I × I × I) := by
  classical
  exact (Finset.univ.filter fun w : Input I => ∃ e, Admissible d e x w).image (readings x)

private noncomputable def fiber (x a b : I) : Finset (I × I) := by
  classical
  exact Finset.univ.filter fun q : I × I => Compatible x a b q.1 q.2

section

variable [DecidableEq I]

private theorem erase_two_card {a b : I} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = Fintype.card I - 2 := by
  rw [Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]
  omega

private theorem fiber_first_eq (x b : I) (hb : b ≠ x) :
    (fiber x x b).card = Fintype.card I - 2 := by
  classical
  have heq : fiber x x b = ((Finset.univ.erase x).erase b).image (fun i => (b, i)) := by
    ext ⟨u,v⟩
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase, Prod.mk.injEq, Compatible, and_true]
    constructor
    · rintro ⟨huv, hu, hv⟩
      have e : b = u := hu.mp trivial
      have hvx : v ≠ x := fun h => hb (hv.mpr h.symm).symm
      exact ⟨v, ⟨fun h => huv (e.symm.trans h.symm), hvx⟩, e, rfl⟩
    · rintro ⟨i, ⟨hib, hix⟩, rfl, rfl⟩
      exact ⟨hib.symm, by simp, ⟨fun h => (hb h.symm).elim, fun h => (hix h.symm).elim⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),
    erase_two_card hb.symm]

private theorem fiber_second_eq (x a : I) (ha : a ≠ x) :
    (fiber x a x).card = Fintype.card I - 2 := by
  classical
  have heq : fiber x a x = (fiber x x a).image Prod.swap := by
    ext ⟨u,v⟩
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨(v,u), compatible_swap h, rfl⟩
    · rintro ⟨⟨i,j⟩, h, e⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact compatible_swap h
  rw [heq, Finset.card_image_of_injective _ Prod.swap_injective, fiber_first_eq x a ha]

private theorem fiber_of_ne (x a b : I) (ha : a ≠ x) (hb : b ≠ x) :
    (fiber x a b).card =
      (Fintype.card I - 1) ^ 2 -
        (if a = b then Fintype.card I - 1 else Fintype.card I - 2) := by
  classical
  let U : Finset I := Finset.univ.erase b
  let V : Finset I := Finset.univ.erase a
  let D := (U ∩ V).image (fun i => (i, i))
  have hsub : D ⊆ U ×ˢ V := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr (Finset.mem_inter.mp hi)
  have heq : fiber x a b = (U ×ˢ V) \ D := by
    ext ⟨u,v⟩
    rw [fiber, Finset.mem_filter]
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_inter,
      Finset.mem_product, Finset.mem_univ, true_and,
      Prod.mk.injEq, D, U, V, Finset.mem_erase, and_true, Compatible]
    constructor
    · intro ⟨huv, hu, hv⟩
      exact ⟨⟨fun e => ha (hu.mpr e.symm).symm, fun e => hb (hv.mpr e.symm).symm⟩,
        fun ⟨i, _, hiu, hiv⟩ => huv (hiu.symm.trans hiv)⟩
    · rintro ⟨⟨hu, hv⟩, hn⟩
      exact ⟨fun e => hn ⟨u, ⟨hu, e ▸ hv⟩, rfl, e⟩,
        ⟨fun e => (ha e.symm).elim, fun e => (hu e.symm).elim⟩,
        ⟨fun e => (hb e.symm).elim, fun e => (hv e.symm).elim⟩⟩
  have hcardU : U.card = Fintype.card I - 1 := by simp [U]
  have hcardV : V.card = Fintype.card I - 1 := by simp [V]
  rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_product, hcardU, hcardV]
  have hD : D.card = (U ∩ V).card :=
    Finset.card_image_of_injective _ (f := fun i : I => (i, i)) (fun _ _ e => congrArg Prod.fst e)
  rw [hD, pow_two]
  by_cases hab : a = b
  · simp [U, V, hab]
  · have hUV : U ∩ V = (Finset.univ.erase a).erase b := by ext i; simp [U, V]
    rw [ite_eq_right hab, hUV, erase_two_card hab]

private theorem diagonal_fiber_card (hN : 5 ≤ Fintype.card I) (x a : I) (ha : a ≠ x) :
    (fiber x a a).card = (Fintype.card I - 1) * (Fintype.card I - 2) := by
  rw [fiber_of_ne x a a ha ha, ite_eq_left rfl, pow_two]
  have ht : Fintype.card I - 1 = (Fintype.card I - 2) + 1 := by omega
  apply Nat.sub_eq_of_eq_add
  calc
    (Fintype.card I - 1) * (Fintype.card I - 1) =
        (Fintype.card I - 1) * ((Fintype.card I - 2) + 1) := congrArg _ ht
    _ = _ := by ring

end

private theorem arithmetic_card (n : ℕ) (hn : 5 ≤ n) :
    (n - 1) * (n - 2) +
      (n - 1) * ((n - 2) + (n - 1) * (n - 2) + (n - 2) * ((n - 1)^2 - (n - 2))) =
        (n - 1) * (n - 2) * (n^2 - 2*n + 4) := by
  let k := n - 2
  have hk : n = k + 2 := by dsimp [k]; omega
  rw [hk]
  have h₁ : k + 2 - 1 = k + 1 := by omega
  have h₂ : k + 2 - 2 = k := by omega
  have h₃ : (k + 1)^2 - k = k^2 + k + 1 := Nat.sub_eq_of_eq_add (by ring)
  have h₄ : (k + 2)^2 - 2 * (k + 2) = k^2 + 2*k := Nat.sub_eq_of_eq_add (by ring)
  rw [h₁, h₂, h₃, h₄]
  ring

/-- Count the distinct four observations for a fixed demonstration input
different from the query input when the demonstration answer can vary. -/
theorem card_image (hN : 5 ≤ Fintype.card I) (d x : I) (hdx : d ≠ x) :
    (image d x).card = (Fintype.card I - 1) * (Fintype.card I - 2) *
      ((Fintype.card I)^2 - 2 * Fintype.card I + 4) := by
  classical
  let C := (Finset.univ : Finset (I × I × I × I)).filter
    (fun r => Compatible x r.1 r.2.1 r.2.2.1 r.2.2.2)
  have hC : image d x = C := by
    ext ⟨a,b,u,v⟩
    simp only [image, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨p, ⟨e, he⟩, hp⟩
      exact (variable_answer_readings_iff hN d x a b u v hdx).mp ⟨e,p,hp,he⟩
    · intro hc
      obtain ⟨e,p,hp,he⟩ := (variable_answer_readings_iff hN d x a b u v hdx).mpr hc
      exact ⟨p, ⟨e,he⟩, hp⟩
  let project (r : I × I × I × I) := (r.1,r.2.1)
  have hfib (a b : I) : (C.filter fun r => project r = (a,b)).card = (fiber x a b).card := by
    let em (s : I × I) : I × I × I × I := (a,b,s.1,s.2)
    have hs : C.filter (fun r => project r = (a,b)) = (fiber x a b).image em := by
      ext ⟨i,j,u,v⟩
      simp only [C, project, fiber, em, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl, rfl⟩
        exact ⟨(u,v), h, rfl, rfl, rfl, rfl⟩
      · rintro ⟨⟨u',v'⟩, h, rfl, rfl, rfl, rfl⟩
        exact ⟨h, rfl, rfl⟩
    rw [hs, Finset.card_image_of_injective _ (fun p q h => congrArg (fun r => r.2.2) h)]
  let n := Fintype.card I
  let K := (n - 1)^2 - (n - 2)
  have hzero : (fiber x x x).card = 0 := by
    simp [fiber, Compatible]
    grind
  have eachX : ∑ b : I, (fiber x x b).card = (n - 1) * (n - 2) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), hzero, add_zero]
    calc
      _ = ∑ _b ∈ Finset.univ.erase x, (n - 2) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact fiber_first_eq x b (Finset.mem_erase.mp hb).1
      _ = _ := by simp [n]
  have eachOther (a : I) (ha : a ≠ x) :
      ∑ b : I, (fiber x a b).card = (n - 2) + (n - 1)*(n - 2) + (n - 2)*K := by
    have hmem : a ∈ Finset.univ.erase x := by simp [ha]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), fiber_second_eq x a ha,
      ← Finset.sum_erase_add _ _ hmem, diagonal_fiber_card hN x a ha]
    have hsum : ∑ b ∈ (Finset.univ.erase x).erase a, (fiber x a b).card =
        (n - 2)*K := by
      calc
        _ = ∑ _b ∈ (Finset.univ.erase x).erase a, K := by
          apply Finset.sum_congr rfl
          intro b hb
          obtain ⟨hba,hbx⟩ := Finset.mem_erase.mp hb
          rw [fiber_of_ne x a b ha (Finset.mem_erase.mp hbx).1, ite_eq_right hba.symm]
        _ = _ := by simp [erase_two_card ha.symm, n]
    rw [hsum]
    ac_rfl
  rw [hC, Finset.card_eq_sum_card_fiberwise (f := project) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp only [Fintype.sum_prod_type, hfib]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), eachX]
  have hsum : ∑ a ∈ Finset.univ.erase x, ∑ b : I, (fiber x a b).card =
      (n - 1) * ((n - 2) + (n - 1)*(n - 2) + (n - 2)*K) := by
    calc
      _ = ∑ _a ∈ Finset.univ.erase x, ((n - 2) + (n - 1)*(n - 2) + (n - 2)*K) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact eachOther a (Finset.mem_erase.mp ha).1
      _ = _ := by simp [n]
  rw [hsum, add_comm]
  exact arithmetic_card n hN

end D5.S3.ConceptDynamics.Coding.DecisionTrees.DemonstratedPermutationReadouts
