/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/SinglePermutationRouting
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/SinglePermutationRouting
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Separate adaptive and fixed query costs for colors routed by one permutation. -/

import D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
import D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Card

/-! One hidden permutation and a public demonstration color select a target key. -/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.SinglePermutationRouting

open Function Finset
open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
open D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

universe u v

variable {I : Type u} {Y : Type v}

/-- Public label maps, demonstration keys, target keys and observed color. -/
structure Routes (I : Type u) (Y : Type v) where
  left : I → Y
  right : I → Y
  a : I
  t : I
  b : I
  c : I
  d : Y

/-- Color fibers avoid concentration in either one or two colors. -/
def Sparse [Fintype I] [DecidableEq Y] (F : I → Y) : Prop :=
  (∀ d : Y, (univ.filter fun x => F x = d).card ≤ Fintype.card I - 5) ∧
  ∀ d e : Y, (univ.filter fun x => F x = d ∨ F x = e).card ≤ Fintype.card I - 2

/-- Both pairs of labels differ, and one demonstration label is the observed color. -/
def Admissible (R : Routes I Y) (p : Equiv.Perm I) : Prop :=
  R.left (p R.a) ≠ R.right (p R.t) ∧ R.left (p R.b) ≠ R.right (p R.c) ∧
  (R.left (p R.a) = R.d ∨ R.right (p R.t) = R.d)

/-- Compatible hidden permutations. -/
abbrev World (R : Routes I Y) := {p : Equiv.Perm I // Admissible R p}

/-- The target uses the same side as the observed demonstration color. -/
def target [DecidableEq Y] (R : Routes I Y) (p : World R) : Y :=
  if R.left (p.val R.a) = R.d then R.left (p.val R.b) else R.right (p.val R.c)

/-- The two branches are feasible and their two distinct target keys lie
outside the demonstration keys. -/
def Hard (R : Routes I Y) : Prop :=
  (∃ p : World R, R.left (p.val R.a) = R.d) ∧
  (∃ p : World R, R.right (p.val R.t) = R.d) ∧
  R.b ≠ R.c ∧ R.b ≠ R.a ∧ R.b ≠ R.t ∧ R.c ≠ R.a ∧ R.c ≠ R.t

/-- The transcript records the actual keys and their permutation entries. -/
def observe {R : Routes I Y} (tree : PassiveProtocol I fun _ => I)
    (p : World R) : List (Σ _ : I, I) :=
  runPassiveProtocol (Response := fun _ => I) (fun i (p : World R) => p.val i) tree p

/-- Fixed query answers as a tuple indexed by the queried keys. -/
def fixedRead {R : Routes I Y} (keys : Finset I) (p : World R) : keys → I :=
  fun i => p.val i.val

variable [Fintype I] [DecidableEq I] [DecidableEq Y]

omit [DecidableEq I] in
private theorem sparse_size {F : I → Y} (hF : Sparse F) (i : I) :
    6 ≤ Fintype.card I := by
  have hi : i ∈ univ.filter (fun x => F x = F i) := by simp
  have hp := Finset.card_pos.mpr ⟨i, hi⟩
  have h := hF.1 (F i)
  omega

private theorem fresh_avoiding {F : I → Y} (hF : Sparse F) (d : Y)
    (A : Finset I) (hc : A.card ≤ 4) (hn : 6 ≤ Fintype.card I) :
    ∃ x ∉ A, F x ≠ d := by
  let T := univ.filter (fun x => F x = d)
  have hcard : (A ∪ T).card < (univ : Finset I).card := by
    have h := (Finset.card_union_le A T).trans (Nat.add_le_add hc (hF.1 d))
    rw [card_univ]
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp [T] at hx
  exact ⟨x, hx.1, hx.2⟩

private theorem fresh_avoiding_two {F : I → Y} (hF : Sparse F) (d e : Y)
    (A : Finset I) (hc : A.card ≤ 1) (hn : 6 ≤ Fintype.card I) :
    ∃ x ∉ A, F x ≠ d ∧ F x ≠ e := by
  let T := univ.filter (fun x => F x = d ∨ F x = e)
  have hcard : (A ∪ T).card < (univ : Finset I).card := by
    have h := (Finset.card_union_le A T).trans (Nat.add_le_add hc (hF.2 d e))
    rw [card_univ]
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp [T] at hx
  exact ⟨x, hx.1, hx.2⟩

omit [Fintype I] in
private theorem patch_injective {A : Finset I} {f : I → I} (hf : Set.InjOn f ↑A)
    {k x : I} (hk : k ∉ A) (hx : x ∉ A.image f) :
    Set.InjOn (update f k x) (↑(insert k A) : Set I) := by
  intro i hi j hj he
  simp only [Finset.mem_coe, Finset.mem_insert] at hi hj
  rcases eq_or_ne i k with rfl | hik
  · by_contra hkj
    have hjk : j ≠ i := Ne.symm hkj
    rw [update_self, update_of_ne hjk] at he
    exact hx (mem_image.mpr ⟨j, hj.resolve_left hjk, he.symm⟩)
  · rcases eq_or_ne j k with rfl | hjk
    · rw [update_of_ne hik, update_self] at he
      exact (hx (mem_image.mpr ⟨i, hi.resolve_left hik, he⟩)).elim
    · rw [update_of_ne hik, update_of_ne hjk] at he
      exact hf (hi.resolve_left hik) (hj.resolve_left hjk) he

omit [DecidableEq I] in
private theorem extend_map (A : Finset I) (f : I → I) (hf : Set.InjOn f ↑A) :
    ∃ p : Equiv.Perm I, ∀ i ∈ A, p i = f i := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : A → I)
    (fun i : A => f i.val) Subtype.val_injective (fun _ _ h => Subtype.ext (hf
      (Subtype.property _) (Subtype.property _) h))
  exact ⟨p, fun i hi => hp ⟨i, hi⟩⟩

private def reversed (R : Routes I Y) : Routes I Y :=
  ⟨R.right, R.left, R.t, R.a, R.c, R.b, R.d⟩

private def reverseWorld (R : Routes I Y) (p : World R) : World (reversed R) := by
  refine ⟨p.val, ?_⟩
  exact ⟨p.prop.1.symm, p.prop.2.1.symm, p.prop.2.2.symm⟩

private def from_reverse (R : Routes I Y) (p : World (reversed R)) : World R := by
  refine ⟨p.val, ?_⟩
  exact ⟨p.prop.1.symm, p.prop.2.1.symm, p.prop.2.2.symm⟩

omit [Fintype I] [DecidableEq I] in
/-- Agreeing with the fixed answers is enough to recover the routed target. -/
private theorem fixed_from (R : Routes I Y) (A : Finset I)
    (h : ∀ p q : World R, (∀ i ∈ A, p.val i = q.val i) → target R p = target R q) :
    ∃ decode, (target R) = decode ∘ (fixedRead A) := by
  let f := target R
  let g := fixedRead (R := R) A
  let _ : Nonempty Y := ⟨R.d⟩
  apply (factorsThrough_iff f).1
  intro p q e
  exact h p q fun i hi => congrFun e ⟨i, hi⟩

omit [Fintype I] in
private theorem fixed_three (R : Routes I Y) :
    ∃ A : Finset I, A.card ≤ 3 ∧ ∃ decode, target R = decode ∘ fixedRead A := by
  refine ⟨{R.a, R.b, R.c}, card_le_three, fixed_from R _ fun p q h => ?_⟩
  have ha := h R.a (by simp)
  have hb := h R.b (by simp)
  have hc := h R.c (by simp)
  simp [target, ha, hb, hc]

omit [Fintype I] in
private theorem fixed_two_else (R : Routes I Y) (hR : ¬ Hard R) :
    ∃ A : Finset I, A.card ≤ 2 ∧ ∃ decode, target R = decode ∘ fixedRead A := by
  have both (i : I) (h : ∀ p q : World R, p.val i = q.val i →
      (R.left (p.val R.a) = R.d ↔ R.left (q.val R.a) = R.d))
      (j k : I) (hj : R.b ∈ ({j, k} : Finset I)) (hk : R.c ∈ ({j, k} : Finset I))
      (hi : i ∈ ({j, k} : Finset I)) :
      ∃ A : Finset I, A.card ≤ 2 ∧ ∃ decode, target R = decode ∘ fixedRead A := by
    refine ⟨{j, k}, card_le_two, fixed_from R _ fun p q e => ?_⟩
    have hb := e R.b hj
    have hc := e R.c hk
    by_cases hp : R.left (p.val R.a) = R.d
    · simp [target, hp, (h p q (e i hi)).mp hp, hb]
    · simp [target, hp, mt (h p q (e i hi)).mpr hp, hc]
  have side_a (p q : World R) (e : p.val R.a = q.val R.a) :
      (R.left (p.val R.a) = R.d ↔ R.left (q.val R.a) = R.d) := by rw [e]
  have side_t (p q : World R) (e : p.val R.t = q.val R.t) :
      (R.left (p.val R.a) = R.d ↔ R.left (q.val R.a) = R.d) := by
    have eq (w : World R) : R.left (w.val R.a) = R.d ↔ R.right (w.val R.t) ≠ R.d :=
      ⟨fun h k => w.prop.1 (h.trans k.symm), fun h => w.prop.2.2.resolve_right h⟩
    rw [eq p, eq q, e]
  by_cases hL : ∃ p : World R, R.left (p.val R.a) = R.d
  · by_cases hG : ∃ p : World R, R.right (p.val R.t) = R.d
    · by_cases e : R.b = R.c
      · exact both R.a side_a R.a R.b (by simp) (by simp [← e]) (by simp)
      · by_cases hba : R.b = R.a
        · exact both R.a side_a R.b R.c (by simp) (by simp) (by simp [← hba])
        · by_cases hbt : R.b = R.t
          · exact both R.t side_t R.b R.c (by simp) (by simp) (by simp [← hbt])
          · by_cases hca : R.c = R.a
            · exact both R.a side_a R.b R.c (by simp) (by simp) (by simp [← hca])
            · by_cases hct : R.c = R.t
              · exact both R.t side_t R.b R.c (by simp) (by simp) (by simp [← hct])
              · exact (hR ⟨hL, hG, e, hba, hbt, hca, hct⟩).elim
    · refine ⟨{R.b}, by simp, fixed_from R _ fun p q h => ?_⟩
      have left (w : World R) : R.left (w.val R.a) = R.d :=
        w.prop.2.2.resolve_right (fun hh => hG ⟨w, hh⟩)
      simp [target, left, h R.b (by simp)]
  · refine ⟨{R.c}, by simp, fixed_from R _ fun p q h => ?_⟩
    have right (w : World R) : R.left (w.val R.a) ≠ R.d := fun he => hL ⟨w, he⟩
    simp [target, right, h R.c (by simp)]

omit [Fintype I] in
private theorem patch_keep {f : I → I} {A : Finset I} {k x : I} (hk : k ∉ A) :
    ∀ j ∈ A, update f k x j = f j := by
  intro j hj
  apply update_of_ne
  exact fun he => hk (he ▸ hj)

omit [DecidableEq Y] in
private theorem extend_two_keys (R : Routes I Y) (p : Equiv.Perm I)
    (hb : R.b ≠ R.a ∧ R.b ≠ R.t) (hc : R.c ≠ R.a ∧ R.c ≠ R.t)
    (hbc : R.b ≠ R.c) {x y : I} (hx : x ≠ p R.a ∧ x ≠ p R.t)
    (hy : y ≠ p R.a ∧ y ≠ p R.t) (hxy : x ≠ y) :
    ∃ q : Equiv.Perm I, q R.a = p R.a ∧ q R.t = p R.t ∧ q R.b = x ∧ q R.c = y := by
  let A : Finset I := {R.a, R.t}
  have hbA : R.b ∉ A := by simp [A, hb.1, hb.2]
  have hcA : R.c ∉ insert R.b A := by simp [A, hbc.symm, hc.1, hc.2]
  let f := update (p : I → I) R.b x
  have hxi : x ∉ A.image (p : I → I) := by simpa [A] using hx
  have hf : Set.InjOn f (↑(insert R.b A) : Set I) :=
    patch_injective p.injective.injOn hbA hxi
  have hyi : y ∉ (insert R.b A).image f := by
    simpa [A, f, update_of_ne hb.1.symm, update_of_ne hb.2.symm] using ⟨hxy.symm, hy⟩
  let g := update f R.c y
  have hg := patch_injective hf hcA hyi
  obtain ⟨q, hq⟩ := extend_map _ _ hg
  have ha := hq R.a (by simp [A])
  have ht := hq R.t (by simp [A])
  have h₁ := hq R.b (by simp)
  have h₂ := hq R.c (by simp)
  simp only [f, update_of_ne hc.1.symm, update_of_ne hc.2.symm, update_of_ne hb.1.symm,
    update_of_ne hb.2.symm, update_of_ne hbc, update_self] at ha ht h₁ h₂
  exact ⟨q, ha, ht, h₁, h₂⟩

private theorem free_three {F : I → Y} (hF : Sparse F) (a : I) :
    ∃ x y z : I, x ≠ a ∧ y ≠ a ∧ z ≠ a ∧ F x ≠ F y ∧ F x ≠ F z ∧ F y ≠ F z := by
  have hn := sparse_size hF a
  obtain ⟨x, hx, _⟩ := fresh_avoiding hF (F a) {a} (by simp) hn
  obtain ⟨y, hy, hyx⟩ := fresh_avoiding hF (F x) {a} (by simp) hn
  obtain ⟨z, hz, hzx, hzy⟩ := fresh_avoiding_two hF (F x) (F y) {a} (by simp) hn
  exact ⟨x, y, z, by simpa using hx, by simpa using hy, by simpa using hz,
    hyx.symm, hzx.symm, hzy.symm⟩

private theorem choose_other_row (a x y z : I) (hn : 6 ≤ Fintype.card I) :
    ∃ w, w ≠ a ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  let A : Finset I := {a, x, y, z}
  have hcard : A.card < (univ : Finset I).card := by
    rw [card_univ]
    exact card_le_four.trans_lt ((by decide : 4 < 6).trans_le hn)
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨w, by simpa [A] using hw⟩

omit [Fintype I] [DecidableEq I] in
private theorem choose_pair {F : I → Y} {x y z : I}
    (hxy : F x ≠ F y) (hxz : F x ≠ F z) (hyz : F y ≠ F z) (e : Y) :
    ∃ s t : I, (s = x ∨ s = y ∨ s = z) ∧ (t = x ∨ t = y ∨ t = z) ∧
      F s ≠ e ∧ F t ≠ e ∧ F s ≠ F t := by
  by_cases hx : F x = e
  · exact ⟨y, z, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
      hx ▸ hxy.symm, hx ▸ hxz.symm, hyz⟩
  · by_cases hy : F y = e
    · exact ⟨x, z, Or.inl rfl, Or.inr (Or.inr rfl), hx, hy ▸ hyz.symm, hxz⟩
    · exact ⟨x, y, Or.inl rfl, Or.inr (Or.inl rfl), hx, hy, hxy⟩


omit [DecidableEq Y] in
private theorem extend_at (p : Equiv.Perm I) (A : Finset I) {k x : I}
    (hk : k ∉ A) (hx : x ∉ A.image (p : I → I)) :
    ∃ q : Equiv.Perm I, (∀ j ∈ A, q j = p j) ∧ q k = x := by
  obtain ⟨q, hq⟩ := extend_map _ _ (patch_injective p.injective.injOn hk hx)
  exact ⟨q, fun j hj => (hq j (mem_insert_of_mem hj)).trans (patch_keep hk j hj),
    (hq k (mem_insert_self _ _)).trans (update_self k x p)⟩

private theorem sparse_injective_six {F : I → Y} (hF : Sparse F)
    (hn : Fintype.card I = 6) : Injective F := by
  intro x y h
  by_contra hxy
  have hsub : ({x, y} : Finset I) ⊆ univ.filter (fun z => F z = F x) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · simp
    · simp [h]
  have htwo : 2 ≤ (univ.filter fun z => F z = F x).card := by
    simpa [hxy] using card_le_card hsub
  have hm := hF.1 (F x)
  omega

private theorem choose_exchange_rows (R : Routes I Y) (p : Equiv.Perm I)
    (hF : Sparse R.left) (hG : Sparse R.right) (hn : Fintype.card I = 6) :
    ∃ x y : I, (x ≠ p R.a ∧ x ≠ p R.t) ∧ (y ≠ p R.a ∧ y ≠ p R.t) ∧
      x ≠ y ∧ R.left x ≠ R.right y ∧ R.left y ≠ R.right x := by
  let A : Finset I := {p R.a, p R.t}
  obtain ⟨x, hx, _⟩ := fresh_avoiding hF R.d A (card_le_two.trans (by decide)) (by omega)
  let T := univ.filter (fun y => R.right y = R.left x)
  let U := univ.filter (fun y => R.left y = R.right x)
  let B : Finset I := insert x A ∪ T ∪ U
  have h₁ := (card_union_le (insert x A) T)
  have h₂ := (card_union_le (insert x A ∪ T) U)
  have h₃ : (insert x A).card ≤ 3 := card_le_three
  have hT : T.card ≤ 1 := by simpa [T, hn] using hG.1 (R.left x)
  have hU : U.card ≤ 1 := by simpa [U, hn] using hF.1 (R.right x)
  have hB : B.card < (univ : Finset I).card := by
    rw [card_univ, hn]
    change ((insert x A ∪ T) ∪ U).card < 6
    omega
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card hB
  have hy' : y ≠ x ∧ (y ≠ p R.a ∧ y ≠ p R.t) ∧
      R.right y ≠ R.left x ∧ R.left y ≠ R.right x := by
    simpa [B, A, T, U, and_assoc] using hy
  exact ⟨x, y, by simpa [A] using hx, hy'.2.1, hy'.1.symm,
    hy'.2.2.1.symm, hy'.2.2.2⟩

omit [Fintype I] in
private theorem left_pair (R : Routes I Y) (p : Equiv.Perm I) (k : I) (A : Finset I)
    (hagree : ∀ i ∈ A, i ≠ R.b ∧ i ≠ k)
    (ha : R.a ≠ R.b ∧ R.a ≠ k) (ht : R.t ≠ R.b ∧ R.t ≠ k)
    (hl : R.left (p R.a) = R.d) (hD : R.left (p R.a) ≠ R.right (p R.t))
    (hb : R.left (p R.b) ≠ R.right (p R.c))
    (hq : R.left (p k) ≠ R.right (p (Equiv.swap R.b k R.c)))
    (hd : R.left (p R.b) ≠ R.left (p k)) :
    ∃ v z : World R, R.left (v.val R.a) = R.d ∧ R.left (z.val R.a) = R.d ∧
      (∀ i ∈ A, v.val i = z.val i) ∧ target R v ≠ target R z := by
  let q := (Equiv.swap R.b k).trans p
  have q_a : q R.a = p R.a := by simp [q, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
  have q_t : q R.t = p R.t := by simp [q, Equiv.swap_apply_of_ne_of_ne ht.1 ht.2]
  have q_b : q R.b = p k := by simp [q]
  have hl' : R.left (q R.a) = R.d := by simpa [q_a] using hl
  have hq' : Admissible R q := by
    refine ⟨by simpa [q_a, q_t] using hD, ?_, Or.inl hl'⟩
    rw [q_b]
    exact hq
  refine ⟨⟨p, hD, hb, Or.inl hl⟩, ⟨q, hq'⟩, hl, hl', ?_, ?_⟩
  · intro i hi
    simp [q, Equiv.swap_apply_of_ne_of_ne (hagree i hi).1 (hagree i hi).2]
  · change (if R.left (p R.a) = R.d then R.left (p R.b) else R.right (p R.c)) ≠
      (if R.left (q R.a) = R.d then R.left (q R.b) else R.right (q R.c))
    simpa [hl, hl', q_b] using hd

private theorem left_demo_avoiding (R : Routes I Y) (hG : Sparse R.right)
    (p : World R) (hp : R.left (p.val R.a) = R.d)
    (S : Finset I) (hs : S.card ≤ 3) (ha : p.val R.a ∉ S) :
    ∃ q : Equiv.Perm I, q R.a = p.val R.a ∧ R.right (q R.t) ≠ R.d ∧ q R.t ∉ S := by
  by_cases h : R.a = R.t
  · refine ⟨p.val, rfl, ?_, h ▸ ha⟩
    exact fun he => p.prop.1 (hp.trans he.symm)
  · have hc : (insert (p.val R.a) S).card ≤ 4 := (card_insert_le _ _).trans (by omega)
    obtain ⟨z, hz, hg⟩ := fresh_avoiding hG R.d (insert (p.val R.a) S) hc
      (sparse_size hG R.a)
    simp only [mem_insert, not_or] at hz
    obtain ⟨q, hq, hqt⟩ := extend_at p.val {R.a} (k := R.t) (x := z)
      (by simp [Ne.symm h]) (by simpa using hz.1)
    exact ⟨q, hq _ (by simp), by rwa [hqt], by rw [hqt]; exact hz.2⟩

private theorem left_collision (R : Routes I Y) (hF : Sparse R.left)
    (hG : Sparse R.right) (hR : Hard R) (A : Finset I) (hA : A.card ≤ 2) (hb : R.b ∉ A) :
    ∃ p q : World R, R.left (p.val R.a) = R.d ∧ R.left (q.val R.a) = R.d ∧
      (∀ i ∈ A, p.val i = q.val i) ∧ target R p ≠ target R q := by
  obtain ⟨hL, _, hbc, hba, hbt, hca, hct⟩ := hR
  obtain ⟨p₀, hl₀⟩ := hL
  have hn := sparse_size hF R.a
  let K : Finset I := {R.a, R.t, R.b, R.c}
  -- Use an unqueried exterior key, or exchange the two target keys at the six-point boundary.
  by_cases hspare : ∃ k, k ∉ A ∧ k ∉ K
  · obtain ⟨k, hkA, hkK⟩ := hspare
    have hk : k ≠ R.a ∧ k ≠ R.t ∧ k ≠ R.b ∧ k ≠ R.c := by simpa [K] using hkK
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := free_three hF (p₀.val R.a)
    obtain ⟨w, hwa, hwx, hwy, hwz⟩ := choose_other_row (p₀.val R.a) x y z hn
    obtain ⟨s, t, hs, ht, hsg, htg, hst⟩ := choose_pair hxy hxz hyz (R.right w)
    have source (v : I) (hv : v = x ∨ v = y ∨ v = z) : v ≠ p₀.val R.a ∧ v ≠ w := by
      rcases hv with rfl | rfl | rfl
      · exact ⟨hx, hwx.symm⟩
      · exact ⟨hy, hwy.symm⟩
      · exact ⟨hz, hwz.symm⟩
    have hsa := source s hs
    have hta := source t ht
    obtain ⟨u, hua, hut, hD⟩ := left_demo_avoiding R hG p₀ hl₀ {s, t, w} card_le_three
      (by simp [hsa.1.symm, hta.1.symm, hwa.symm])
    simp only [mem_insert, mem_singleton, not_or] at hD
    obtain ⟨p, hpa, hpt, hpb, hpc⟩ := extend_two_keys R u ⟨hba, hbt⟩ ⟨hca, hct⟩ hbc
      ⟨by rw [hua]; exact hsa.1, Ne.symm hD.1⟩
      ⟨by rw [hua]; exact hwa, Ne.symm hD.2.2⟩ hsa.2
    have hto : t ≠ p R.a := by
      rw [hpa, hua]
      exact hta.1
    have hts : t ≠ s := fun he => hst (congrArg R.left he.symm)
    have htK : t ∉ K.image (p : I → I) := by
      simpa [K, hpt, hpb, hpc, and_assoc] using ⟨hto, Ne.symm hD.2.1, hts, hta.2⟩
    obtain ⟨q, hq, hqk⟩ := extend_at p K hkK htK
    have qa : q R.a = p₀.val R.a := (hq R.a (by simp [K])).trans (hpa.trans hua)
    have qt : q R.t = u R.t := (hq R.t (by simp [K])).trans hpt
    have qb : q R.b = s := (hq R.b (by simp [K])).trans hpb
    have qc : q R.c = w := (hq R.c (by simp [K])).trans hpc
    apply left_pair R q k A
    · exact fun i hi => ⟨fun he => hb (he ▸ hi), fun he => hkA (he ▸ hi)⟩
    · exact ⟨hba.symm, hk.1.symm⟩
    · exact ⟨hbt.symm, hk.2.1.symm⟩
    · rwa [qa]
    · rw [qa, qt, hl₀]
      exact hut.symm
    · simpa [qb, qc] using hsg
    · simpa [hqk, Equiv.swap_apply_of_ne_of_ne hbc.symm hk.2.2.2.symm, qc] using htg
    · simpa [qb, hqk] using hst
  · have nofresh : (univ : Finset I) ⊆ A ∪ K := by
      intro i _
      by_contra hi
      exact hspare ⟨i, by simpa using hi⟩
    have hc := card_le_card nofresh
    have hK : K.card ≤ 4 := card_le_four
    have hu := card_union_le A K
    rw [card_univ] at hc
    have h6 : Fintype.card I = 6 := by omega
    have hcA : R.c ∉ A := by
      intro hin
      have he : A ∪ K = A.erase R.c ∪ K := by
        ext x
        by_cases h : x = R.c
        · subst x
          simp [K]
        · simp [h]
      have hu' := card_union_le (A.erase R.c) K
      rw [card_erase_of_mem hin, ← he] at hu'
      omega
    obtain ⟨x, y, hx, hy, hxy, hxy', hyx'⟩ := choose_exchange_rows R p₀.val hF hG h6
    obtain ⟨q, qa, qt, qb, qc⟩ := extend_two_keys R p₀.val ⟨hba, hbt⟩ ⟨hca, hct⟩ hbc hx hy hxy
    apply left_pair R q R.c A
    · exact fun i hi => ⟨fun he => hb (he ▸ hi), fun he => hcA (he ▸ hi)⟩
    · exact ⟨hba.symm, hca.symm⟩
    · exact ⟨hbt.symm, hct.symm⟩
    · rwa [qa]
    · rw [qa, qt]
      exact p₀.prop.1
    · simpa [qb, qc] using hxy'
    · simpa [qb, qc] using hyx'
    · rw [qb, qc]
      exact fun he => hxy (sparse_injective_six hF h6 he)

private theorem cross_world (R : Routes I Y) (hG : Sparse R.right)
    (hbc : R.b ≠ R.c) (hb : R.b ≠ R.a ∧ R.b ≠ R.t) (hc : R.c ≠ R.a ∧ R.c ≠ R.t)
    (p : World R) (hp : R.left (p.val R.a) = R.d)
    {x y : I} (hx : x ≠ p.val R.a) (hy : y ≠ p.val R.a)
    (hxy : x ≠ y) (hd : R.left x ≠ R.right y) :
    ∃ q : World R, R.left (q.val R.a) = R.d ∧ q.val R.b = x ∧ q.val R.c = y := by
  obtain ⟨u, ha, ht, hD⟩ := left_demo_avoiding R hG p hp {x, y} (card_le_two.trans (by decide))
    (by simp [hx.symm, hy.symm])
  simp only [mem_insert, mem_singleton, not_or] at hD
  obtain ⟨q, qa, qt, qb, qc⟩ := extend_two_keys R u hb hc hbc
    ⟨by rwa [ha], Ne.symm hD.1⟩ ⟨by rwa [ha], Ne.symm hD.2⟩ hxy
  have hq : R.left (q R.a) = R.d := by rwa [qa, ha]
  refine ⟨⟨q, ?_⟩, hq, qb, qc⟩
  exact ⟨by rw [hq, qt]; exact ht.symm, by rwa [qb, qc], Or.inl hq⟩

private theorem cross_collision (R : Routes I Y) (hF : Sparse R.left)
    (hG : Sparse R.right) (hR : Hard R) :
    ∃ p q : World R, R.left (p.val R.a) = R.d ∧ R.right (q.val R.t) = R.d ∧
      p.val R.b = q.val R.b ∧ p.val R.c = q.val R.c ∧ target R p ≠ target R q := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, hbc, hba, hbt, hca, hct⟩ := hR
  have hn := sparse_size hF R.a
  obtain ⟨x, hx, _⟩ := fresh_avoiding hF R.d {p.val R.a, q.val R.t}
    (card_le_two.trans (by decide)) hn
  obtain ⟨y, hy, hyx⟩ := fresh_avoiding hG (R.left x) {x, p.val R.a, q.val R.t}
    (card_le_three.trans (by decide)) hn
  simp only [mem_insert, mem_singleton, not_or] at hx hy
  obtain ⟨v, hv, vb, vc⟩ := cross_world R hG hbc ⟨hba, hbt⟩ ⟨hca, hct⟩ p hp
    hx.1 hy.2.1 (Ne.symm hy.1) hyx.symm
  obtain ⟨w, hw, wc, wb⟩ := cross_world (reversed R) hF hbc.symm ⟨hct, hca⟩
    ⟨hbt, hba⟩ (reverseWorld R q) hq hy.2.2 hx.2 hy.1 hyx
  refine ⟨v, from_reverse R w, hv, hw, vb.trans wb.symm, vc.trans wc.symm, ?_⟩
  have hw' : R.left (w.val R.a) ≠ R.d := fun h => w.prop.1 (hw.trans h.symm)
  change (if R.left (v.val R.a) = R.d then R.left (v.val R.b) else R.right (v.val R.c)) ≠
    (if R.left (w.val R.a) = R.d then R.left (w.val R.b) else R.right (w.val R.c))
  rw [ite_eq_left hv, ite_eq_right hw', vb]
  change R.left x ≠ R.right (w.val (reversed R).b)
  rw [wc]
  exact hyx.symm

omit [Fintype I] [DecidableEq I] in
private theorem reverse_target (R : Routes I Y) (w : World (reversed R))
    (h : (reversed R).left (w.val (reversed R).a) = R.d) :
    target R (from_reverse R w) = target (reversed R) w := by
  have h' : R.left (w.val R.a) ≠ R.d := fun he => w.prop.1 (h.trans he.symm)
  have h'' : R.right (w.val R.t) = R.d := h
  simp [target, from_reverse, reversed, h', h'']

/-- At most two fixed entries always admit a collision in the hard case.
The branch can be kept fixed if the corresponding target key is unread. -/
theorem collisions (R : Routes I Y) (hF : Sparse R.left) (hG : Sparse R.right)
    (hR : Hard R) (A : Finset I) (hA : A.card ≤ 2) :
    (R.b ∉ A → ∃ p q : World R, R.left (p.val R.a) = R.d ∧ R.left (q.val R.a) = R.d ∧
      fixedRead A p = fixedRead A q ∧ target R p ≠ target R q) ∧
    (R.c ∉ A → ∃ p q : World R, R.right (p.val R.t) = R.d ∧ R.right (q.val R.t) = R.d ∧
      fixedRead A p = fixedRead A q ∧ target R p ≠ target R q) ∧
    (R.b ∈ A → R.c ∈ A → ∃ p q : World R, R.left (p.val R.a) = R.d ∧
      R.right (q.val R.t) = R.d ∧ fixedRead A p = fixedRead A q ∧ target R p ≠ target R q) := by
  refine ⟨fun hb => ?_, fun hc => ?_, fun hb hc => ?_⟩
  · obtain ⟨p, q, hp, hq, h, ht⟩ := left_collision R hF hG hR A hA hb
    exact ⟨p, q, hp, hq, funext fun i => h i.val i.prop, ht⟩
  · obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, hbc, hba, hbt, hca, hct⟩ := hR
    have hr : Hard (reversed R) :=
      ⟨⟨reverseWorld R q, hq⟩, ⟨reverseWorld R p, hp⟩, hbc.symm, hct, hca, hbt, hba⟩
    obtain ⟨v, w, hv, hw, h, ht⟩ := left_collision (reversed R) hG hF hr A hA hc
    refine ⟨from_reverse R v, from_reverse R w, hv, hw, funext fun i => h i.val i.prop, ?_⟩
    rwa [reverse_target R v hv, reverse_target R w hw]
  · obtain ⟨p, q, hp, hq, hpb, hpc, h⟩ := cross_collision R hF hG hR
    have sub : ({R.b, R.c} : Finset I) ⊆ A := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have eq := eq_of_subset_of_card_le sub (by simpa [hR.2.2.1] using hA)
    refine ⟨p, q, hp, hq, funext fun i => ?_, h⟩
    have hi : i.val ∈ ({R.b, R.c} : Finset I) := eq ▸ i.prop
    simp only [mem_insert, mem_singleton] at hi
    change p.val i.val = q.val i.val
    rcases hi with hi | hi
    · rwa [hi]
    · rwa [hi]

/-- Existence of a fixed set of queried entries and a decoder within the budget. -/
def Fixed (R : Routes I Y) (k : ℕ) : Prop :=
  ∃ A : Finset I, A.card ≤ k ∧ ∃ decode, target R = decode ∘ fixedRead A

/-- Existence of a deterministic protocol with a decoder and the stated
budget on its actual run on every compatible input. -/
def Adaptive (R : Routes I Y) (k : ℕ) : Prop :=
  ∃ (P : PassiveProtocol I fun _ => I) (decode : List (Σ _ : I, I) → Y),
    target R = decode ∘ observe P ∧ ∀ w : World R, (observe P w).length ≤ k

private theorem blocked_fixed (R : Routes I Y) (hF : Sparse R.left) (hG : Sparse R.right)
    (hh : Hard R) (A : Finset I) (hA : A.card ≤ 2) :
    ∃ p q : World R, fixedRead A p = fixedRead A q ∧ target R p ≠ target R q := by
  obtain ⟨left, right, cross⟩ := collisions R hF hG hh A hA
  by_cases hb : R.b ∈ A
  · by_cases hc : R.c ∈ A
    · obtain ⟨p, q, _, _, he, hne⟩ := cross hb hc
      exact ⟨p, q, he, hne⟩
    · obtain ⟨p, q, _, _, he, hne⟩ := right hc
      exact ⟨p, q, he, hne⟩
  · obtain ⟨p, q, _, _, he, hne⟩ := left hb
    exact ⟨p, q, he, hne⟩

/-- Three fixed queries suffice. Two suffice exactly outside the hard case.
In the hard case a budget is feasible precisely when it is at least three. -/
theorem fixed_budget (R : Routes I Y) (hF : Sparse R.left) (hG : Sparse R.right) (k : ℕ) :
    Fixed R 3 ∧ (Fixed R 2 ↔ ¬ Hard R) ∧ (Hard R → (Fixed R k ↔ 3 ≤ k)) := by
  have lower (hh : Hard R) : ¬ Fixed R 2 := by
    rintro ⟨A, hA, hdec⟩
    obtain ⟨p, q, he, hne⟩ := blocked_fixed R hF hG hh A hA
    let _ : Nonempty (World R) := ⟨p⟩
    exact hne ((target_recovery_criterion (fixedRead A) (target R)).1.mp hdec he)
  refine ⟨fixed_three R, ⟨fun h hh => lower hh h, fixed_two_else R⟩, fun hh => ?_⟩
  constructor
  · rintro ⟨A, hA, hdec⟩
    by_contra hn
    exact lower hh ⟨A, by omega, hdec⟩
  · intro hk
    obtain ⟨A, hA, hdec⟩ := fixed_three R
    exact ⟨A, hA.trans hk, hdec⟩

omit [Fintype I] [DecidableEq I] in
private theorem adaptive_two (R : Routes I Y) : Adaptive R 2 := by
  let P : PassiveProtocol I fun _ => I :=
    .query R.a (fun x => .query (if R.left x = R.d then R.b else R.c) (fun _ => .stop))
  let decode (L : List (Σ _ : I, I)) : Y :=
    match L with
    | x :: y :: _ => if R.left x.2 = R.d then R.left y.2 else R.right y.2
    | _ => R.d
  refine ⟨P, decode, ?_, ?_⟩
  · funext w
    by_cases h : R.left (w.val R.a) = R.d <;>
      simp [P, decode, observe, runPassiveProtocol, target, h]
  · intro w
    simp [P, observe, runPassiveProtocol]

omit [Fintype I] [DecidableEq I] [DecidableEq Y] in
private theorem equal_under_one {R : Routes I Y} (i : I)
    (next : I → PassiveProtocol I (fun _ => I)) (p q : World R)
    (hi : p.val i = q.val i) (hp : (observe (.query i next) p).length ≤ 1)
    (hq : (observe (.query i next) q).length ≤ 1) :
    observe (.query i next) p = observe (.query i next) q := by
  simp only [observe, runPassiveProtocol, List.length_cons] at hp hq
  have ep : (observe (next (p.val i)) p).length = 0 := by
    unfold observe
    omega
  have eq : (observe (next (q.val i)) q).length = 0 := by
    unfold observe
    omega
  have hp' := List.length_eq_zero_iff.mp ep
  have hq' := List.length_eq_zero_iff.mp eq
  change ⟨i, p.val i⟩ :: observe (next (p.val i)) p =
    ⟨i, q.val i⟩ :: observe (next (q.val i)) q
  rw [hp', hq', hi]

/-- Adaptive recovery takes at most two queries, and in the hard case two
are necessary. The budget counts only queries on compatible inputs. -/
theorem adaptive_budget (R : Routes I Y) (hF : Sparse R.left) (hG : Sparse R.right) (k : ℕ) :
    Adaptive R 2 ∧ (Hard R → (Adaptive R k ↔ 2 ≤ k)) := by
  refine ⟨adaptive_two R, fun hh => ⟨?_, ?_⟩⟩
  · rintro ⟨P, decode, hd, hb⟩
    by_contra hk
    have hsmall (p : World R) : (observe P p).length ≤ 1 := (hb p).trans (by omega)
    have contradict (p q : World R) (he : observe P p = observe P q)
        (hne : target R p ≠ target R q) : False := by
      apply hne
      rw [hd]
      exact congrArg decode he
    cases P with
    | stop =>
      obtain ⟨p, q, _, hne⟩ := blocked_fixed R hF hG hh ∅ (by simp)
      exact contradict p q rfl hne
    | query i next =>
      obtain ⟨p, q, he, hne⟩ := blocked_fixed R hF hG hh {i} (by simp)
      have hi : p.val i = q.val i := congrFun he ⟨i, by simp⟩
      exact contradict p q (equal_under_one i next p q hi (hsmall p) (hsmall q)) hne
  · intro hk
    obtain ⟨P, decode, hd, hb⟩ := adaptive_two R
    exact ⟨P, decode, hd, fun p => (hb p).trans hk⟩

end D5.S3.ConceptDynamics.Coding.DecisionTrees.SinglePermutationRouting
