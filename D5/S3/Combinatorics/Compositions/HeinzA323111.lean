/- GID: D5/S3/Combinatorics/Compositions/HeinzA323111
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Compositions/HeinzA323111
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The normalized half-total range count for ordered compositions tends to one. -/

import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.SpecificLimits.Normed

namespace D5.S3.Combinatorics.Compositions.HeinzA323111

open Filter Topology
open scoped BigOperators

private def HasRange (n : ℕ) (c : Composition (2 * n)) : Prop :=
  ∃ m M, m ∈ c.blocks ∧ M ∈ c.blocks ∧ M - m = n ∧
    ∀ p ∈ c.blocks, m ≤ p ∧ p ≤ M

/-- Ordered compositions of `2 * n` with largest part minus smallest part equal to `n`. -/
noncomputable def count (n : ℕ) : ℕ := Nat.card {c : Composition (2 * n) // HasRange n c}

-- The mark is at position left.length, with positions numbered from zero.
@[ext] private structure Mark (n : ℕ) where
  left : List ℕ
  part : ℕ
  right : List ℕ
  positive : 0 < part
  rest_pos : ∀ p ∈ left ++ right, 0 < p
  total : left.sum + part + right.sum = n

private def Mark.join {n : ℕ} (s : Mark n) : Composition n where
  blocks := s.left ++ s.part :: s.right
  blocks_pos := by
    simp only [List.mem_append, List.mem_cons]
    rintro p (hp | rfl | hp)
    · exact s.rest_pos p (List.mem_append_left _ hp)
    · exact s.positive
    · exact s.rest_pos p (List.mem_append_right _ hp)
  blocks_sum := by simpa [List.sum_append, Nat.add_assoc] using s.total

private theorem Mark.join_injective_at {n : ℕ} {s t : Mark n}
    (h : s.join = t.join) (hi : s.left.length = t.left.length) : s = t := by
  have hb := congrArg Composition.blocks h
  obtain ⟨hl, hr⟩ := List.append_inj hb hi
  obtain ⟨hp, hr⟩ := List.cons.inj hr
  exact Mark.ext hl hp hr

private instance {n : ℕ} : Finite (Mark n) :=
  Finite.of_injective
    (fun s : Mark n => (s.join, (⟨s.left.length, by
      have h := s.join.length_le
      change (s.left ++ s.part :: s.right).length ≤ n at h
      simp only [List.length_append, List.length_cons] at h
      omega⟩ : Fin n)))
    (fun _ _ h => Mark.join_injective_at (congrArg Prod.fst h)
      (congrArg (fun x => x.2.val) h))

private theorem Mark.of_mem {n : ℕ} (c : Composition n) {p : ℕ} (hp : p ∈ c.blocks) :
    ∃ s : Mark n, s.part = p ∧ s.join = c := by
  obtain ⟨l, r, h⟩ := List.mem_iff_append.mp hp
  have hs : l.sum + p + r.sum = n := by
    have hc := c.blocks_sum
    rw [h, List.sum_append, List.sum_cons] at hc
    omega
  have hr : ∀ q ∈ l ++ r, 0 < q := by
    intro q hq
    apply c.blocks_pos
    rw [h, List.mem_append, List.mem_cons]
    exact (List.mem_append.mp hq).imp_right fun hq => Or.inr hq
  exact ⟨⟨l, p, r, c.blocks_pos hp, hr, hs⟩, rfl, Composition.ext h.symm⟩

private abbrev Repeated (n : ℕ) :=
  {s : Mark n // s.part ∈ s.left ++ s.right ∧ ∀ p ∈ s.left ++ s.right, s.part ≤ p}

private def raise {n : ℕ} (s : Repeated n) : Mark (2 * n) :=
  ⟨s.1.left, s.1.part + n, s.1.right, by have := s.1.positive; omega,
    s.1.rest_pos, by have := s.1.total; omega⟩

private theorem rest_le_sum {n : ℕ} {s : Mark n} {p : ℕ} (hp : p ∈ s.left ++ s.right) :
    p ≤ s.left.sum + s.right.sum := by
  simpa only [List.sum_append] using List.le_sum_of_mem hp

private theorem Mark.position_eq_of_large {n : ℕ} {s : Mark (2 * n)}
    (hs : n < s.part) (i : ℕ) (hi : i < s.join.blocks.length)
    (h : n < s.join.blocks[i]) : i = s.left.length := by
  by_contra hne
  have hm : s.join.blocks[i] ∈ s.left ++ s.right := by
    have hi' : i < (s.left ++ s.part :: s.right).length := hi
    change (s.left ++ s.part :: s.right)[i]'hi' ∈ s.left ++ s.right
    by_cases hl : i < s.left.length
    · rw [List.getElem_append_left hl]
      exact List.mem_append_left _ (List.getElem_mem _)
    · obtain ⟨j, rfl⟩ : ∃ j, i = s.left.length + (j + 1) :=
        ⟨i - s.left.length - 1, by omega⟩
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact List.mem_append_right _ (List.getElem_mem _)
  have := rest_le_sum hm
  have := s.total
  omega

private noncomputable def repeatedEquiv (n : ℕ) (hn : 0 < n) :
    Repeated n ≃ {c : Composition (2 * n) // HasRange n c} :=
  Equiv.ofBijective
    (fun s => ⟨(raise s).join, by
      refine ⟨s.1.part, s.1.part + n, ?_, by simp [raise, Mark.join], by omega, ?_⟩
      · simpa [raise, Mark.join] using (List.mem_append.mp s.2.1).imp_right (fun h => Or.inr h)
      · intro p hp
        change p ∈ s.1.left ++ (s.1.part + n) :: s.1.right at hp
        have hrest (hp' : p ∈ s.1.left ++ s.1.right) : s.1.part ≤ p ∧ p ≤ s.1.part + n := by
          have := rest_le_sum hp'
          have := s.1.total
          exact ⟨s.2.2 p hp', by omega⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hrest (List.mem_append_left _ hp)
        · rcases List.mem_cons.mp hp with rfl | hp
          · omega
          · exact hrest (List.mem_append_right _ hp)⟩)
    ⟨by
      intro s t h
      have hj : (raise s).join = (raise t).join := congrArg Subtype.val h
      have hi : (raise t).left.length < (raise s).join.blocks.length := by
        rw [hj]
        simp [Mark.join]
      have hv : (raise s).join.blocks[(raise t).left.length] = (raise t).part := by
        have hb := congrArg Composition.blocks hj
        rw [List.getElem_of_eq hb]
        simp [Mark.join, List.getElem_append_right]
      have hl := (raise s).position_eq_of_large (by have := s.1.positive; simp [raise]; omega)
        (raise t).left.length hi (by rw [hv]; have := t.1.positive; simp [raise]; omega)
      have he := Mark.join_injective_at hj hl.symm
      apply Subtype.ext
      have hl' : s.1.left = t.1.left := congrArg (fun u : Mark (2 * n) => u.left) he
      have hr' : s.1.right = t.1.right := congrArg (fun u : Mark (2 * n) => u.right) he
      exact Mark.ext hl' (by
        have he' := congrArg Mark.part he
        change s.1.part + n = t.1.part + n at he'
        omega) hr',
    by
      rintro ⟨c, m, M, hm, hM, hdiff, hbounds⟩
      have hmpos := c.blocks_pos hm
      have hMm := (hbounds M hM).1
      have hM_eq : M = m + n := by omega
      obtain ⟨s, hsM, hsc⟩ := Mark.of_mem c hM
      have hrest : m ∈ s.left ++ s.right := by
        rw [← hsc] at hm
        change m ∈ s.left ++ s.part :: s.right at hm
        simpa [List.mem_append, List.mem_cons, hsM, show m ≠ M by omega] using hm
      let t : Mark n := ⟨s.left, m, s.right, hmpos, s.rest_pos, by have := s.total; omega⟩
      have ht : ∀ p ∈ t.left ++ t.right, t.part ≤ p := by
        intro p hp
        apply (hbounds p ?_).1
        rw [← hsc]
        change p ∈ s.left ++ s.part :: s.right
        simpa [List.mem_append, List.mem_cons] using
          (List.mem_append.mp hp).imp_right (fun hp => Or.inr hp)
      refine ⟨⟨t, hrest, ht⟩, Subtype.ext ?_⟩
      change (raise (⟨t, hrest, ht⟩ : Repeated n)).join = c
      apply Composition.ext
      rw [← hsc]
      change s.left ++ (m + n) :: s.right = s.left ++ s.part :: s.right
      rw [hsM, hM_eq]⟩

private abbrev Ones (n : ℕ) := {s : Mark n // s.part = 1}
private abbrev RepeatedOne (n : ℕ) := {s : Mark n // s.part = 1 ∧ 1 ∈ s.left ++ s.right}
private abbrev UniqueOne (n : ℕ) := {s : Mark n // s.part = 1 ∧ 1 ∉ s.left ++ s.right}
private abbrev LargeMinimum (n : ℕ) := {s : Repeated n // s.1.part ≠ 1}
private abbrev NoOne (n : ℕ) := {c : Composition n // ∀ p ∈ c.blocks, 2 ≤ p}

private theorem count_balance (n : ℕ) (hn : 0 < n) :
    count n + Nat.card (UniqueOne n) = Nat.card (Ones n) + Nat.card (LargeMinimum n) := by
  classical
  have hr : Nat.card (Repeated n) = Nat.card (RepeatedOne n) + Nat.card (LargeMinimum n) := by
    let e : {s : Repeated n // s.1.part = 1} ≃ RepeatedOne n :=
      { toFun := fun s => ⟨s.1.1, s.2, Eq.mp (congrArg (fun p => p ∈ s.1.1.left ++ s.1.1.right) s.2) s.1.2.1⟩
        invFun := fun s => ⟨⟨s.1, by rw [s.2.1]; exact s.2.2, fun p hp => by
          rw [s.2.1]
          exact s.1.rest_pos p hp⟩, s.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr (Equiv.sumCompl (fun s : Repeated n => s.1.part = 1)),
      Nat.card_sum, Nat.card_congr e]
  have ho : Nat.card (Ones n) = Nat.card (RepeatedOne n) + Nat.card (UniqueOne n) := by
    let e : {s : Ones n // 1 ∈ s.1.left ++ s.1.right} ≃ RepeatedOne n :=
      ⟨fun s => ⟨s.1.1, s.1.2, s.2⟩, fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    let f : {s : Ones n // 1 ∉ s.1.left ++ s.1.right} ≃ UniqueOne n :=
      ⟨fun s => ⟨s.1.1, s.1.2, s.2⟩, fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [← Nat.card_congr (Equiv.sumCompl (fun s : Ones n => 1 ∈ s.1.left ++ s.1.right)),
      Nat.card_sum, Nat.card_congr e, Nat.card_congr f]
  rw [count, ← Nat.card_congr (repeatedEquiv n hn)]
  omega

private noncomputable def onesEquiv (k : ℕ) :
    Ones (k + 1) ≃ (Σ i : Fin (k + 1), Composition i.val × Composition (k - i.val)) :=
  Equiv.ofBijective
    (fun s => ⟨⟨s.1.left.sum, by have := s.1.total; have := s.2; omega⟩,
      ⟨s.1.left, fun hp => s.1.rest_pos _ (List.mem_append_left _ hp), rfl⟩,
      ⟨s.1.right, fun hp => s.1.rest_pos _ (List.mem_append_right _ hp), by
        change s.1.right.sum = k - s.1.left.sum
        have := s.1.total
        have := s.2
        omega⟩⟩)
    ⟨by
      intro s t h
      let getLeft (a : Σ i : Fin (k + 1), Composition i.val × Composition (k - i.val)) :=
        a.2.1.blocks
      let getRight (a : Σ i : Fin (k + 1), Composition i.val × Composition (k - i.val)) :=
        a.2.2.blocks
      have hl : s.1.left = t.1.left := congrArg getLeft h
      have hr : s.1.right = t.1.right := congrArg getRight h
      exact Subtype.ext (Mark.ext hl (s.2.trans t.2.symm) hr),
    by
      rintro ⟨⟨i, hi⟩, ⟨l, hl, he⟩, ⟨r, hr, hsum⟩⟩
      change l.sum = i at he
      subst i
      change r.sum = k - l.sum at hsum
      let s : Ones (k + 1) := ⟨⟨l, 1, r, by decide, fun p hp =>
        (List.mem_append.mp hp).elim hl hr, by omega⟩, rfl⟩
      exact ⟨s, rfl⟩⟩

private theorem ones_formula (k : ℕ) :
    8 * Nat.card (Ones (k + 2)) = (k + 2 + 2) * 2 ^ (k + 2) := by
  change 8 * Nat.card (Ones ((k + 1) + 1)) = _
  rw [Nat.card_congr (onesEquiv (k + 1)), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, composition_card]
  cases k with
  | zero =>
    rw [Fin.sum_univ_two]
    decide
  | succ k =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hmid (i : Fin (k + 1)) :
        2 ^ ((i.castSucc.succ : Fin (k + 1 + 1 + 1)).val - 1) *
          2 ^ (k + 1 + 1 - i.castSucc.succ.val - 1) = (2 : ℕ) ^ k := by
      rw [← pow_add]
      congr 1
      simp only [Fin.val_succ, Fin.val_castSucc]
      have := i.isLt
      omega
    simp only [Fin.val_zero, Nat.zero_sub, pow_zero, one_mul,
      Nat.sub_zero, hmid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h₁ : k + 1 + 1 - 1 = k + 1 := by omega
    have h₂ : k + 1 + 1 - (k + 1 + 1) - 1 = 0 := by omega
    simp only [Fin.val_succ, Fin.val_last, h₁, h₂, pow_zero, mul_one]
    simp only [pow_succ, Nat.cast_id]
    ring

private def prepend {n : ℕ} (p : ℕ) (hp : 2 ≤ p) (c : NoOne n) : NoOne (p + n) :=
  ⟨⟨p :: c.1.blocks, by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · exact c.1.blocks_pos hq,
    by simp⟩, by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact c.2 q hq⟩

private theorem noOne_recurrence (k : ℕ) :
    Nat.card (NoOne (k + 2)) = Nat.card (NoOne k) + Nat.card (NoOne (k + 1)) := by
  let f : NoOne k ⊕ NoOne (k + 1) → NoOne (k + 2) := fun x =>
    match x with
    | .inl c => ⟨(prepend 2 le_rfl c).1.cast (by omega), (prepend 2 le_rfl c).2⟩
    | .inr c =>
      let p := c.1.blocks.head (fun h => by have := c.1.blocks_sum; simp [h] at this)
      let r := c.1.blocks.tail
      have hc : c.1.blocks = p :: r := (List.cons_head_tail _).symm
      have h : p + 1 + r.sum = k + 2 := by
        have hs := c.1.blocks_sum
        rw [hc, List.sum_cons] at hs
        omega
      ⟨⟨(p + 1) :: r, by
          intro q hq
          rcases List.mem_cons.mp hq with hq | hq
          · omega
          · exact c.1.blocks_pos (hc ▸ List.mem_cons_of_mem _ hq),
        h⟩, by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · have hp := c.2 p (hc ▸ List.mem_cons_self)
          omega
        · exact c.2 q (hc ▸ List.mem_cons_of_mem _ hq)⟩
  have left_blocks (c : NoOne k) : (f (.inl c)).1.blocks = 2 :: c.1.blocks := rfl
  have right_blocks (c : NoOne (k + 1)) :
      ∃ p r, c.1.blocks = p :: r ∧ 2 ≤ p ∧ (f (.inr c)).1.blocks = (p + 1) :: r := by
    let p := c.1.blocks.head (fun h => by have := c.1.blocks_sum; simp [h] at this)
    let r := c.1.blocks.tail
    have hc : c.1.blocks = p :: r := (List.cons_head_tail _).symm
    exact ⟨p, r, hc, c.2 p (hc ▸ List.mem_cons_self), rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hb := congrArg (fun v : NoOne (k + 2) => v.1.blocks) h
      cases x with
      | inl c =>
        cases y with
        | inl d =>
          rw [left_blocks, left_blocks] at hb
          exact congrArg Sum.inl (Subtype.ext (Composition.ext (List.cons.inj hb).2))
        | inr d =>
          obtain ⟨p, r, _, hp, hh⟩ := right_blocks d
          rw [left_blocks, hh] at hb
          have := (List.cons.inj hb).1
          omega
      | inr c =>
        obtain ⟨p, r, hc, hp, hh⟩ := right_blocks c
        cases y with
        | inl d =>
          rw [hh, left_blocks] at hb
          have := (List.cons.inj hb).1
          omega
        | inr d =>
          obtain ⟨q, s, hd, _, hj⟩ := right_blocks d
          rw [hh, hj] at hb
          obtain ⟨he, rfl⟩ := List.cons.inj hb
          have : p = q := by omega
          exact congrArg Sum.inr (Subtype.ext (Composition.ext (by rw [hc, hd, this])))
    · intro c
      cases hc : c.1.blocks with
      | nil => have := c.1.blocks_sum; simp [hc] at this
      | cons p r =>
        have hsum := c.1.blocks_sum
        rw [hc, List.sum_cons] at hsum
        have hp : 2 ≤ p := c.2 p (hc ▸ List.mem_cons_self)
        have hr (q : ℕ) (hq : q ∈ r) : 2 ≤ q := c.2 q (hc ▸ List.mem_cons_of_mem _ hq)
        by_cases h : p = 2
        · let d : NoOne k := ⟨⟨r, fun hq => by have := hr _ hq; omega, by omega⟩, hr⟩
          exact ⟨.inl d, Subtype.ext (Composition.ext (by rw [left_blocks, hc, h]))⟩
        · let d : NoOne (k + 1) := ⟨⟨(p - 1) :: r, by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · omega
              · have := hr _ hq
                omega,
            by simp only [List.sum_cons]; omega⟩, by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · omega
            · exact hr _ hq⟩
          obtain ⟨q, s, hd, _, hh⟩ := right_blocks d
          change (p - 1) :: r = q :: s at hd
          obtain ⟨he, rfl⟩ := List.cons.inj hd
          have hq : q + 1 = p := by omega
          exact ⟨.inr d, Subtype.ext (Composition.ext (by rw [hh, hc, hq]))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum]

private theorem noOne_bound (n : ℕ) : (Nat.card (NoOne n) : ℝ) ≤ (7 / 4 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · have h := Nat.card_le_card_of_injective (fun c : NoOne 0 => c.1) Subtype.val_injective
      rw [Nat.card_eq_fintype_card (α := Composition 0), composition_card] at h
      norm_num at h ⊢
      exact_mod_cast h
    · have : IsEmpty (NoOne 1) := ⟨fun c => by
        cases hc : c.1.blocks with
        | nil => have := c.1.blocks_sum; simp [hc] at this
        | cons p r =>
          have hm : p ∈ c.1.blocks := hc ▸ List.mem_cons_self
          have := c.2 p hm
          have := c.1.blocks_le hm
          omega⟩
      norm_num [Nat.card_of_isEmpty]
    · have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      change (Nat.card (NoOne (k + 2)) : ℝ) ≤ _
      rw [noOne_recurrence, Nat.cast_add]
      refine (add_le_add h0 h1).trans ?_
      simp only [pow_succ]
      have hp : (0 : ℝ) ≤ (7 / 4 : ℝ) ^ k := by positivity
      linarith

private theorem largeMinimum_le (n : ℕ) :
    Nat.card (LargeMinimum n) ≤ Nat.card (NoOne n) * n := by
  let f : LargeMinimum n → NoOne n × Fin n := fun s =>
    (⟨s.1.1.join, by
      intro p hp
      have hm : 2 ≤ s.1.1.part := by have := s.1.1.positive; have := s.2; omega
      change p ∈ s.1.1.left ++ s.1.1.part :: s.1.1.right at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hm.trans (s.1.2.2 _ (List.mem_append_left _ hp))
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hm
        · exact hm.trans (s.1.2.2 _ (List.mem_append_right _ hp))⟩,
    ⟨s.1.1.left.length, by
      have h := s.1.1.join.length_le
      change (s.1.1.left ++ s.1.1.part :: s.1.1.right).length ≤ n at h
      simp only [List.length_append, List.length_cons] at h
      omega⟩)
  have h := Nat.card_le_card_of_injective f (fun _ _ h =>
    Subtype.ext (Subtype.ext (Mark.join_injective_at (congrArg (fun x => x.1.val) h)
      (congrArg (fun x => x.2.val) h))))
  simpa only [Nat.card_prod, Nat.card_fin] using h

private theorem uniqueOne_le (k : ℕ) :
    Nat.card (UniqueOne (k + 1)) ≤ Nat.card (NoOne k) * (k + 1) := by
  let f : UniqueOne (k + 1) → NoOne k × Fin (k + 1) := fun s =>
    let c : Composition k := ⟨s.1.left ++ s.1.right, s.1.rest_pos _, by
      rw [List.sum_append]
      have := s.1.total
      have := s.2.1
      omega⟩
    (⟨c, fun p hp => by
      have h := s.1.rest_pos _ hp
      have hn : p ≠ 1 := fun e => s.2.2 (e ▸ hp)
      omega⟩,
     ⟨s.1.left.length, by
       have h := c.length_le
       change (s.1.left ++ s.1.right).length ≤ k at h
       simp only [List.length_append] at h
       omega⟩)
  have h := Nat.card_le_card_of_injective f (fun s t h => by
    have hb : s.1.left ++ s.1.right = t.1.left ++ t.1.right :=
      congrArg (fun x : NoOne k × Fin (k + 1) => x.1.1.blocks) h
    have hl : s.1.left.length = t.1.left.length := congrArg (fun x => x.2.val) h
    obtain ⟨hl, hr⟩ := List.append_inj hb hl
    exact Subtype.ext (Mark.ext hl (s.2.1.trans t.2.1.symm) hr))
  simpa only [Nat.card_prod, Nat.card_fin] using h

private theorem error_bound (k : ℕ) :
    |8 * (count (k + 2) : ℝ) / ((k + 2 : ℕ) * (2 : ℝ) ^ (k + 2)) - 1| ≤
      2 / ((k + 2 : ℕ) : ℝ) + 8 * (7 / 8 : ℝ) ^ (k + 2) := by
  let n := k + 2
  change |8 * (count n : ℝ) / ((n : ℝ) * 2 ^ n) - 1| ≤
    2 / (n : ℝ) + 8 * (7 / 8 : ℝ) ^ n
  have hn : 0 < n := by dsimp [n]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : (Nat.card (LargeMinimum n) : ℝ) ≤ n * (7 / 4 : ℝ) ^ n := by
    have h : (Nat.card (LargeMinimum n) : ℝ) ≤ (Nat.card (NoOne n) : ℝ) * n := by
      exact_mod_cast largeMinimum_le n
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (noOne_bound n) hnR.le)
  have hU : (Nat.card (UniqueOne n) : ℝ) ≤ n * (7 / 4 : ℝ) ^ n := by
    have h : (Nat.card (UniqueOne n) : ℝ) ≤ (Nat.card (NoOne (k + 1)) : ℝ) * n := by
      exact_mod_cast uniqueOne_le (k + 1)
    rw [mul_comm] at h
    refine h.trans (mul_le_mul_of_nonneg_left ((noOne_bound _).trans ?_) hnR.le)
    change (7 / 4 : ℝ) ^ (k + 1) ≤ (7 / 4 : ℝ) ^ ((k + 1) + 1)
    rw [pow_succ (7 / 4 : ℝ) (k + 1)]
    have hpow : (0 : ℝ) ≤ (7 / 4 : ℝ) ^ (k + 1) := by positivity
    linarith
  have hbal : (count n : ℝ) + Nat.card (UniqueOne n) =
      (Nat.card (Ones n) : ℝ) + Nat.card (LargeMinimum n) := by
    exact_mod_cast count_balance n hn
  have habs : |(count n : ℝ) - Nat.card (Ones n)| ≤ n * (7 / 4 : ℝ) ^ n := by
    have hE0 : 0 ≤ (Nat.card (LargeMinimum n) : ℝ) := by positivity
    have hU0 : 0 ≤ (Nat.card (UniqueOne n) : ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmain : 8 * (Nat.card (Ones n) : ℝ) = ((n : ℝ) + 2) * 2 ^ n := by
    have hh := ones_formula k
    change 8 * Nat.card (Ones n) = (n + 2) * 2 ^ n at hh
    exact_mod_cast hh
  have hd : (0 : ℝ) < (n : ℝ) * 2 ^ n := by positivity
  have hcenter : 8 * (count n : ℝ) / ((n : ℝ) * 2 ^ n) - 1 =
      8 * ((count n : ℝ) - Nat.card (Ones n)) / ((n : ℝ) * 2 ^ n) + 2 / n := by
    field_simp
    nlinarith only [hmain]
  calc
    _ = |8 * ((count n : ℝ) - Nat.card (Ones n)) / ((n : ℝ) * 2 ^ n) + 2 / n| := by
      rw [hcenter]
    _ ≤ 8 * |(count n : ℝ) - Nat.card (Ones n)| / ((n : ℝ) * 2 ^ n) + 2 / n := by
      simpa only [abs_div, abs_mul, abs_of_pos hd, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / n)] using
        abs_add_le (8 * ((count n : ℝ) - Nat.card (Ones n)) / ((n : ℝ) * 2 ^ n)) (2 / n)
    _ ≤ 8 * ((n : ℝ) * (7 / 4 : ℝ) ^ n) / ((n : ℝ) * 2 ^ n) + 2 / n :=
      add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by norm_num : (0 : ℝ) ≤ 8))
        hd.le) _
    _ = 2 / (n : ℝ) + 8 * (7 / 8 : ℝ) ^ n := by
      have hratio : (7 / 8 : ℝ) ^ n = (7 / 4 : ℝ) ^ n / 2 ^ n := by
        rw [← div_pow]
        norm_num
      rw [hratio, add_comm]
      congr 1
      field_simp

/-- The asymptotic conjecture in OEIS A323111, revision 14. -/
theorem result :
    Tendsto (fun n : ℕ => 8 * (count n : ℝ) / ((n : ℝ) * 2 ^ n)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_const_div_pow (2 : ℝ) 1 (by decide)
  have hpow : Tendsto (fun n : ℕ => (7 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsum : Tendsto (fun n : ℕ => (2 : ℝ) / n + 8 * (7 / 8 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using hdiv.add (hpow.const_mul 8)
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  apply squeeze_zero_norm' _ hsum
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  simpa only [Real.norm_eq_abs, abs_abs] using error_bound k

end D5.S3.Combinatorics.Compositions.HeinzA323111
