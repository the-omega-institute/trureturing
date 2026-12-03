/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/LossBudgets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered greedy pairs give loss budgets and independent shifts for the odd endpoints. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.Maximum

/-! Ordered greedy pairs give loss budgets and independent shifts for the odd endpoints. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven

open Finset
open scoped BigOperators

def residueValue (s m : ℕ) : ℕ :=
  m ^ 2 - (27 - s) * omittedMin m

def endpoint (s t : ℕ) : ℕ :=
  s * (t - t % 27) + residueValue s (t % 27)

def deficit (s : ℕ) (r : ZMod 27) : ℕ :=
  s * r.val - residueValue s r.val

abbrev loss {n : ℕ} (B : Finset (Ambient n)) (a : Ambient n) :=
  B.card - shiftCount B a

def Upper (s : ℕ) : Prop :=
  ∀ {n : ℕ} (A B : Finset (Ambient n)), 4 ≤ n → B.card < 3 ^ n →
    A.card = s → shiftTripleCount A B ≤ endpoint s B.card

private theorem residue_arithmetic (r : ZMod 27) :
    residueValue 21 r.val ≤ 21 * r.val ∧
    residueValue 23 r.val ≤ 23 * r.val ∧
    residueValue 25 r.val ≤ 25 * r.val ∧
    residueValue 27 r.val ≤ 27 * r.val ∧
    deficit 25 r % 2 = 0 ∧ deficit 27 r % 2 = 0 ∧
    deficit 25 r ≤ 164 ∧
    deficit 25 r ≤ deficit 23 r + 18 ∧
    deficit 27 r ≤ deficit 21 r + 54 := by
  revert r
  decide +kernel

theorem endpoint_eq_sub (s t : ℕ) (hs : s = 21 ∨ s = 23 ∨ s = 25 ∨ s = 27) :
    endpoint s t = s * t - deficit s (t : ZMod 27) := by
  have h := residue_arithmetic (t : ZMod 27)
  unfold endpoint deficit at *
  rw [ZMod.val_natCast] at *
  have hmod := Nat.mod_le t 27
  rw [Nat.mul_sub]
  have hmul := Nat.mul_le_mul_left s hmod
  rcases hs with rfl | rfl | rfl | rfl <;> omega

private theorem upper21 : Upper 21 := by
  intro n A B hn hB hA
  have h := (result_twentyone hn hB).2 ⟨A, B, hA, rfl, rfl⟩
  change shiftTripleCount A B ≤ _ at h
  unfold endpoint residueValue
  have hr := (residue_arithmetic (B.card : ZMod 27)).1
  rw [ZMod.val_natCast] at hr
  have homit := (by decide +kernel : ∀ r : ZMod 27,
    6 * omittedMin r.val ≤ r.val ^ 2) (B.card : ZMod 27)
  rw [ZMod.val_natCast] at homit
  change 6 * omittedMin (B.card % 27) ≤ (B.card % 27) ^ 2 at homit
  change shiftTripleCount A B ≤ 21 * (B.card - B.card % 27) +
    (B.card % 27) ^ 2 - 6 * omittedMin (B.card % 27) at h
  omega

theorem endpoint_eq_published (s t : ℕ) (hs : 23 ≤ s) :
    endpoint s t = s * (t - t % 27) + (t % 27) ^ 2 -
      (27 - s) * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  have hr := (by decide +kernel : ∀ r : ZMod 27, 4 * omittedMin r.val ≤ r.val ^ 2)
    (t : ZMod 27)
  rw [ZMod.val_natCast] at hr
  have h := (Nat.mul_le_mul_right (omittedMin (t % 27))
    (show 27 - s ≤ 4 by omega)).trans hr
  unfold endpoint residueValue
  rw [max_eq_right (Nat.zero_le _)]
  change _ + (_ - (27 - s) * omittedMin (t % 27)) = _
  unfold omittedMin at h ⊢
  omega

/-- The universal bound from the current exact 23-shift result. -/
theorem upper23 : Upper 23 := by
  intro n A B hn hB hA
  rw [endpoint_eq_published _ _ (by decide)]
  exact (result_twentythree hn hB).2 ⟨A, B, hA, rfl, rfl⟩

/-- The directions of a greedy prefix, one representative per opposite pair. -/
structure OrderedPairs {n k : ℕ} {B : Finset (Ambient n)} (P : GreedyPrefix B k) where
  direction : Fin k → Ambient n
  nonzero : ∀ i, direction i ≠ 0
  distinct : ∀ ⦃i j⦄, i ≠ j → direction i ≠ direction j ∧ direction i ≠ -direction j
  ordered : Monotone fun i => loss B (direction i)
  mem_iff : ∀ a, a ∈ P.shifts ↔ a = 0 ∨ ∃ i, a = direction i ∨ a = -direction i

theorem exists_ordered_pairs {n : ℕ} (B : Finset (Ambient n)) (k : ℕ)
    (hroom : 2 * k + 1 ≤ 3 ^ n) :
    ∃ P : GreedyPrefix B k, Nonempty (OrderedPairs P) := by
  induction k with
  | zero =>
    refine ⟨GreedyPrefix.start B, ⟨⟨Fin.elim0, (fun i => i.elim0), ?_, ?_, ?_⟩⟩⟩
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
    · simp [GreedyPrefix.start]
  | succ k ih =>
    obtain ⟨P, ⟨D⟩⟩ := ih (by omega)
    obtain ⟨z, Q, hz, _, hQ⟩ := P.step (by omega)
    have hmem (i : Fin k) : D.direction i ∈ P.shifts :=
      (D.mem_iff _).mpr (Or.inr ⟨i, Or.inl rfl⟩)
    have hneg (i : Fin k) := P.neg_mem _ (hmem i)
    have hnot₁ (i : Fin k) : z ≠ D.direction i := fun h => hz (h ▸ hmem i)
    have hnot₂ (i : Fin k) : z ≠ -D.direction i := fun h => hz (h ▸ hneg i)
    refine ⟨Q, ⟨⟨Fin.snoc D.direction z, ?_, ?_, ?_, ?_⟩⟩⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using (show z ≠ 0 from fun h => hz (h ▸ P.zero_mem))
      · simpa using D.nonzero j
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;>
        refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa using (fun (_ : Fin.last k ≠ j.castSucc) => ⟨hnot₁ j, hnot₂ j⟩)
      · intro _
        simpa using And.intro (Ne.symm (hnot₁ i))
          (show D.direction i ≠ -z from fun h => hnot₂ i (by rw [h, neg_neg]))
      · intro hij
        simpa using D.distinct (fun h => hij (congrArg Fin.castSucc h))
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;>
        refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · intro hij
        exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
      · intro _
        simpa using Nat.sub_le_sub_left (P.scores _ (hmem i) z hz) B.card
      · intro hij
        simpa using D.ordered (show i ≤ j from hij)
    · intro a
      rw [hQ]
      simp only [adjoinOpposite, mem_insert, D.mem_iff]
      constructor
      · rintro (rfl | rfl | h | ⟨i, hi⟩)
        · exact Or.inr ⟨Fin.last k, Or.inl (by simp)⟩
        · exact Or.inr ⟨Fin.last k, Or.inr (by simp)⟩
        · exact Or.inl h
        · exact Or.inr ⟨i.castSucc, by simpa using hi⟩
      · rintro (h | ⟨i, hi⟩)
        · tauto
        · revert hi
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]
            tauto
          · simp only [Fin.snoc_castSucc]
            exact fun h => Or.inr (Or.inr (Or.inr ⟨j, h⟩))

namespace OrderedPairs

variable {n k : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B k}
variable (D : OrderedPairs P)

private theorem mem (i : Fin k) : D.direction i ∈ P.shifts :=
  (D.mem_iff _).mpr (Or.inr ⟨i, Or.inl rfl⟩)

def shifts (I : Finset (Fin k)) : Finset (Ambient n) :=
  insert 0 (I.biUnion fun i => {D.direction i, -D.direction i})

private theorem shifts_univ : D.shifts univ = P.shifts := by
  ext a
  simp [shifts, D.mem_iff]

private theorem pair_disjoint (I : Finset (Fin k)) :
    (I : Set (Fin k)).PairwiseDisjoint (fun i => ({D.direction i, -D.direction i} :
      Finset (Ambient n))) := by
  intro i _ j _ hij
  have h := D.distinct hij
  apply Finset.disjoint_left.mpr
  intro a ha hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl
  · exact hb.elim h.1 h.2
  · exact hb.elim (fun he => h.2 (by rw [← he, neg_neg]))
      (fun he => h.1 (neg_injective he))

private theorem zero_notMem (I : Finset (Fin k)) :
    0 ∉ I.biUnion fun i => {D.direction i, -D.direction i} := by
  simp only [mem_biUnion, mem_insert, mem_singleton, zero_eq_neg, not_exists]
  exact fun i h => h.2.elim (Ne.symm (D.nonzero i)) (D.nonzero i)

private theorem shifts_card (I : Finset (Fin k)) : (D.shifts I).card = 2 * I.card + 1 := by
  rw [shifts, card_insert_of_notMem (D.zero_notMem I), card_biUnion (D.pair_disjoint I)]
  simp [card_insert_of_notMem, nonzero_ne_neg, D.nonzero, Nat.mul_comm]

private theorem shifts_loss (I : Finset (Fin k)) :
    (D.shifts I).card * B.card - shiftTripleCount (D.shifts I) B =
      2 * ∑ i ∈ I, loss B (D.direction i) := by
  rw [← Twenty.sum_losses_eq, shifts, sum_insert (D.zero_notMem I),
    sum_biUnion (D.pair_disjoint I), shiftCount_zero, Nat.sub_self, zero_add,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_insert (by simpa using nonzero_ne_neg (D.nonzero i)),
    sum_singleton, shiftCount_neg]
  change loss B (D.direction i) + loss B (D.direction i) = _
  omega

theorem optimal : ∀ A : Finset (Ambient n), A.card = P.shifts.card →
    shiftTripleCount A B ≤ shiftTripleCount P.shifts B := by
  intro A hA
  obtain ⟨a, ha, hmin⟩ :=
    exists_min_image P.shifts (shiftCount B) ⟨0, P.zero_mem⟩
  have h := shiftTripleCount_le_of_threshold A P.shifts B (shiftCount B a)
    (fun d _ hd => P.scores a ha d hd) hmin
  rw [hA] at h
  omega

end OrderedPairs

private theorem deletion_budget {n k : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B k}
    (D : OrderedPairs P) (J : Finset (Fin k)) (s p : ℕ)
    (hs : 2 * k + 1 = s) (hp : 2 * (k - J.card) + 1 = p)
    (hbad : endpoint s B.card < shiftTripleCount P.shifts B)
    (hupper : shiftTripleCount (D.shifts (univ \ J)) B ≤ endpoint p B.card)
    (hEqS : endpoint s B.card = s * B.card - deficit s (B.card : ZMod 27))
    (hEqP : endpoint p B.card = p * B.card - deficit p (B.card : ZMod 27)) :
    2 * (∑ i ∈ J, loss B (D.direction i)) + deficit p (B.card : ZMod 27) <
      deficit s (B.card : ZMod 27) := by
  have hcard := D.shifts_card (univ \ J)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    hp] at hcard
  have hf := D.shifts_loss univ
  rw [D.shifts_univ, P.card_eq, hs] at hf
  have hg := D.shifts_loss (univ \ J)
  rw [hcard] at hg
  have hsum := Finset.sum_sdiff (f := fun i => loss B (D.direction i)) (Finset.subset_univ J)
  have hf' := score_le_mul_card P.shifts B
  rw [P.card_eq, hs] at hf'
  have hg' := score_le_mul_card (D.shifts (univ \ J)) B
  rw [hcard] at hg'
  rw [hEqS] at hbad
  rw [hEqP] at hupper
  have hpos : 0 < deficit s (B.card : ZMod 27) := by omega
  have hpred : deficit p (B.card : ZMod 27) ≤ p * B.card := by
    unfold deficit
    have hmod := Nat.mul_le_mul_left p (Nat.mod_le B.card 27)
    rw [ZMod.val_natCast]
    omega
  omega

theorem budget25 {n : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B 12}
    (D : OrderedPairs P) (hn : 4 ≤ n) (hB : B.card < 3 ^ n) (h23 : Upper 23)
    (hbad : endpoint 25 B.card < shiftTripleCount P.shifts B) :
    (∀ i, loss B (D.direction i) ≤ 8) ∧ (∑ i, loss B (D.direction i)) ≤ 81 := by
  have htotal := D.shifts_loss univ
  rw [D.shifts_univ, P.card_eq] at htotal
  have hscore := score_le_mul_card P.shifts B
  rw [P.card_eq] at hscore
  have hr := residue_arithmetic (B.card : ZMod 27)
  have hpar := P.parity
  have hEven := hr.2.2.2.2.1
  have hCap := hr.2.2.2.2.2.2.1
  have hGap := hr.2.2.2.2.2.2.2.1
  have ht : 25 * B.card - deficit 25 (B.card : ZMod 27) <
      shiftTripleCount P.shifts B := endpoint_eq_sub 25 B.card (by simp) ▸ hbad
  refine ⟨fun i => ?_, by omega⟩
  have hcard : (D.shifts (univ \ {i})).card = 23 := by
    rw [D.shifts_card, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have h := deletion_budget D {i} 25 23 rfl (by simp) hbad
    (h23 _ B hn hB hcard) (endpoint_eq_sub _ _ (by simp)) (endpoint_eq_sub _ _ (by simp))
  simp only [sum_singleton] at h
  omega

theorem budget27 {n : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B 13}
    (D : OrderedPairs P) (hn : 4 ≤ n) (hB : B.card < 3 ^ n)
    (hbad : endpoint 27 B.card < shiftTripleCount P.shifts B) :
    ∀ J : Finset (Fin 13), J.card = 3 → ∑ i ∈ J, loss B (D.direction i) ≤ 26 := by
  intro J hJ
  have hcard : (D.shifts (univ \ J)).card = 21 := by
    rw [D.shifts_card, Finset.card_sdiff_of_subset (Finset.subset_univ _), hJ]
    simp
  have h := deletion_budget D J 27 21 rfl (by simp [hJ]) hbad
    (upper21 _ B hn hB hcard) (endpoint_eq_sub _ _ (by simp)) (endpoint_eq_sub _ _ (by simp))
  have hGap := (residue_arithmetic (B.card : ZMod 27)).2.2.2.2.2.2.2.2
  omega


namespace OrderedPairs

variable {n k : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B k}
variable (D : OrderedPairs P)

private theorem span_le (H : Submodule F (Ambient n))
    (hH : ∀ i, D.direction i ∈ H) : Eighteen.shiftSpan P.shifts ≤ H := by
  apply Submodule.span_le.mpr
  intro a ha
  rcases (D.mem_iff a).mp ha with rfl | ⟨i, rfl | rfl⟩
  · exact H.zero_mem
  · exact hH i
  · exact H.neg_mem (hH i)

private theorem exists_direction_outside (H : Submodule F (Ambient n))
    (hH : Module.finrank F H < Module.finrank F (Eighteen.shiftSpan P.shifts)) :
    ∃ i, D.direction i ∉ H := by
  by_contra! h
  exact (not_le_of_gt hH) (Submodule.finrank_mono (D.span_le H h))

private theorem card_shifts_le_of_mem (H : Submodule F (Ambient n)) (I : Finset (Fin k))
    (hH : ∀ i ∈ I, D.direction i ∈ H) :
    2 * I.card + 1 ≤ 3 ^ Module.finrank F H := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have hmem (a : D.shifts I) : a.val ∈ H := by
    have ha := a.property
    simp only [shifts, mem_insert, mem_biUnion, mem_singleton] at ha
    rcases ha with h | ⟨i, hi, h | h⟩
    · rw [h]
      exact H.zero_mem
    · rw [h]
      exact hH i hi
    · rw [h]
      exact H.neg_mem (hH i hi)
  have hcard := Fintype.card_le_of_injective (fun a : D.shifts I => (⟨a.val, hmem a⟩ : H))
    (fun _ _ h => Subtype.ext (congrArg (fun x : H => x.val) h))
  rwa [Fintype.card_coe, D.shifts_card, Module.card_eq_pow_finrank (K := F), ZMod.card] at hcard

end OrderedPairs

private theorem arithmetic_basis25 (l : Fin 12 → ℕ) (hl : Monotone l)
    (hs : (∑ i, l i) ≤ 81) (d : Fin 12) (hd : l d ≤ 8) :
    l 0 + l 1 + l 4 + l d ≤ 27 := by
  have hlower : l 0 + 3 * l 1 + 7 * l 4 ≤ ∑ i : Fin 11, l i.castSucc := by
    let w (i : Fin 11) := if i = 0 then l 0 else if i.val < 4 then l 1 else l 4
    have hle : (∑ i, w i) ≤ ∑ i : Fin 11, l i.castSucc := by
      apply sum_le_sum
      intro i _
      unfold w
      split
      · rename_i h
        subst i
        exact le_rfl
      · rename_i h
        split
        · apply hl
          change 1 ≤ i.val
          have hne : i.val ≠ 0 := fun e => h (Fin.ext e)
          omega
        · rename_i h'
          exact hl (show (4 : ℕ) ≤ i.val from by omega)
    have hw : (∑ i, w i) = l 0 + 3 * l 1 + 7 * l 4 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp only [w]
      norm_num [Fin.succ]
      omega
    rw [hw] at hle
    exact hle
  have h01 := hl (show (0 : Fin 12) ≤ 1 by decide)
  have h14 := hl (show (1 : Fin 12) ≤ 4 by decide)
  have hdlast := hl (Fin.le_last d)
  rw [Fin.sum_univ_castSucc] at hs
  omega

/-- At shift rank at least four, the counterexample budget at 25 supplies four independent
directions of total loss at most 27. At rank four they span the entire shift set. -/
theorem select_four25 {n : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B 12}
    (D : OrderedPairs P) (hRank : 4 ≤ Module.finrank F (Eighteen.shiftSpan P.shifts))
    (hcap : ∀ i, loss B (D.direction i) ≤ 8)
    (htotal : (∑ i, loss B (D.direction i)) ≤ 81) :
    ∃ f : Fin 4 → Ambient n, LinearIndependent F f ∧ (∀ i, f i ∈ P.shifts) ∧
      (∑ i, loss B (f i)) ≤ 27 := by
  classical
  let u := D.direction 0
  let v := D.direction 1
  let f₂ : Fin 2 → Ambient n := ![u, v]
  have hd := D.distinct (show (0 : Fin 12) ≠ 1 by decide)
  have h₂ : LinearIndependent F f₂ :=
    linearIndependent_of_ne_zero_of_ne_of_ne_neg (D.nonzero 0) (D.nonzero 1) (Ne.symm hd.1)
      (fun he => hd.2 (by change u = -v; rw [he, neg_neg]))
  let H := Submodule.span F (Set.range f₂)
  have hH : Module.finrank F H = 2 := (finrank_span_eq_card h₂).trans (Fintype.card_fin 2)
  let e : Fin 5 ↪ Fin 12 := Fin.castLEEmb (by decide)
  have hout : ∃ i : Fin 5, D.direction (e i) ∉ H := by
    by_contra! h
    have hbound := D.card_shifts_le_of_mem H (univ.map e) (by simpa using h)
    rw [card_map, card_univ, Fintype.card_fin, hH] at hbound
    omega
  obtain ⟨j, hj⟩ := hout
  let f₃ : Fin 3 → Ambient n := Fin.snoc f₂ (D.direction (e j))
  have h₃ : LinearIndependent F f₃ := linearIndependent_finSnoc.2 ⟨by simpa [f₃] using h₂,
    by simpa [f₃, H] using hj⟩
  let K := Submodule.span F (Set.range f₃)
  have hK : Module.finrank F K = 3 := (finrank_span_eq_card h₃).trans (Fintype.card_fin 3)
  obtain ⟨i, hi⟩ := D.exists_direction_outside K (by omega)
  let f : Fin 4 → Ambient n := Fin.snoc f₃ (D.direction i)
  have hf : LinearIndependent F f := linearIndependent_finSnoc.2 ⟨by simpa [f] using h₃,
    by simpa [f, K] using hi⟩
  refine ⟨f, hf, fun a => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun b => ?_) a
    · simpa only [f, Fin.snoc_last] using D.mem i
    · simp only [f, Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun c => ?_) b
      · simpa only [f₃, Fin.snoc_last] using D.mem (e j)
      · simp only [f₃, Fin.snoc_castSucc]
        fin_cases c
        · exact D.mem 0
        · exact D.mem 1
  · have hsmall := arithmetic_basis25 _ D.ordered htotal i (hcap i)
    have hjle : e j ≤ (4 : Fin 12) := by
      change j.val ≤ 4
      omega
    have hjloss := D.ordered hjle
    dsimp only at hjloss
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_two]
    simp only [f, f₃, Fin.snoc_castSucc, Fin.snoc_last]
    change loss B u + loss B v + loss B (D.direction (e j)) + loss B (D.direction i) ≤ 27
    change loss B u + loss B v + loss B (D.direction 4) + loss B (D.direction i) ≤ 27 at hsmall
    omega

theorem five_of_rank {n k : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B k}
    (D : OrderedPairs P) (hRank : 5 ≤ Module.finrank F (Eighteen.shiftSpan P.shifts)) :
    ∃ i : Fin 5 ↪ Fin k, LinearIndependent F (D.direction ∘ i) := by
  let V := Submodule.span F (Set.range D.direction)
  have hV : V = Eighteen.shiftSpan P.shifts :=
    le_antisymm (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (D.mem i))) (D.span_le V (fun i => Submodule.subset_span ⟨i, rfl⟩))
  have hRankV : 5 ≤ Module.finrank F V := hV.symm ▸ hRank
  obtain ⟨f, hmem, _, hLI⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range D.direction)
  choose index hindex using hmem
  let g : Fin 5 ↪ Fin (Module.finrank F V) := Fin.castLEEmb hRankV
  let j := index ∘ g
  have hj : D.direction ∘ j = f ∘ g := funext (fun a => hindex (g a))
  have hind : LinearIndependent F (D.direction ∘ j) := hj.symm ▸ hLI.comp g g.injective
  exact ⟨⟨j, Function.Injective.of_comp hind.injective⟩, hind⟩

/-- In the 27-shift counterexample, any five chosen directions have total loss at most 42. -/
private theorem five_budget27 {n : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B 13}
    (D : OrderedPairs P)
    (htri : ∀ J : Finset (Fin 13), J.card = 3 → ∑ i ∈ J, loss B (D.direction i) ≤ 26)
    (J : Finset (Fin 13)) (hJ : J.card = 5) :
    ∑ i ∈ J, loss B (D.direction i) ≤ 42 := by
  let T : Finset (Fin 13) := {10, 11, 12}
  have hT : T.card = 3 := by decide
  have htsum := htri T hT
  have h10 : loss B (D.direction 10) ≤ 8 := by
    have h11 := D.ordered (show (10 : Fin 13) ≤ 11 by decide)
    have h12 := D.ordered (show (10 : Fin 13) ≤ 12 by decide)
    have hSum : (∑ i ∈ T, loss B (D.direction i)) =
        loss B (D.direction 10) + loss B (D.direction 11) + loss B (D.direction 12) := by
      unfold T
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      omega
    dsimp only at h11 h12
    omega
  obtain ⟨Q, hTQ, hQJ, hQ⟩ := exists_subsuperset_card_eq
    (inter_subset_left : J ∩ T ⊆ J)
    ((card_le_card (inter_subset_right : J ∩ T ⊆ T)).trans_eq hT) (by omega : 3 ≤ J.card)
  have hsum := sum_sdiff (f := fun i => loss B (D.direction i)) hQJ
  have hbound : (∑ i ∈ J \ Q, loss B (D.direction i)) ≤ 16 := by
    calc
      _ ≤ ∑ _i ∈ J \ Q, 8 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hiJ, hiQ⟩ := mem_sdiff.mp hi
        have hiT : i ∉ T := fun h => hiQ (hTQ (mem_inter.mpr ⟨hiJ, h⟩))
        apply (D.ordered ?_).trans h10
        change i.val ≤ 10
        by_contra! h
        have hCases : i = 11 ∨ i = 12 := by
          have hc : i.val < 13 := i.isLt
          rcases (show i.val = 11 ∨ i.val = 12 from by omega) with he | he
          · exact Or.inl (Fin.ext he)
          · exact Or.inr (Fin.ext he)
        rcases hCases with rfl | rfl <;> exact hiT (by decide)
      _ = 16 := by simp [card_sdiff_of_subset hQJ, hJ, hQ]
  have hqsum := htri Q hQ
  omega

theorem select_five27 {n : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B 13}
    (D : OrderedPairs P) (hRank : 5 ≤ Module.finrank F (Eighteen.shiftSpan P.shifts))
    (htri : ∀ J : Finset (Fin 13), J.card = 3 → ∑ i ∈ J, loss B (D.direction i) ≤ 26) :
    ∃ f : Fin 5 → Ambient n, LinearIndependent F f ∧ (∀ i, f i ∈ P.shifts) ∧
      (∑ i, loss B (f i)) ≤ 42 := by
  obtain ⟨i, hi⟩ := five_of_rank D hRank
  have h := five_budget27 D htri (univ.map i) (by simp)
  rw [sum_map] at h
  exact ⟨D.direction ∘ i, hi, fun j => D.mem (i j), h⟩

theorem selected_cap27 {n : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B 13}
    (D : OrderedPairs P)
    (htri : ∀ J : Finset (Fin 13), J.card = 3 → ∑ i ∈ J, loss B (D.direction i) ≤ 26)
    (j : Fin 13) : loss B (D.direction j) ≤ 26 := by
  obtain ⟨J, hj, _, hJ⟩ := exists_subsuperset_card_eq
    (subset_univ ({j} : Finset (Fin 13))) (by simp : ({j} : Finset (Fin 13)).card ≤ 3)
    (by simp : 3 ≤ (univ : Finset (Fin 13)).card)
  exact (single_le_sum (f := fun i => loss B (D.direction i)) (fun _ _ => Nat.zero_le _)
    (hj (mem_singleton_self _))).trans (htri J hJ)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
