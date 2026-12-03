/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/OddUpperBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact upper bounds at twenty-five and twenty-seven shifts. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.LocalBounds
import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.Rounding
import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.FiberOccupancy
import D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven.LossBudgets

/-! The exact upper bounds at twenty-five and twenty-seven shifts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven

open Finset Module
open scoped BigOperators symmDiff Pointwise

private noncomputable local instance spanFintype {n : ℕ}
    (H : Submodule F (Ambient n)) : Fintype H := Fintype.ofFinite H

private theorem deficit_subadditive (s : ℕ) (hs : s = 25 ∨ s = 27) (a b : ZMod 27) :
    deficit s (a + b) ≤ deficit s a + deficit s b := by
  rcases hs with rfl | rfl <;> revert a b <;> decide +kernel

private theorem deficit_neg (s : ℕ) (hs : s = 25 ∨ s = 27) (r : ZMod 27) :
    deficit s (-r) = deficit s r := by
  rcases hs with rfl | rfl <;> revert r <;> decide +kernel

private theorem small_deficit_identity (s m : ℕ) (hs : s = 25 ∨ s = 27) (hm : m ≤ 27) :
    residueValue s m + deficit s (m : ZMod 27) = s * m := by
  have h : ∀ i : Fin 28, residueValue s i.val + deficit s (i.val : ZMod 27) = s * i.val := by
    rcases hs with rfl | rfl <;> decide +kernel
  exact h ⟨m, by omega⟩

private theorem sum_deficit_le {W : Type*} [Fintype W] (s : ℕ) (hs : s = 25 ∨ s = 27)
    (m : W → ℕ) :
    deficit s (↑(∑ w, m w) : ZMod 27) ≤ ∑ w, deficit s (m w : ZMod 27) := by
  rw [Nat.cast_sum]
  apply Finset.le_sum_of_subadditive _ _ (deficit_subadditive s hs)
  rcases hs with rfl | rfl <;> decide +kernel

private theorem loss_compl {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (S C : Finset V) :
    S.card * Cᶜ.card - shiftTripleCount S Cᶜ = S.card * C.card - shiftTripleCount S C := by
  rw [← Twenty.sum_losses_eq, ← Twenty.sum_losses_eq]
  exact sum_congr rfl fun d _ => Twenty.loss_compl_general C d

private theorem small_score {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (s : ℕ) (hs : s = 25 ∨ s = 27)
    (S C : Finset V) (hS : S.card = s) (h0 : 0 ∈ S)
    (hneg : ∀ a ∈ S, -a ∈ S) (hC : C.card ≤ 27) :
    shiftTripleCount S C + deficit s (C.card : ZMod 27) ≤ s * C.card := by
  have h := small_deficit_identity s C.card hs hC
  rw [← h]
  apply Nat.add_le_add_right
  rcases hs with rfl | rfl
  · exact twentyfive_small_occupancy_upper S C hS h0 hneg hC
  · unfold residueValue
    simp only [Nat.sub_self, zero_mul, Nat.sub_zero]
    rw [← shiftTripleCount_univ]
    simp only [shiftTripleCount_eq_sum_shiftCount]
    exact sum_le_sum_of_subset (subset_univ S)

private theorem endpoint_of_deficit {n s : ℕ} (hs : s = 25 ∨ s = 27)
    (A B : Finset (Ambient n))
    (h : shiftTripleCount A B + deficit s (B.card : ZMod 27) ≤ s * B.card) :
    shiftTripleCount A B ≤ endpoint s B.card := by
  rw [endpoint_eq_sub s B.card (by tauto)]
  omega

section Fibers

variable {n : ℕ} (H : Submodule F (Ambient n))

private theorem fiber_bound {s : ℕ} (hs : s = 25 ∨ s = 27)
    (A B : Finset (Ambient n)) (hA : A.card = s) (h0 : 0 ∈ A)
    (hneg : ∀ a ∈ A, -a ∈ A) (hMem : ∀ a ∈ A, a ∈ H)
    (hLocal : ∀ (S C : Finset H), S.card = s → 0 ∈ S → (∀ a ∈ S, -a ∈ S) →
      (∃ w, C = productFiber (coordinates H).toAddEquiv B w) →
      shiftTripleCount S C + deficit s (C.card : ZMod 27) ≤ s * C.card) :
    shiftTripleCount A B + deficit s (B.card : ZMod 27) ≤ s * B.card := by
  classical
  let W := (Submodule.exists_isCompl H).choose
  let e := (coordinates H).toAddEquiv
  let S := A.preimage (liftProductShift e) (liftProductShift e).injective.injOn
  have he (x : H) : liftProductShift e x = x.val := by
    apply e.injective
    change e (e.symm (x, 0)) = e x.val
    rw [e.apply_symm_apply]
    exact (horizontal_of_mem H x.val x.property).symm
  have hLift : S.map (liftProductShift e) = A := by
    ext a
    rw [mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_preimage.mp hx
    · intro ha
      refine ⟨⟨a, hMem a ha⟩, ?_, he _⟩
      exact mem_preimage.mpr (by rwa [he])
  have hcard : S.card = s := by rw [← card_map (liftProductShift e), hLift, hA]
  have hz : 0 ∈ S := mem_preimage.mpr (by simpa [he] using h0)
  have hn (a : H) (ha : a ∈ S) : -a ∈ S := by
    apply mem_preimage.mpr
    rw [he]
    have ha' := mem_preimage.mp ha
    rw [he] at ha'
    exact hneg _ ha'
  rw [← hLift, shiftTripleCount_liftProductShift, card_eq_sum_productFibers e B, Finset.mul_sum]
  refine (Nat.add_le_add_left (sum_deficit_le s hs fun w : W => (productFiber e B w).card) _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact sum_le_sum fun w _ => hLocal S _ hcard hz hn ⟨w, rfl⟩

private theorem card_span (d : ℕ) (hH : Module.finrank F H = d) : Fintype.card H = 3 ^ d := by
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card, hH]

end Fibers

/-- A rank-four span with four direction losses summing to at most 27 has a minority of at
most 27 points in every 81-point fiber. -/
private theorem span25 {n : ℕ} (A B : Finset (Ambient n)) (H : Submodule F (Ambient n))
    (hA : A.card = 25) (h0 : 0 ∈ A) (hneg : ∀ a ∈ A, -a ∈ A)
    (hMem : ∀ a ∈ A, a ∈ H) (hH : Module.finrank F H = 3 ∨ Module.finrank F H = 4)
    (hOcc : ∀ w, let C := productFiber (coordinates H).toAddEquiv B w
      C.card ≤ 27 ∨ Cᶜ.card ≤ 27) :
    shiftTripleCount A B ≤ endpoint 25 B.card := by
  apply endpoint_of_deficit (Or.inl rfl)
  apply fiber_bound H (Or.inl rfl) A B hA h0 hneg hMem
  rintro S C hS hz hn ⟨w, rfl⟩
  specialize hOcc w
  let C := productFiber (coordinates H).toAddEquiv B w
  change C.card ≤ 27 ∨ Cᶜ.card ≤ 27 at hOcc
  rcases hOcc with h | h
  · exact small_score 25 (Or.inl rfl) S C hS hz hn h
  · have hc := small_score 25 (Or.inl rfl) S Cᶜ hS hz hn h
    have hcast : (Fintype.card H : ZMod 27) = 0 := by
      rcases hH with hH | hH
      · rw [card_span H 3 hH]; decide
      · rw [card_span H 4 hH]; decide
    have hres : (Cᶜ.card : ZMod 27) = -(C.card : ZMod 27) := by
      rw [card_compl, Nat.cast_sub C.card_le_univ, hcast, zero_sub]
    rw [hres, deficit_neg 25 (Or.inl rfl)] at hc
    have hl := loss_compl S C
    rw [hS] at hl
    change shiftTripleCount S C + deficit 25 (C.card : ZMod 27) ≤ 25 * C.card
    have hscore := score_le_mul_card S C
    rw [hS] at hscore
    omega

private theorem span27 {n : ℕ} (A B : Finset (Ambient n)) (H : Submodule F (Ambient n))
    (hA : A.card = 27) (h0 : 0 ∈ A) (hneg : ∀ a ∈ A, -a ∈ A)
    (hMem : ∀ a ∈ A, a ∈ H) (hH : Module.finrank F H = 3 ∨ Module.finrank F H = 4) :
    shiftTripleCount A B ≤ endpoint 27 B.card := by
  apply endpoint_of_deficit (Or.inr rfl)
  apply fiber_bound H (Or.inr rfl) A B hA h0 hneg hMem
  intro S C hS hz hn _
  rcases hH with hH | hH
  · exact small_score 27 (Or.inr rfl) S C hS hz hn (C.card_le_univ.trans_eq (card_span H 3 hH))
  · have h : shiftTripleCount S C ≤ endpoint 27 C.card := by
      simpa [endpoint, residueValue] using twentyseven_rankFour_residue_upper hH S C hS
    rw [endpoint_eq_sub _ _ (by simp)] at h
    have hr := Nat.mul_le_mul_left 27 (Nat.mod_le C.card 27)
    have hd : deficit 27 (C.card : ZMod 27) ≤ 27 * C.card := by
      unfold deficit
      rw [ZMod.val_natCast]
      exact (Nat.sub_le ..).trans hr
    omega


/-- Majority rounding is invariant under shifts in the rounding subspace. -/
theorem majority_stable {n : ℕ} (H : Submodule F (Ambient n)) (B : Finset (Ambient n)) :
    ∀ h ∈ H.toAddSubgroup, ∀ x, h + x ∈ majorityRound H B ↔ x ∈ majorityRound H B := by
  classical
  intro h hh x
  change h ∈ H at hh
  have hfilter : (B.filter fun y => y - (h + x) ∈ H) = (B.filter fun y => y - x ∈ H) := by
    ext y
    rw [mem_filter, mem_filter, show y - (h + x) = (y - x) - h by abel]
    rw [H.sub_mem_iff_left hh]
  simp [majorityRound, hfilter]

/-- The five-direction occupancy input needed by both odd upper bounds. -/
private theorem card_dvd_of_stable {n : ℕ} (H : Submodule F (Ambient n))
    (C : Finset (Ambient n))
    (hstable : ∀ h ∈ H.toAddSubgroup, ∀ x, h + x ∈ C ↔ x ∈ C) :
    Nat.card H.toAddSubgroup ∣ C.card := by
  let K := H.toAddSubgroup
  have hcosets : (C : Set (Ambient n)) + (K : Set (Ambient n)) = C := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, h, hh, rfl⟩ := Set.mem_add.mp hx
      simpa only [add_comm, mem_coe] using (hstable h hh c).mpr hc
    · intro hx
      exact Set.mem_add.mpr ⟨x, hx, 0, K.zero_mem, add_zero x⟩
  have h := AddSubgroup.card_add_eq_card_addSubgroup_add_card_quotient K (C : Set (Ambient n))
  rw [hcosets] at h
  change Nat.card C = _ at h
  rw [Nat.card_eq_finsetCard] at h
  exact ⟨_, h⟩

private theorem rounded_upper {n s : ℕ} (hs : s = 25 ∨ s = 27)
    (A B : Finset (Ambient n)) (hA : A.card = s) (h0 : 0 ∈ A)
    (hneg : ∀ a ∈ A, -a ∈ A) (hcap : ∀ a ∈ A, loss B a ≤ 26)
    (f : Fin 5 → Ambient n) (hLI : LinearIndependent F f)
    (hbudget : (∑ i, loss B (f i)) ≤ 42) :
    shiftTripleCount A B ≤ endpoint s B.card := by
  classical
  let H := Submodule.span F (Set.range f)
  let C := majorityRound H B
  let X := B \ C
  let Y := C \ B
  have herr : (B ∆ C).card ≤ 21 := rankFive_rounding_error B f hLI hbudget
  have herr' : X.card + Y.card ≤ 21 := by
    rw [Finset.symmDiff_def, card_union_of_disjoint] at herr
    · exact herr
    · exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hX := small_score s hs A X hA h0 hneg (by omega)
  have hY := small_score s hs A Y hA h0 hneg (by omega)
  have hstable := majority_stable H B
  have hRank : Module.finrank F H = 5 := (finrank_span_eq_card hLI).trans (Fintype.card_fin 5)
  have hcard : Nat.card H.toAddSubgroup = 243 := by
    change Nat.card H = 243
    rw [Nat.card_eq_fintype_card, card_span H 5 hRank]
    decide
  have hC0 : (C.card : ZMod 27) = 0 := by
    obtain ⟨k, hk⟩ := card_dvd_of_stable H C hstable
    rw [hk, hcard, Nat.cast_mul, show ((243 : ℕ) : ZMod 27) = 0 by decide, zero_mul]
  have hcardX := card_sdiff_add_card_inter B C
  have hcardY := card_sdiff_add_card_inter C B
  change X.card + (B ∩ C).card = B.card at hcardX
  change Y.card + (C ∩ B).card = C.card at hcardY
  rw [inter_comm C B] at hcardY
  have hres : (B.card : ZMod 27) = (X.card : ZMod 27) + -(Y.card : ZMod 27) := by
    have hx := congrArg (fun m : ℕ => (m : ZMod 27)) hcardX
    have hy := congrArg (fun m : ℕ => (m : ZMod 27)) hcardY
    simp only [Nat.cast_add] at hx hy
    change (Y.card : ZMod 27) + ((B ∩ C).card : ZMod 27) = (C.card : ZMod 27) at hy
    rw [hC0] at hy
    rw [← hx, eq_neg_of_add_eq_zero_right hy]
  have hdef : deficit s (B.card : ZMod 27) ≤
      deficit s (X.card : ZMod 27) + deficit s (Y.card : ZMod 27) := by
    rw [hres]
    exact (deficit_subadditive s hs ..).trans_eq (by rw [deficit_neg s hs])
  have hsplit : s * B.card - shiftTripleCount A B =
      (s * X.card - shiftTripleCount A X) + (s * Y.card - shiftTripleCount A Y) := by
    rw [← hA, ← Twenty.sum_losses_eq, ← Twenty.sum_losses_eq, ← Twenty.sum_losses_eq,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    have hsmall : loss B a + (B ∆ C).card < Nat.card H.toAddSubgroup := by
      rw [hcard]
      have := hcap a ha
      omega
    have hz := Rounding.loss_eq_zero_of_loss_add_card_symmDiff_lt H.toAddSubgroup
      B C a hstable hsmall
    exact Rounding.loss_eq_loss_sdiff_add_loss_sdiff B C a
      ((Rounding.loss_eq_zero_iff_stabilizes C a).mp hz)
  have hsB := score_le_mul_card A B
  rw [hA] at hsB
  apply endpoint_of_deficit hs
  omega

private theorem select_five25 {n : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B 12}
    (D : OrderedPairs P) (hRank : 5 ≤ Module.finrank F (Eighteen.shiftSpan P.shifts))
    (hcap : ∀ i, loss B (D.direction i) ≤ 8) :
    ∃ f : Fin 5 → Ambient n, LinearIndependent F f ∧ (∑ i, loss B (f i)) ≤ 42 := by
  obtain ⟨i, hi⟩ := five_of_rank D hRank
  refine ⟨D.direction ∘ i, hi, ?_⟩
  calc
    _ ≤ ∑ _j : Fin 5, 8 := sum_le_sum fun j _ => hcap (i j)
    _ ≤ 42 := by simp

private theorem cap_all {n k q : ℕ} {B : Finset (Ambient n)} {P : GreedyPrefix B k}
    (D : OrderedPairs P) (hcap : ∀ i, loss B (D.direction i) ≤ q) :
    ∀ a ∈ P.shifts, loss B a ≤ q := by
  intro a ha
  rcases (D.mem_iff a).mp ha with rfl | ⟨i, rfl | rfl⟩
  · simp
  · exact hcap i
  · simpa [shiftCount_neg] using hcap i

/-- The 25-shift upper bound uses the 23-shift endpoint and the rank-four and rank-five occupancy bounds. -/
theorem upper25 : Upper 25 := by
  intro n A B hn hB hA
  have hroom := Nat.pow_le_pow_right (by decide : 0 < 3) hn
  obtain ⟨P, ⟨D⟩⟩ := exists_ordered_pairs B 12 (by omega)
  apply (OrderedPairs.optimal (P := P) A (hA.trans P.card_eq.symm)).trans
  by_contra! hbad
  obtain ⟨hcap, htotal⟩ := budget25 D hn hB upper23 hbad
  let K := Eighteen.shiftSpan P.shifts
  have hge : 3 ≤ Module.finrank F K := Eighteen.span_rank_ge_three _ (by rw [P.card_eq]; decide)
  have hcl : P.shifts.card = 25 := P.card_eq
  by_cases h3 : Module.finrank F K = 3
  · have h := span25 P.shifts B K hcl P.zero_mem P.neg_mem
      (fun _ ha => Submodule.subset_span ha) (Or.inl h3)
      (fun w => Or.inl ((productFiber (coordinates K).toAddEquiv B w).card_le_univ.trans_eq
        (card_span K 3 h3)))
    exact (not_le_of_gt hbad) h
  by_cases h4 : Module.finrank F K = 4
  · obtain ⟨f, hf, hm, hsum⟩ := select_four25 D h4.ge hcap htotal
    let H := Submodule.span F (Set.range f)
    have hrank : Module.finrank F H = 4 := (finrank_span_eq_card hf).trans (Fintype.card_fin 4)
    have hHK : H = K := Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (hm i)))
      (by rw [h4, hrank])
    have h := span25 P.shifts B H hcl P.zero_mem P.neg_mem
      (fun _ ha => hHK.symm ▸ Submodule.subset_span ha) (Or.inr hrank) (rankFour_fiber_occupancy B f hf hsum)
    exact (not_le_of_gt hbad) h
  have hRank : 5 ≤ Module.finrank F K := by omega
  obtain ⟨f, hf, hsum⟩ := select_five25 D hRank hcap
  exact (not_le_of_gt hbad) (rounded_upper (Or.inl rfl) P.shifts B hcl P.zero_mem P.neg_mem
    (cap_all D fun i => (hcap i).trans (by decide)) f hf hsum)

/-- The 27-shift upper bound uses the rank-four score bound and rank-five rounding. -/
theorem upper27 : Upper 27 := by
  intro n A B hn hB hA
  have hroom := Nat.pow_le_pow_right (by decide : 0 < 3) hn
  obtain ⟨P, ⟨D⟩⟩ := exists_ordered_pairs B 13 (by omega)
  apply (OrderedPairs.optimal (P := P) A (hA.trans P.card_eq.symm)).trans
  by_contra! hbad
  have hcl : P.shifts.card = 27 := P.card_eq
  let K := Eighteen.shiftSpan P.shifts
  have hge : 3 ≤ Module.finrank F K := Eighteen.span_rank_ge_three _ (by rw [P.card_eq]; decide)
  by_cases h5 : 5 ≤ Module.finrank F K
  · have htri := budget27 D hn hB hbad
    obtain ⟨f, hf, _, hsum⟩ := select_five27 D h5 htri
    exact (not_le_of_gt hbad) (rounded_upper (Or.inr rfl) P.shifts B hcl P.zero_mem P.neg_mem
      (cap_all D (selected_cap27 D htri)) f hf hsum)
  have hRank : Module.finrank F K = 3 ∨ Module.finrank F K = 4 := by omega
  exact (not_le_of_gt hbad) (span27 P.shifts B K hcl P.zero_mem P.neg_mem
    (fun _ ha => Submodule.subset_span ha) hRank)

namespace OddUpperBounds

export TwentyFourToTwentySeven (deficit_subadditive)

end OddUpperBounds

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
