/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddTenWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/OddTenWitness
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Six odd-use rows yield a ten-point witness. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SixRowProfile
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TripleClassification
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TenPointCover

/-! Constructing witnesses from Research 23, comment 7832082721. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

private def wt (s : Fin 6 → Bool) := (univ.filter fun a => s a = true).card

private def pattern (i : Fin 10) (b : Bool) (a : Fin 6) : Bool :=
  (a == 0 || a == (tripleEdges i).1 || a == (tripleEdges i).2) == b

private def hit (s : Fin 6 → Bool) (b : Bool) (i : Fin 10) : ℕ :=
  if ∀ a, s a = pattern i b a then 1 else 0

private def localEqs (s : Fin 6 → Bool) : Prop :=
  let x := hit s true
  let y := hit s false
  (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) + (x 3 + y 3) + (x 4 + y 4) + (x 5 + y 5) + (x 6 + y 6) + (x 7 + y 7) + (x 8 + y 8) + (x 9 + y 9) = (if wt s = 3 then 1 else 0) ∧
  x 0 + x 1 + x 2 + x 3 = (if s 0 = true ∧ s 1 = true then 1 else 0) ∧
  x 0 + x 4 + x 5 + x 6 = (if s 0 = true ∧ s 2 = true then 1 else 0) ∧
  x 1 + x 4 + x 7 + x 8 = (if s 0 = true ∧ s 3 = true then 1 else 0) ∧
  x 2 + x 5 + x 7 + x 9 = (if s 0 = true ∧ s 4 = true then 1 else 0) ∧
  x 3 + x 6 + x 8 + x 9 = (if s 0 = true ∧ s 5 = true then 1 else 0) ∧
  x 0 + y 7 + y 8 + y 9 = (if s 1 = true ∧ s 2 = true then 1 else 0) ∧
  x 1 + y 5 + y 6 + y 9 = (if s 1 = true ∧ s 3 = true then 1 else 0) ∧
  x 2 + y 4 + y 6 + y 8 = (if s 1 = true ∧ s 4 = true then 1 else 0) ∧
  x 3 + y 4 + y 5 + y 7 = (if s 1 = true ∧ s 5 = true then 1 else 0) ∧
  x 4 + y 2 + y 3 + y 9 = (if s 2 = true ∧ s 3 = true then 1 else 0) ∧
  x 5 + y 1 + y 3 + y 8 = (if s 2 = true ∧ s 4 = true then 1 else 0) ∧
  x 6 + y 1 + y 2 + y 7 = (if s 2 = true ∧ s 5 = true then 1 else 0) ∧
  x 7 + y 0 + y 3 + y 6 = (if s 3 = true ∧ s 4 = true then 1 else 0) ∧
  x 8 + y 0 + y 2 + y 5 = (if s 3 = true ∧ s 5 = true then 1 else 0) ∧
  x 9 + y 0 + y 1 + y 4 = (if s 4 = true ∧ s 5 = true then 1 else 0)

private theorem tabulate (s : Fin 6 → Bool) :
    s = ![s 0,s 1,s 2,s 3,s 4,s 5] := by
  funext i
  revert i
  simp [Fin.forall_fin_succ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
-- Check all six-bit incidence vectors, including the singleton and empty cases.
private theorem local_eqs (s : Fin 6 → Bool) (h : wt s = 0 ∨ wt s = 1 ∨ wt s = 3) :
    localEqs s := by
  have test : ∀ a b c d e f : Bool,
      let v : Fin 6 → Bool := ![a,b,c,d,e,f]
      (wt v = 0 ∨ wt v = 1 ∨ wt v = 3) → localEqs v := by
    unfold localEqs
    decide +kernel
  rw [tabulate s] at h ⊢
  exact test _ _ _ _ _ _ h

private theorem code (s : Fin 6 → Bool) (h : wt s = 3) :
    ∃ i b, ∀ a, s a = pattern i b a := by
  have test : ∀ a b c d e f : Bool,
      let v : Fin 6 → Bool := ![a,b,c,d,e,f]
      wt v = 3 → ∃ i b, ∀ j, v j = pattern i b j := by decide +kernel
  rw [tabulate s] at h ⊢
  exact test _ _ _ _ _ _ h

variable {W : Type*} [DecidableEq W]

set_option maxHeartbeats 3000000 in
-- Sum the sixteen pointwise equalities over the ambient point set.
omit [DecidableEq W] in
private theorem balance (P : Finset W) (s : W → Fin 6 → Bool)
    (allowed : ∀ z ∈ P, wt (s z) = 0 ∨ wt (s z) = 1 ∨ wt (s z) = 3)
    (ten : (P.filter fun z => wt (s z) = 3).card = 10)
    (pairs : ∀ i j, i ≠ j → (P.filter fun z => s z i = true ∧ s z j = true).card = 2) :
    tripleBalance (fun i => ∑ z ∈ P, hit (s z) true i)
      (fun i => ∑ z ∈ P, hit (s z) false i) := by
  unfold tripleBalance linkDegrees
  simp only [← sum_add_distrib]
  have localAt (z) (hz : z ∈ P) := local_eqs (s z) (allowed z hz)
  unfold localEqs at localAt
  have count (p : W → Prop) [DecidablePred p] (f : W → ℕ) (n : ℕ)
      (hc : (P.filter p).card = n) (e : ∀ z ∈ P, f z = if p z then 1 else 0) :
      ∑ z ∈ P, f z = n := by
    rw [sum_congr rfl e, ← sum_filter, sum_const, smul_eq_mul, mul_one, hc]
  refine ⟨?_,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact count _ _ _ ten (fun z hz => (localAt z hz).1)
  · exact count _ _ _ (pairs 0 1 (by decide)) (fun z hz => (localAt z hz).2.1)
  · exact count _ _ _ (pairs 0 2 (by decide)) (fun z hz => (localAt z hz).2.2.1)
  · exact count _ _ _ (pairs 0 3 (by decide)) (fun z hz => (localAt z hz).2.2.2.1)
  · exact count _ _ _ (pairs 0 4 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.1)
  · exact count _ _ _ (pairs 0 5 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.1)
  · exact count _ _ _ (pairs 1 2 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.2.1)
  · exact count _ _ _ (pairs 1 3 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.2.2.1)
  · exact count _ _ _ (pairs 1 4 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.2.2.2.1)
  · exact count _ _ _ (pairs 1 5 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.2.2.2.2.1)
  · exact count _ _ _ (pairs 2 3 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.2.2.2.2.2.1)
  · exact count _ _ _ (pairs 2 4 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.2.2.2.2.2.2.1)
  · exact count _ _ _ (pairs 2 5 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact count _ _ _ (pairs 3 4 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact count _ _ _ (pairs 3 5 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact count _ _ _ (pairs 4 5 (by decide)) (fun z hz => (localAt z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def col (j : Fin 10) (a : Fin 6) : Bool :=
  (sixRows[a.val]?.getD 0).testBit (55 - j.val)

private theorem column_data :
    (∀ j, wt (col j) = 3) ∧ (∀ j k, (∀ a, col j a = col k a) → j = k) := by
  decide +kernel

omit [DecidableEq W] in
private theorem decode (P : Finset W) (s : W → Fin 6 → Bool)
    (h : tripleBalance (fun i => ∑ z ∈ P, hit (s z) true i)
      (fun i => ∑ z ∈ P, hit (s z) false i)) :
    ∃ (f : Fin 6 → Fin 6) (c : Fin 10 → W), Function.Injective f ∧ Function.Injective c ∧
      (∀ j, c j ∈ P) ∧ ∀ j a, s (c j) (f a) = col j a := by
  obtain ⟨f,hf,freq⟩ := triple_classification _ _ h
  let e := Equiv.ofBijective f hf
  have pick (j : Fin 10) : ∃ z ∈ P, ∀ a, s z (f a) = col j a := by
    let v := col j ∘ e.symm
    have eq (a) : v (f a) = col j a := by
      change col j (e.symm (e a)) = _
      rw [e.symm_apply_apply]
    have w : wt v = 3 := by
      rw [← column_data.1 j]
      unfold wt
      apply card_bij (fun a _ => e.symm a)
      · intro a ha
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
      · exact fun _ _ _ _ h => e.symm.injective h
      · intro a ha
        refine ⟨e a,mem_filter.mpr ⟨mem_univ _,?_⟩,e.symm_apply_apply a⟩
        exact (eq a).trans (mem_filter.mp ha).2
    obtain ⟨i,b,hb⟩ := code v w
    have pos : 0 < tripleFrequency f i b := by
      unfold tripleFrequency
      apply List.length_pos_iff.mpr
      intro empty
      have member : j.val ∈ (List.range 10).filter (fun k =>
          (List.finRange 6).all fun a =>
            (sixRows[a.val]?.getD 0).testBit (55 - k) == pattern i b (f a)) := by
        refine List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,List.all_eq_true.mpr ?_⟩
        intro a _
        exact beq_iff_eq.mpr ((eq a).symm.trans (hb (f a)))
      rw [show (List.range 10).filter (fun k =>
          (List.finRange 6).all fun a =>
            (sixRows[a.val]?.getD 0).testBit (55 - k) == pattern i b (f a)) = []
          from empty] at member
      simp at member
    have same : (∑ z ∈ P, hit (s z) b i) = tripleFrequency f i b := by
      cases b
      · exact (freq i).2
      · exact (freq i).1
    rw [← same] at pos
    by_contra missing
    have zero : (∑ z ∈ P, hit (s z) b i) = 0 := by
      apply sum_eq_zero
      intro z hz
      unfold hit
      exact ite_eq_right (fun hmatch => missing ⟨z,hz,fun a =>
        (hmatch (f a)).trans ((hb (f a)).symm.trans (eq a))⟩)
    omega
  choose c hc matchC using pick
  refine ⟨f,c,hf.1,?_,hc,matchC⟩
  intro j k same
  apply column_data.2
  intro a
  rw [← matchC j a, ← matchC k a, same]

theorem odd_ten_witness (P : Finset W) (R S : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (incl : S ⊆ R) (ns : S.card = 6) (odd : OddUses S) : TenWitness P R := by
  classical
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = 6 by simpa using ns)).symm
  let r := fun i => (e i).val
  let s := fun (z : W) i => decide (z ∈ r i)
  have ir : Function.Injective r := fun _ _ h => e.injective (Subtype.ext h)
  have hr (i) : r i ∈ R := incl (e i).property
  have weight (z) : wt (s z) = (S.filter fun A => z ∈ A).card := by
    unfold wt
    apply card_bij (fun i _ => r i)
    · intro i hi
      exact mem_filter.mpr ⟨(e i).property,of_decide_eq_true (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => ir h
    · intro A ha
      obtain ⟨i,hi⟩ := e.surjective ⟨A,(mem_filter.mp ha).1⟩
      have same : r i = A := congrArg Subtype.val hi
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,decide_eq_true (same.symm ▸ (mem_filter.mp ha).2)⟩,same⟩
  obtain ⟨_,_,ten,allowed⟩ := six_row_profile P R S np nr sub size pair incl ns odd
  have pairs (i j) (ne : i ≠ j) :
      (P.filter fun z => s z i = true ∧ s z j = true).card = 2 := by
    rw [← pair _ (hr i) _ (hr j) (ir.ne ne)]
    apply congrArg Finset.card
    ext z
    simp only [mem_filter, s, decide_eq_true_eq, mem_inter]
    exact and_iff_right_of_imp (fun h => sub _ (hr i) h.1)
  have bal := balance P s (fun z hz => by rw [weight]; exact allowed z hz)
    (by simp only [weight]; exact ten) pairs
  obtain ⟨f,c,hf,hc,cp,matchC⟩ := decode P s bal
  refine ⟨r ∘ f,c,ir.comp hf,hc,fun i => hr _,cp,?_⟩
  intro i j bit
  exact of_decide_eq_true ((matchC j i).trans bit)

end CPECCBridge.Biplane
