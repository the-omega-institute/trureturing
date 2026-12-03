/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for twenty shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviNineteenShiftMaximum
import D5.S0.FiniteGeometry.JohnsonRaviTwentyFiberReduction

/-! # The ternary additive-triple maximum for twenty shifts -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option maxRecDepth 4096

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset
open EighteenCertificate (tripleHorizontal)
namespace Twenty

private theorem attainment {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 20 ∧ B.card = t ∧
      shiftTripleCount A B = 20 * t - twentyDeficit (t : ZMod 27) := by
  have hR := residue_attainment (t : ZMod 27)
  rw [ZMod.val_natCast] at hR
  obtain ⟨A, B, hA, hB, hscore⟩ :=
    exists_lifted_cube_attainment (by omega) ht (cubeInitialSegment 20) _ hR.1
  have hcard : (cubeInitialSegment 20).card = 20 := by decide +kernel
  rw [hcard] at hA hscore
  exact ⟨A, B, hA, hB, by omega⟩

private theorem last_fiber (D : Finset Cube) (C : Finset (Cube × F)) (hD : D.card = 19) :
    lastLocal (Eighteen.sliceOccupancy C 0) (Eighteen.sliceOccupancy C 1)
      (Eighteen.sliceOccupancy C 2) ≤
      19 * C.card - shiftTripleCount (cubeHorizontal D) C := by
  have h0 := Nineteen.cube_upper D (slice C 0) hD
  have h1 := Nineteen.cube_upper D (slice C 1) hD
  have h2 := Nineteen.cube_upper D (slice C 2) hD
  have hCard := card_eq_sum_cube_slices C
  simp only [lastLocal, Eighteen.sliceOccupancy, cubeHorizontal, shiftTripleCount_liftProductShift,
    ternary_sum, hCard, Nat.mul_add]
  change _ ≤ 19 * (slice C 0).card + 19 * (slice C 1).card + 19 * (slice C 2).card -
    (shiftTripleCount D (slice C 0) + shiftTripleCount D (slice C 1) + shiftTripleCount D (slice C 2))
  omega

/-- Deleting any selected shift leaves a nineteen-shift instance. -/
private theorem directional_cap_of_strict {n : ℕ} (A B : Finset (Ambient n))
    (hA : A.card = 20) (hn : 4 ≤ n) (hB : B.card < 3 ^ n)
    (hbad : 20 * B.card < shiftTripleCount A B + twentyDeficit (B.card : ZMod 27))
    (a : Ambient n) (ha : a ∈ A) :
    B.card - shiftCount B a + 1 ≤ min (cyclicDistance (B.card : ZMod 27)) 9 := by
  classical
  have hcard : (A.erase a).card = 19 := by rw [card_erase_of_mem ha, hA]
  have h19 := (result_nineteen hn hB).2
    ⟨A.erase a, B, hcard, rfl, rfl⟩
  rw [← Nineteen.formula] at h19
  change shiftTripleCount (A.erase a) B ≤ _ at h19
  have hdef : NineteenCertificate.nineteenDeficit (B.card : ZMod 27) ≤ 19 * B.card := by
    have hres := (by decide +kernel : ∀ r : ZMod 27,
      NineteenCertificate.nineteenDeficit r ≤ 19 * r.val) (B.card : ZMod 27)
    rw [ZMod.val_natCast] at hres
    exact hres.trans (Nat.mul_le_mul_left 19 (Nat.mod_le B.card 27))
  have hsum : shiftTripleCount (A.erase a) B + shiftCount B a = shiftTripleCount A B := by
    simp only [shiftTripleCount_eq_sum_shiftCount, sum_erase_add _ _ ha]
  have hinc := twenty_increment (B.card : ZMod 27)
  have hscore := shiftCount_le_card B a
  omega

private theorem transverse {n : ℕ} (A S B : Finset (Ambient n))
    (hA : A.card = 20) (hSA : S ⊆ A)
    (hs : S.card = 7 ∨ S.card = 9 ∨ S.card = 11 ∨ S.card = 13 ∨ S.card = 15 ∨ S.card = 17 ∨ S.card = 19)
    (hneg : ∀ p ∈ S, -p ∈ S) (hzero : 0 ∈ S)
    (z : Ambient n) (hrank : Module.finrank F (Eighteen.shiftSpan S) = 3)
    (hz : z ∉ Eighteen.shiftSpan S)
    (hInside : ∀ p ∈ S, shiftCount B z ≤ shiftCount B p)
    (hOutside : ∀ p ∉ S, shiftCount B p ≤ shiftCount B z)
    (hq : (B.card - shiftCount B z) + 1 ≤ min (cyclicDistance (B.card : ZMod 27)) 9)
    (hcap : ∀ p ∈ A, B.card - shiftCount B p + 1 ≤ min (cyclicDistance (B.card : ZMod 27)) 9)
    (hm : (B.card : ZMod 27).val ≤ 13)
    (hbad : S.card * B.card - shiftTripleCount S B + (20 - S.card) * (B.card - shiftCount B z) <
      twentyDeficit (B.card : ZMod 27))
    (hstrict : 20 * B.card < shiftTripleCount A B + twentyDeficit (B.card : ZMod 27)) : False := by
  classical
  obtain ⟨u, v, w, hu, hv, hw, hLI, hspan⟩ := Eighteen.basis_of_span_rank_three S hrank
  refine with_full_transverse_coordinates S B hneg hzero u v w z hu hv hw hLI
    (fun p hp => hspan.symm ▸ Submodule.subset_span hp) (hspan.symm ▸ hz) hInside ?_
  intro W _ e D hmap hD hDz hDn hFirst hSecond hThird C a b c hdir hr hSpread hSum
  have hSeven (h : S.card = 7) : D = cubeSevenShifts := by
    exact (Finset.eq_of_subset_of_card_le
      (cubeSeven_subset D hDz hDn hFirst hSecond hThird) (by rw [hD, h]; decide)).symm
  have hSpanD := Eighteen.span_eq_top_of_axes D hFirst hSecond hThird
  let q := B.card - shiftCount B z
  have hq8 : q ≤ 8 := by change q + 1 ≤ _ at hq; omega
  let H := S.card * B.card - shiftTripleCount S B
  let f := ∑ i : W, spread (a i).val (b i).val (c i).val
  have hhq : H ≤ (S.card - 1) * q :=
    horizontal_cap S B hzero q (fun p hp => Nat.sub_le_sub_left (hInside p hp) _)
  by_cases h19 : S.card = 19
  · have hh : ∑ i : W, lastLocal (a i) (b i) (c i) ≤ H := by
      change _ ≤ S.card * B.card - _
      rw [← hSum]
      apply sum_le_sum
      intro i _
      rw [h19]
      exact last_fiber D (C i) (hD.trans h19)
    apply last_prefix_impossible univ a b c q H f (B.card : ZMod 27) hr hh rfl hSpread hq
    · simpa [h19] using hhq
    · change H + (20 - S.card) * q < _ at hbad
      simpa [h19] using hbad
  have hs' : S.card = 7 ∨ S.card = 9 ∨ S.card = 11 ∨ S.card = 13 ∨ S.card = 15 ∨ S.card = 17 := by
    rcases hs with h | h | h | h | h | h | h <;> omega
  have hh : ∑ i : W, tripleHorizontal S.card q (a i) (b i) (c i) ≤ H := by
    change _ ≤ S.card * B.card - _
    rw [← hSum]
    apply sum_le_sum
    intro i _
    exact Eighteen.horizontal_fiber _ q hs' D (C i) hD hDz hDn hSpanD hSeven hq8 (hdir i)
  obtain ⟨low,hlow,hrow⟩ := aggregate_profiles univ a b c S.card q H f (B.card : ZMod 27)
    hs' hr hh rfl hSpread hq hhq hbad
  let m := (B.card : ZMod 27).val
  have hdist : cyclicDistance (B.card : ZMod 27) = m := by
    unfold cyclicDistance
    change min m (27-m) = m
    change m ≤ 13 at hm
    omega
  rw [hdist] at hrow
  have hmcast : (m : ZMod 27) = (B.card : ZMod 27) := ZMod.natCast_zmod_val _
  have hocc (i : W) : allowedOccupancy S.card (m : ZMod 27) f (a i) (b i) (c i) = true := by
    rw [hmcast]
    exact forced_occupancy univ a b c S.card q H f (B.card : ZMod 27)
      hs' hr hh rfl hSpread hq hhq hbad i (mem_univ i)
  obtain ⟨i, hi, hpat, hother⟩ :=
    unique_partial C a b c S.card m q f low hrow (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl hocc
  have h := close_ambient_partial A S B z W e D C i S.card m q f low hrow hA rfl hSA hzero
    hmap (fun _ => rfl) hi hpat hother rfl (by simpa only [hdist] using hcap) hInside hOutside hlow
  rw [hmcast] at h
  omega

private theorem upper_small {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 20)
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) (hm : (B.card : ZMod 27).val ≤ 13) :
    shiftTripleCount A B + twentyDeficit (B.card : ZMod 27) ≤ 20 * B.card := by
  classical
  have hroom : 20 ≤ 3 ^ n := (show 20 ≤ 3 ^ 4 by decide).trans
    (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨P, _, hCross⟩ := Eighteen.greedy_prefix_with_rank B 9 (by omega)
  have hP : P.shifts.card = 19 := P.card_eq
  have hfull : (univ : Finset (Ambient n)).card = 3 ^ n := by simp [Ambient, ZMod.card]
  obtain ⟨z, _, hz, hzmax⟩ := choose_shift univ B P.shifts (by rw [hP, hfull]; omega)
  let T := insert z P.shifts
  have hT : T.card = 20 := by rw [Finset.card_insert_of_notMem hz, hP]
  have hPT : P.shifts ⊆ T := subset_insert _ _
  have hcompare := shiftTripleCount_le_of_threshold A T B (shiftCount B z)
    (fun p _ hp => hzmax p (mem_univ _) (fun hp' => hp (hPT hp'))) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · rfl
      · exact P.scores p hp z hz)
  rw [hA, hT] at hcompare
  apply (Nat.add_le_add_right (Nat.le_of_add_le_add_right hcompare) _).trans
  by_contra! hbad
  have hcap := directional_cap_of_strict T B hT hn hB hbad
  have hzcap := hcap z (mem_insert_self _ _)
  have tail_case {j : ℕ} (Q : GreedyPrefix B j) (p : Ambient n)
      (hj : 3 ≤ j) (hj9 : j ≤ 9) (hQP : Q.shifts ⊆ P.shifts)
      (hRank : Module.finrank F (Eighteen.shiftSpan Q.shifts) = 3)
      (hp : p ∉ Eighteen.shiftSpan Q.shifts) (hpQ : p ∉ Q.shifts)
      (hpmax : ∀ d ∉ Q.shifts, shiftCount B d ≤ shiftCount B p) : False := by
    let s := Q.shifts.card
    have hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 ∨ s = 19 := by
      have hc : s = 2 * j + 1 := Q.card_eq
      omega
    have hzQ : z ∉ Q.shifts := fun h => hz (hQP h)
    have hq := (Nat.add_le_add_right (Nat.sub_le_sub_left (hpmax z hzQ) B.card) 1).trans hzcap
    have htail := score_add_tail_bound T Q.shifts B p (hQP.trans hPT) hpmax
    rw [hT] at htail
    have hstrict : s * B.card - shiftTripleCount Q.shifts B +
        (20 - s) * (B.card - shiftCount B p) < twentyDeficit (B.card : ZMod 27) := by
      have hsB : shiftTripleCount Q.shifts B ≤ s * B.card := score_le_mul_card _ _
      have hpB := Nat.mul_le_mul_left (20 - s) (shiftCount_le_card B p)
      have hs20 : s ≤ 20 := by have hc : s = 2 * j + 1 := Q.card_eq; omega
      have hmul : 20 * B.card = s * B.card + (20 - s) * B.card := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hs20]
      change _ ≤ _ + (20 - s) * shiftCount B p at htail
      rw [Nat.mul_sub_left_distrib]
      omega
    exact transverse T Q.shifts B hT (hQP.trans hPT) hs Q.neg_mem Q.zero_mem p hRank hp
      (fun d hd => Q.scores d hd p hpQ) hpmax hq hcap hm hstrict hbad
  by_cases hLarge : 3 < Module.finrank F (Eighteen.shiftSpan P.shifts)
  · obtain ⟨j, Q, p, hj, hj9, hQP, hRank, hp, hpQ, hpmax⟩ := hCross hLarge
    exact tail_case Q p hj hj9.le hQP hRank hp hpQ hpmax
  · have hRank : Module.finrank F (Eighteen.shiftSpan P.shifts) = 3 := by
      have := Eighteen.span_rank_ge_three P.shifts (by omega)
      omega
    by_cases hzSpan : z ∈ Eighteen.shiftSpan P.shifts
    · obtain ⟨u, v, w, _, _, _, hLI, hspan⟩ := Eighteen.basis_of_span_rank_three P.shifts hRank
      have hInside : ∀ p ∈ T, p ∈ Submodule.span F (Set.range ![u, v, w]) := by
        intro p hp
        rw [hspan]
        rcases mem_insert.mp hp with rfl | hp
        · exact hzSpan
        · exact Submodule.subset_span hp
      exact (not_lt_of_ge (cube_span_upper T B hT u v w hLI hInside
        twentyDeficit (by decide) subadditive cube_upper)) hbad
    · exact tail_case P z (by decide) le_rfl (Subset.refl _) hRank hzSpan hz
        (fun d hd => hzmax d (mem_univ _) hd)

private theorem upper {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 20)
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) :
    shiftTripleCount A B + twentyDeficit (B.card : ZMod 27) ≤ 20 * B.card := by
  classical
  by_cases hm : (B.card : ZMod 27).val ≤ 13
  · exact upper_small A B hA hn hB hm
  have hfull : Fintype.card (Ambient n) = 3 ^ n := by simp [Ambient, ZMod.card]
  have hBpos : 0 < B.card := by
    by_contra! h
    have hz : B.card = 0 := by omega
    rw [hz] at hm
    exact hm (by decide)
  have hBc : Bᶜ.card < 3 ^ n := by rw [card_compl, hfull]; omega
  have hpow : ((3 ^ n : ℕ) : ZMod 27) = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    rw [pow_add, Nat.cast_mul, show (((3 ^ 3 : ℕ) : ZMod 27)) = 0 by decide, zero_mul]
  have hmod : (Bᶜ.card : ZMod 27) = -(B.card : ZMod 27) := by
    rw [card_compl, hfull, Nat.cast_sub hB.le, hpow, zero_sub]
  have hsmall : (Bᶜ.card : ZMod 27).val ≤ 13 := by
    rw [hmod]
    exact (by decide +kernel : ∀ r : ZMod 27, ¬ r.val ≤ 13 → (-r).val ≤ 13) _ hm
  have hdef := (by decide +kernel : ∀ r : ZMod 27, twentyDeficit (-r) = twentyDeficit r)
    (B.card : ZMod 27)
  have h := upper_small A Bᶜ hA hn hBc hsmall
  rw [hmod, hdef] at h
  have hloss : 20 * Bᶜ.card - shiftTripleCount A Bᶜ = 20 * B.card - shiftTripleCount A B := by
    rw [← hA, ← sum_losses_eq, ← sum_losses_eq]
    exact sum_congr rfl fun d _ => loss_compl_general B d
  have hle := score_le_mul_card A B
  rw [hA] at hle
  omega

end Twenty

/-- Exact ordered additive-triple maximum for twenty shifts at every residue modulo 27. -/
theorem result_twenty {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 20 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (20 * (t - t % 27) + (t % 27) ^ 2 -
        7 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27))) := by
  rw [← Twenty.formula]
  constructor
  · obtain ⟨A, B, hA, hB, hscore⟩ := Twenty.attainment hn ht
    exact ⟨A, B, hA, hB, hscore⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := Twenty.upper A B hA hn (hB ▸ ht)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
