/- GID: D5/S0/FiniteGeometry/JohnsonRaviNineteenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviNineteenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for nineteen shifts at every residue. -/

import D5.S0.FiniteGeometry.JohnsonRaviEighteenShiftMaximum
import D5.S0.FiniteGeometry.JohnsonRaviNineteenCertificate

/-! # The ternary additive-triple maximum for nineteen shifts -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset
open NineteenCertificate (nineteenDeficit)
open SeventeenCertificate (seventeenDeficit)

namespace Nineteen

private theorem subadditive : ∀ r t : ZMod 27,
    nineteenDeficit (r + t) ≤ nineteenDeficit r + nineteenDeficit t := by
  decide +kernel

private theorem increment : ∀ r : ZMod 27,
    nineteenDeficit r = seventeenDeficit r + 2 * min (cyclicDistance r) 9 := by
  decide +kernel

private theorem deficit_even : ∀ r : ZMod 27, nineteenDeficit r % 2 = 0 := by
  decide +kernel

private theorem formula (t : ℕ) :
    19 * t - nineteenDeficit (t : ZMod 27) =
      19 * (t - t % 27) + (t % 27) ^ 2 -
        8 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  rw [max_eq_right (Nat.zero_le _)]
  have h := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + nineteenDeficit r = 19 * r.val + 8 * omittedMin r.val) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at h
  have := Nat.mod_le t 27
  omega

private theorem cube_upper (D C : Finset Cube) (hD : D.card = 19) :
    shiftTripleCount D C + nineteenDeficit (C.card : ZMod 27) ≤ 19 * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + nineteenDeficit (m.val : ZMod 27) = 19 * m.val + 8 * omittedMin m.val)
      ⟨C.card, hC⟩
  have h := cube_omitted_upper D C
  rw [hD] at h
  change _ + 8 * omittedMin C.card ≤ _ at h
  dsimp only at hOcc
  omega

private theorem residue_attainment : ∀ r : ZMod 27,
    (cubeInitialSegment r.val).card = r.val ∧
      shiftTripleCount (cubeInitialSegment 19) (cubeInitialSegment r.val) +
        nineteenDeficit r = 19 * r.val := by
  decide +kernel

private theorem attainment {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 19 ∧ B.card = t ∧
      shiftTripleCount A B = 19 * t - nineteenDeficit (t : ZMod 27) := by
  have hR := residue_attainment (t : ZMod 27)
  rw [ZMod.val_natCast] at hR
  obtain ⟨A, B, hA, hB, hscore⟩ :=
    exists_lifted_cube_attainment (by omega) ht (cubeInitialSegment 19) _ hR.1
  have hcard : (cubeInitialSegment 19).card = 19 := by decide +kernel
  rw [hcard] at hA hscore
  exact ⟨A, B, hA, hB, by omega⟩

private theorem transverse {n : ℕ} (S B : Finset (Ambient n))
    (hs : S.card = 7 ∨ S.card = 9 ∨ S.card = 11 ∨ S.card = 13 ∨ S.card = 15 ∨ S.card = 17)
    (hneg : ∀ p ∈ S, -p ∈ S) (hzero : 0 ∈ S)
    (z : Ambient n) (hrank : Module.finrank F (Eighteen.shiftSpan S) = 3)
    (hz : z ∉ Eighteen.shiftSpan S)
    (hInside : ∀ p ∈ S, shiftCount B z ≤ shiftCount B p)
    (hq : (B.card - shiftCount B z) + 1 ≤ min (cyclicDistance (B.card : ZMod 27)) 9)
    (hbad : S.card * B.card - shiftTripleCount S B + (19 - S.card) * (B.card - shiftCount B z) <
      nineteenDeficit (B.card : ZMod 27)) : False := by
  classical
  obtain ⟨u, v, w, hu, hv, hw, hLI, hspan⟩ := Eighteen.basis_of_span_rank_three S hrank
  refine with_transverse_cube_fibers S B S.card rfl hneg hzero u v w z hLI
    (fun p hp => hspan.symm ▸ Submodule.subset_span hp) (hspan.symm ▸ hz) hInside ?_
  intro W _ D C a b c hD hDz hDn hDu hDv hDw ha hb hc hdir hr hSpread hSum
  let q := B.card - shiftCount B z
  have hq8 : q ≤ 8 := by change q + 1 ≤ _ at hq; omega
  have hFirst := hDu hu
  have hSecond := hDv hv
  have hThird := hDw hw
  have hSeven (h : S.card = 7) : D = cubeSevenShifts :=
    (Finset.eq_of_subset_of_card_le
      (cubeSeven_subset D hDz hDn hFirst hSecond hThird) (by rw [hD, h]; decide)).symm
  have hSpanD := Eighteen.span_eq_top_of_axes D hFirst hSecond hThird
  refine NineteenCertificate.strict_nineteen_deficit_impossible univ a b c
    S.card q _ _ hs hr ?_ hSpread hq (horizontal_cap S B hzero q
      (fun p hp => Nat.sub_le_sub_left (hInside p hp) _)) hbad
  rw [← hSum]
  exact Finset.sum_le_sum fun i _ => by
    rw [show a i = Eighteen.sliceOccupancy (C i) 0 from Fin.ext (ha i),
        show b i = Eighteen.sliceOccupancy (C i) 1 from Fin.ext (hb i),
        show c i = Eighteen.sliceOccupancy (C i) 2 from Fin.ext (hc i)]
    exact Eighteen.horizontal_fiber _ q hs D (C i) hD hDz hDn hSpanD hSeven hq8 (hdir i)

private theorem upper {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 19)
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) :
    shiftTripleCount A B + nineteenDeficit (B.card : ZMod 27) ≤ 19 * B.card := by
  classical
  have hroom : 19 ≤ 3 ^ n := (show 19 ≤ 3 ^ 4 by decide).trans
    (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨P, _, hCross⟩ := Eighteen.greedy_prefix_with_rank B 8 (by omega)
  obtain ⟨z, T, hz, hzmax, hTshifts⟩ := P.step (by omega)
  have hPT : P.shifts ⊆ T.shifts := hTshifts ▸ subset_adjoin _ _
  have hT : T.shifts.card = 19 := T.card_eq
  have hcompare := shiftTripleCount_le_of_threshold A T.shifts B (shiftCount B z)
    (fun p _ hp => hzmax p (fun hp' => hp (hPT hp'))) (by
      intro p hp
      rw [hTshifts] at hp
      simp only [adjoinOpposite, mem_insert] at hp
      rcases hp with rfl | rfl | hp
      · rfl
      · rw [shiftCount_neg]
      · exact P.scores p hp z hz)
  rw [hA, hT] at hcompare
  apply (Nat.add_le_add_right (Nat.le_of_add_le_add_right hcompare) _).trans
  by_contra! hbad
  have hTscore : shiftTripleCount T.shifts B = shiftTripleCount P.shifts B + 2 * shiftCount B z := by
    rw [hTshifts, adjoin_pair_score B P.neg_mem P.zero_mem hz]
  have h17 := Eighteen.seventeen_prefix_bound P.shifts B P.card_eq hn hB
  have hinc := increment (B.card : ZMod 27)
  have heven := deficit_even (B.card : ZMod 27)
  have hpar := T.parity
  -- The score deficit and the target deficit are even, so strict inequality
  -- saves at least two units before dividing the last pair's deficit by two.
  have hzcap : B.card - shiftCount B z + 1 ≤ min (cyclicDistance (B.card : ZMod 27)) 9 := by
    have := shiftCount_le_card B z
    omega
  have tail_case {j : ℕ} (Q : GreedyPrefix B j) (p : Ambient n)
      (hj : 3 ≤ j) (hj8 : j ≤ 8) (hQP : Q.shifts ⊆ P.shifts)
      (hRank : Module.finrank F (Eighteen.shiftSpan Q.shifts) = 3)
      (hp : p ∉ Eighteen.shiftSpan Q.shifts) (hpQ : p ∉ Q.shifts)
      (hpmax : ∀ d ∉ Q.shifts, shiftCount B d ≤ shiftCount B p) : False := by
    let s := Q.shifts.card
    have hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 := by
      have hc : s = 2 * j + 1 := Q.card_eq
      omega
    have hzQ : z ∉ Q.shifts := fun h => hz (hQP h)
    have hq := (Nat.add_le_add_right (Nat.sub_le_sub_left (hpmax z hzQ) B.card) 1).trans hzcap
    have htail := score_add_tail_bound T.shifts Q.shifts B p (hQP.trans hPT) hpmax
    rw [hT] at htail
    have hstrict : s * B.card - shiftTripleCount Q.shifts B +
        (19 - s) * (B.card - shiftCount B p) < nineteenDeficit (B.card : ZMod 27) := by
      have hs19 : s ≤ 19 := (card_le_card (hQP.trans hPT)).trans_eq hT
      have hmul : s * B.card + (19 - s) * B.card = 19 * B.card := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hs19]
      have hsB : shiftTripleCount Q.shifts B ≤ s * B.card := score_le_mul_card Q.shifts B
      have hpB := Nat.mul_le_mul_left (19 - s) (shiftCount_le_card B p)
      change shiftTripleCount T.shifts B ≤ shiftTripleCount Q.shifts B +
        (19 - s) * shiftCount B p at htail
      rw [Nat.mul_sub_left_distrib]
      clear * - hmul hsB hpB htail hbad
      omega
    exact transverse Q.shifts B hs Q.neg_mem Q.zero_mem p hRank hp
      (fun d hd => Q.scores d hd p hpQ) hq hstrict
  by_cases hLarge : 3 < Module.finrank F (Eighteen.shiftSpan P.shifts)
  · obtain ⟨j, Q, p, hj, hj8, hQP, hRank, hp, hpQ, hpmax⟩ := hCross hLarge
    exact tail_case Q p hj hj8.le hQP hRank hp hpQ hpmax
  · have hRank : Module.finrank F (Eighteen.shiftSpan P.shifts) = 3 := by
      have := Eighteen.span_rank_ge_three P.shifts (by rw [P.card_eq]; decide)
      omega
    by_cases hzSpan : z ∈ Eighteen.shiftSpan P.shifts
    · obtain ⟨u, v, w, _, _, _, hLI, hspan⟩ := Eighteen.basis_of_span_rank_three P.shifts hRank
      have hInside : ∀ p ∈ T.shifts, p ∈ Submodule.span F (Set.range ![u, v, w]) := by
        intro p hp
        rw [hspan]
        rw [hTshifts] at hp
        exact adjoin_subset_submodule _ (fun d hd => Submodule.subset_span hd) hzSpan p hp
      exact (not_lt_of_ge (cube_span_upper T.shifts B hT u v w hLI hInside
        nineteenDeficit (by decide) subadditive cube_upper)) hbad
    · exact tail_case P z (by decide) le_rfl (Subset.refl _) hRank hzSpan hz hzmax

end Nineteen

/-- Exact ordered additive-triple maximum for nineteen shifts at every residue modulo 27. -/
theorem result_nineteen {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 19 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (19 * (t - t % 27) + (t % 27) ^ 2 -
        8 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27))) := by
  rw [← Nineteen.formula]
  constructor
  · obtain ⟨A, B, hA, hB, hscore⟩ := Nineteen.attainment hn ht
    exact ⟨A, B, hA, hB, hscore⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := Nineteen.upper A B hA hn (hB ▸ ht)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
