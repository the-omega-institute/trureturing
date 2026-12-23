/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/TransverseProfiles
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/TransverseProfiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree; instance=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/TransverseProfiles.aggregateCheck
   digest: Rank-three bound and certified horizontal profiles for a strict twenty-three-shift violation. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.PairInterpolation

/-! Rank-three bound and certified horizontal profiles for a strict twenty-three-shift violation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree

open Finset
open scoped BigOperators

theorem cube_upper (s : ℕ) (hs : s = 21 ∨ s = 23) (D C : Finset Cube) (hD : D.card = s) :
    shiftTripleCount D C + deficit s (C.card : ZMod 27) ≤ s * C.card := by
  rcases hs with rfl | rfl
  · exact TwentyOne.cube_upper D C hD
  · have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
    have hOcc (m : Fin 28) : m.val ^ 2 + deficit 23 (m.val : ZMod 27) =
        23 * m.val + (27 - 23) * omittedMin m.val := by
      decide +kernel +revert
    specialize hOcc ⟨C.card, hC⟩
    dsimp only at hOcc
    have h := cube_omitted_upper D C
    rw [hD] at h
    omega

/-- The complete upper bound holds whenever the chosen shifts span at most three dimensions. -/
private theorem upper_rank_three {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 23)
    (hrank : Module.finrank F (Eighteen.shiftSpan A) ≤ 3) :
    shiftTripleCount A B ≤ proposed 23 B.card := by
  have hge := Eighteen.span_rank_ge_three A (by omega)
  obtain ⟨u, v, w, _, _, _, hLI, hspan⟩ := Eighteen.basis_of_span_rank_three A (by omega)
  have h := cube_span_upper A B hA u v w hLI
    (fun d hd => hspan.symm ▸ Submodule.subset_span hd) (deficit 23) (by decide)
    (by decide +kernel) (cube_upper 23 (Or.inr rfl))
  have hbal := proposed_balance 23 B.card (by decide)
  omega

private theorem cyclicDistance_neg : ∀ r : ZMod 27, cyclicDistance (-r) = cyclicDistance r := by
  decide +kernel

def PrefixSize (s : ℕ) : Prop :=
  s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 ∨ s = 19 ∨ s = 21

def Fits (s : ℕ) (r : ZMod 27) (q f H : ℕ) : Prop :=
  q + 1 ≤ min (cyclicDistance r) 9 ∧ f ≤ q ∧
    H ≤ (s - 1) * q ∧ H + (23 - s) * q + 2 ≤ deficit 23 r

instance (s : ℕ) (r : ZMod 27) (q f H : ℕ) : Decidable (Fits s r q f H) := by
  unfold Fits
  infer_instance

def localHorizontal (s q : ℕ) (a b c : Fin 28) : ℕ :=
  if s = 21 then
    deficit 21 a.val + deficit 21 b.val + deficit 21 c.val
  else if s = 19 then
    Twenty.lastLocal a b c
  else
    EighteenCertificate.tripleHorizontal s q a b c

/-- A counterexample can be taken with smaller residue and with greedy opposite pairs. -/
private theorem smaller_counterexample {n : ℕ} (A B : Finset (Ambient n)) (hn : 4 ≤ n)
    (ht : B.card < 3 ^ n) (hA : A.card = 23)
    (hbad : proposed 23 B.card < shiftTripleCount A B) :
    ∃ C : Finset (Ambient n), C.card < 3 ^ n ∧ (C.card : ZMod 27).val ≤ 13 ∧
      cyclicDistance (C.card : ZMod 27) = cyclicDistance (B.card : ZMod 27) ∧
      ∃ P : GreedyPrefix C 11, proposed 23 C.card < shiftTripleCount P.shifts C ∧
        (3 < Module.finrank F (Eighteen.shiftSpan P.shifts) →
          ∃ (j : ℕ) (Q : GreedyPrefix C j) (z : Ambient n),
            3 ≤ j ∧ j < 11 ∧ Q.shifts ⊆ P.shifts ∧
            Module.finrank F (Eighteen.shiftSpan Q.shifts) = 3 ∧
            z ∉ Eighteen.shiftSpan Q.shifts ∧ z ∉ Q.shifts ∧
            ∀ d ∉ Q.shifts, shiftCount C d ≤ shiftCount C z) := by
  classical
  obtain ⟨C, hc, hm, hdist, hbadC⟩ :
      ∃ C : Finset (Ambient n), C.card < 3 ^ n ∧ (C.card : ZMod 27).val ≤ 13 ∧
      cyclicDistance (C.card : ZMod 27) = cyclicDistance (B.card : ZMod 27) ∧
        proposed 23 C.card < shiftTripleCount A C := by
    by_cases hsmall : (B.card : ZMod 27).val ≤ 13
    · exact ⟨B, ht, hsmall, rfl, hbad⟩
    have hfull : Fintype.card (Ambient n) = 3 ^ n := by simp [Ambient, ZMod.card]
    have hBpos : 0 < B.card := by
      by_contra! h
      have hz : B.card = 0 := by omega
      rw [hz] at hsmall
      exact hsmall (by decide)
    have hBc : Bᶜ.card < 3 ^ n := by rw [card_compl, hfull]; omega
    have hpow : ((3 ^ n : ℕ) : ZMod 27) = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
      rw [pow_add, Nat.cast_mul, show (((3 ^ 3 : ℕ) : ZMod 27)) = 0 by decide, zero_mul]
    have hmod : (Bᶜ.card : ZMod 27) = -(B.card : ZMod 27) := by
      rw [card_compl, hfull, Nat.cast_sub ht.le, hpow, zero_sub]
    have hm : (Bᶜ.card : ZMod 27).val ≤ 13 := by
      rw [hmod]
      exact (by decide +kernel : ∀ r : ZMod 27, ¬ r.val ≤ 13 → (-r).val ≤ 13) _ hsmall
    have hloss : 23 * Bᶜ.card - shiftTripleCount A Bᶜ = 23 * B.card - shiftTripleCount A B := by
      rw [← hA, ← Twenty.sum_losses_eq, ← Twenty.sum_losses_eq]
      exact sum_congr rfl fun d _ => Twenty.loss_compl_general B d
    have hbal := proposed_balance 23 B.card (by decide)
    have hbal' := proposed_balance 23 Bᶜ.card (by decide)
    rw [hmod, (residue_comparison (B.card : ZMod 27)).2.2.2.2.2] at hbal'
    have hle := score_le_mul_card A B
    have hle' := score_le_mul_card A Bᶜ
    rw [hA] at hle hle'
    exact ⟨Bᶜ, hBc, hm, by rw [hmod, cyclicDistance_neg], by omega⟩
  have hroom : 23 < 3 ^ n := (by decide : 23 < 3 ^ 4).trans_le
    (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨P, _, hCross⟩ := Eighteen.greedy_prefix_with_rank C 11 hroom.le
  have hP : P.shifts.card = 23 := P.card_eq
  have hfull : (univ : Finset (Ambient n)).card = 3 ^ n := by simp [Ambient, ZMod.card]
  obtain ⟨u, _, hu, humax⟩ := choose_shift univ C P.shifts (by rwa [hP, hfull])
  have hcompare := shiftTripleCount_le_of_threshold A P.shifts C (shiftCount C u)
    (fun p _ hp => humax p (mem_univ _) hp) (fun p hp => P.scores p hp u hu)
  rw [hA, hP] at hcompare
  exact ⟨C, hc, hm, hdist, P, by omega, hCross⟩

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree
open Finset
open scoped BigOperators
theorem transverse_reduction23 {n : ℕ}
    (A B : Finset (Ambient n)) (hn : 4 ≤ n) (ht : B.card < 3 ^ n) (hA : A.card = 23)
    (hbad : proposed 23 B.card < shiftTripleCount A B)
    (finish : ∀ (C : Finset (Ambient n)) (P : GreedyPrefix C 11)
      {j : ℕ} (Q : GreedyPrefix C j) (z : Ambient n)
      (W : Submodule F (Ambient n)) [Fintype W] (e : Ambient n ≃+ (Cube × F) × W)
      (D : Finset Cube),
      Q.shifts ⊆ P.shifts →
      (cubeHorizontal D).map (liftProductShift e) = Q.shifts →
      D.card = Q.shifts.card → 0 ∈ D → cubeFirst ∈ D → cubeSecond ∈ D → cubeThird ∈ D →
      e z = ((0, 1), 0) →
      (∀ d ∈ Q.shifts, shiftCount C z ≤ shiftCount C d) →
      let a := fun i => Eighteen.sliceOccupancy (productFiber e C i) 0
      let b := fun i => Eighteen.sliceOccupancy (productFiber e C i) 1
      let c := fun i => Eighteen.sliceOccupancy (productFiber e C i) 2
      let s := Q.shifts.card
      let r := (C.card : ZMod 27)
      let q := C.card - shiftCount C z
      let f := ∑ i : W, spread (a i).val (b i).val (c i).val
      let H := s * C.card - shiftTripleCount Q.shifts C
      PrefixSize s → r.val ≤ 13 →
      cyclicDistance r = cyclicDistance (B.card : ZMod 27) →
      (∑ i : W, SeventeenCertificate.tripleResidue (a i) (b i) (c i)) = r →
      (∑ i : W, localHorizontal s q (a i) (b i) (c i)) ≤ H →
      Fits s r q f H →
      (∀ d ∈ P.shifts, C.card - shiftCount C d + 1 ≤ min (cyclicDistance r) 9) →
      (∀ d ∉ Q.shifts, shiftCount C d ≤ shiftCount C z) →
      23 * C.card + 2 ≤ shiftTripleCount P.shifts C + deficit 23 r → False) : False := by
  classical
  obtain ⟨C, hc, hm, hdist, P, hbadP, hCross⟩ := smaller_counterexample A B hn ht hA hbad
  have hP : P.shifts.card = 23 := P.card_eq
  have hLarge : 3 < Module.finrank F (Eighteen.shiftSpan P.shifts) := by
    by_contra! h
    exact (not_lt_of_ge (upper_rank_three P.shifts C hP h)) hbadP
  obtain ⟨j, Q, z, hj, hj11, hQP, hRank, hz, hzQ, hzmax⟩ := hCross hLarge
  let s := Q.shifts.card
  let r : ZMod 27 := C.card
  let q := C.card - shiftCount C z
  let H := s * C.card - shiftTripleCount Q.shifts C
  have hcd : s = 2 * j + 1 := Q.card_eq
  have hs : PrefixSize s := by unfold PrefixSize; omega
  obtain ⟨hmargin, hcap⟩ := directional_cap P hn hc hbadP
  change 23 * C.card + 2 ≤ shiftTripleCount P.shifts C + deficit 23 r at hmargin
  have hinc := (residue_comparison r).2.2.2.1
  have hcap' (d : Ambient n) (hd : d ∈ P.shifts) :
      C.card - shiftCount C d + 1 ≤ min (cyclicDistance r) 9 := by
    rw [← hinc]
    exact hcap d hd
  have hq : q + 1 ≤ min (cyclicDistance r) 9 := by
    have hex : (P.shifts \ Q.shifts).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset hQP, hP]
      omega
    obtain ⟨d, hd⟩ := hex
    obtain ⟨hdP, hdQ⟩ := mem_sdiff.mp hd
    exact (Nat.add_le_add_right (Nat.sub_le_sub_left (hzmax d hdQ) C.card) 1).trans (hcap' d hdP)
  have hq8 : q ≤ 8 := by omega
  have hInside (p : Ambient n) (hp : p ∈ Q.shifts) : shiftCount C z ≤ shiftCount C p :=
    Q.scores p hp z hzQ
  have hH : H ≤ (s - 1) * q :=
    horizontal_cap Q.shifts C Q.zero_mem q (fun p hp => Nat.sub_le_sub_left (hInside p hp) _)
  have hstrict : H + (23 - s) * q + 2 ≤ deficit 23 r := by
    have htail := score_add_tail_bound P.shifts Q.shifts C z hQP hzmax
    rw [hP] at htail
    change _ ≤ _ + (23 - s) * shiftCount C z at htail
    have hsC : shiftTripleCount Q.shifts C ≤ s * C.card := score_le_mul_card _ _
    have hzC := Nat.mul_le_mul_left (23 - s) (shiftCount_le_card C z)
    have hmul : 23 * C.card = s * C.card + (23 - s) * C.card := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    dsimp only [H, q]
    rw [Nat.mul_sub_left_distrib]
    omega
  obtain ⟨u, v, w, hu, hv, hw, hLI, hspan⟩ := Eighteen.basis_of_span_rank_three Q.shifts hRank
  refine Twenty.with_full_transverse_coordinates_and_direction Q.shifts C Q.neg_mem Q.zero_mem
    u v w z hu hv hw hLI (fun p hp => hspan.symm ▸ Submodule.subset_span hp)
    (hspan.symm ▸ hz) hInside ?_
  intro W _ e D hmap hD hDz hDn hFirst hSecond hThird ez V a b c hdir hr hSpread hSum
  refine finish C P Q z W e D hQP hmap hD hDz hFirst hSecond hThird ez hInside hs hm hdist hr ?_ ⟨hq, hSpread, hH, hstrict⟩ hcap' hzmax hmargin
  change _ ≤ s * C.card - _
  rw [← hSum]
  apply sum_le_sum
  intro i _
  change localHorizontal s q (a i) (b i) (c i) ≤
    s * (V i).card - shiftTripleCount (cubeHorizontal D) (V i)
  by_cases h21 : s = 21
  · have h0 := cube_upper 21 (Or.inl rfl) D (slice (V i) 0) (hD.trans h21)
    have h1 := cube_upper 21 (Or.inl rfl) D (slice (V i) 1) (hD.trans h21)
    have h2 := cube_upper 21 (Or.inl rfl) D (slice (V i) 2) (hD.trans h21)
    rw [h21, localHorizontal, ite_eq_left rfl]
    simp only [a, b, c, Eighteen.sliceOccupancy, cubeHorizontal, shiftTripleCount_liftProductShift,
      ternary_sum, card_eq_sum_cube_slices (V i), Nat.mul_add]
    change _ ≤ 21 * (slice (V i) 0).card + 21 * (slice (V i) 1).card +
      21 * (slice (V i) 2).card - (shiftTripleCount D (slice (V i) 0) +
        shiftTripleCount D (slice (V i) 1) + shiftTripleCount D (slice (V i) 2))
    omega
  by_cases h19 : s = 19
  · change Q.shifts.card = 19 at h19
    have hlocal := Twenty.last_fiber D (V i) (hD.trans h19)
    change Twenty.lastLocal (a i) (b i) (c i) ≤ 19 * (V i).card - _ at hlocal
    simpa only [show s = 19 from h19, localHorizontal, ite_eq_right (by decide : (19 : ℕ) ≠ 21), ite_true, ite_eq_left rfl] using hlocal
  have hs' : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 := by
    unfold PrefixSize at hs
    omega
  have hSeven (h : s = 7) : D = cubeSevenShifts :=
    (Finset.eq_of_subset_of_card_le
      (cubeSeven_subset D hDz hDn hFirst hSecond hThird) (by rw [hD]; change s ≤ _; rw [h]; decide)).symm
  rw [localHorizontal, ite_eq_right h21, ite_eq_right h19]
  exact Eighteen.horizontal_fiber s q hs' D (V i) hD hDz hDn
    (Eighteen.span_eq_top_of_axes D hFirst hSecond hThird) hSeven hq8 (hdir i)


end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree

open Finset
open scoped BigOperators
open SeventeenCertificate (tripleResidue)
open EighteenCertificate (Profile M selectProfile profile_of_shiftCount M_sum_le)

/-- Prefix size, smaller residue, transverse loss, exact spread, horizontal lower bound. -/
def profileRows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(7,5,4,2,24), (7,5,4,3,22), (7,5,4,4,22), (7,7,5,2,30),
   (7,7,5,4,28), (7,7,5,5,28), (7,8,5,5,30), (7,10,6,5,36),
   (7,10,6,6,34), (7,11,6,6,36), (7,12,6,6,36),
   (9,5,4,3,32), (9,5,4,4,30), (9,7,5,4,40), (9,7,5,5,38),
   (9,8,5,5,40), (9,9,6,6,40), (9,10,6,5,48), (9,10,6,6,46),
   (9,11,6,6,48), (9,12,6,6,48), (9,13,7,7,46),
   (11,5,4,4,38), (11,6,5,5,40), (11,7,5,4,50), (11,7,5,5,48),
   (11,8,5,5,50), (11,9,6,6,48), (11,10,6,5,60), (11,10,6,6,56),
   (11,10,7,7,44), (11,11,6,6,60), (11,11,7,7,52), (11,11,8,8,40),
   (11,12,6,6,60), (11,12,7,7,58), (11,12,8,8,46), (11,13,7,7,54),
   (13,5,4,4,48)]

/-- The 21-prefix potential from the probe, indexed by exact spread and residue. -/
private def lastRows : Array (Array ℕ) :=
#[
  #[0, 1000, 1000, 60, 1000, 1000, 114, 1000, 1000, 162, 1000, 1000, 204, 1000, 1000, 204, 1000, 1000, 162, 1000, 1000, 114, 1000, 1000, 60, 1000, 1000],
  #[1000, 20, 40, 1000, 78, 96, 1000, 130, 146, 1000, 176, 190, 1000, 216, 216, 1000, 190, 176, 1000, 146, 130, 1000, 96, 78, 1000, 40, 20],
  #[40, 60, 38, 58, 76, 94, 112, 128, 144, 160, 174, 188, 202, 214, 214, 202, 188, 174, 160, 144, 128, 112, 94, 76, 58, 38, 60],
  #[78, 58, 78, 54, 74, 92, 108, 126, 142, 156, 172, 186, 198, 212, 212, 198, 186, 172, 156, 142, 126, 108, 92, 74, 54, 78, 58],
  #[76, 94, 74, 94, 68, 88, 106, 120, 136, 154, 166, 180, 196, 206, 206, 196, 180, 166, 154, 136, 120, 106, 88, 68, 94, 74, 94],
  #[112, 92, 108, 88, 108, 80, 100, 118, 130, 148, 160, 174, 190, 200, 200, 190, 174, 160, 148, 130, 118, 100, 80, 108, 88, 108, 92],
  #[108, 126, 106, 120, 100, 120, 90, 110, 128, 138, 156, 170, 180, 196, 196, 180, 170, 156, 138, 128, 110, 90, 120, 100, 120, 106, 126],
  #[142, 122, 138, 118, 130, 110, 130, 98, 118, 136, 144, 162, 178, 184, 184, 178, 162, 144, 136, 118, 98, 130, 110, 130, 118, 138, 122],
  #[136, 154, 134, 148, 128, 138, 118, 138, 104, 124, 142, 148, 166, 182, 182, 166, 148, 142, 124, 104, 138, 118, 138, 128, 148, 134, 154]
]

private def last (r : ZMod 27) (f : ℕ) : ℕ :=
  (lastRows.getD f #[]).getD r.val 1000

private def lastLocal (a b c : Fin 28) : ℕ :=
  deficit 21 a.val + deficit 21 b.val + deficit 21 c.val

private theorem all_range {n : ℕ} {p : ℕ → Bool}
    (check : (List.range n).all p = true) (i : ℕ) (hi : i < n) : p i = true :=
  List.all_eq_true.mp check i (List.mem_range.mpr hi)

private def localCheck (a b c : ℕ) : Bool :=
  decide (spread a b c ≤ 8 →
    last ((a + b + c : ℕ) : ZMod 27) (spread a b c) ≤
      deficit 21 a + deficit 21 b + deficit 21 c)

private theorem local_checked :
    ((List.range 28).all fun a => (List.range 28).all fun b =>
      (List.range 28).all (localCheck a b)) = true := by
  decide +kernel

private theorem last_le_local (a b c : Fin 28) (hf : spread a.val b.val c.val ≤ 8) :
    last (tripleResidue a b c) (spread a.val b.val c.val) ≤ lastLocal a b c := by
  have h := all_range (all_range (all_range local_checked _ a.isLt) _ b.isLt) _ c.isLt
  exact of_decide_eq_true h hf

private def addCheck (f g a b : ℕ) : Bool :=
  decide (f + g ≤ 8 →
    last ((a : ZMod 27) + (b : ZMod 27)) (f + g) ≤ last a f + last b g)

private theorem add_checked :
    ((List.range 9).all fun f => (List.range 9).all fun g =>
      (List.range 27).all fun a => (List.range 27).all (addCheck f g a)) = true := by
  decide +kernel

private theorem last_add (r t : ZMod 27) (f g : ℕ) (hfg : f + g ≤ 8) :
    last (r + t) (f + g) ≤ last r f + last t g := by
  have h := all_range (all_range (all_range (all_range add_checked f (by omega))
    g (by omega)) r.val r.val_lt) t.val t.val_lt
  have hle := of_decide_eq_true h hfg
  simpa only [ZMod.natCast_zmod_val] using hle

private theorem last_sum {ι : Type*} (I : Finset ι) (a b c : ι → Fin 28)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ 8) :
    last (∑ i ∈ I, tripleResidue (a i) (b i) (c i))
      (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤
      ∑ i ∈ I, lastLocal (a i) (b i) (c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; decide
  | @insert i I hi ih =>
    simp only [sum_insert hi] at hf ⊢
    exact (last_add _ _ _ _ hf).trans (Nat.add_le_add (last_le_local _ _ _ (by omega)) (ih (by omega)))

private def aggregateCheck (p : Profile) (r : ZMod 27) (q f : ℕ) : Bool :=
  decide ((r.val ≤ 13 ∧ selectProfile p.shiftCount q = p ∧
    Fits p.shiftCount r q f (M p r f)) →
      (p.shiftCount, r.val, q, f, M p r f) ∈ profileRows)

private theorem aggregate_checked (p : Profile) :
    ((List.range 27).all fun r => (List.range 9).all fun q =>
      (List.range 9).all (aggregateCheck p (r : ZMod 27) q)) = true := by
  cases p <;> decide +kernel

private def lastCheck (r : ZMod 27) (q f : ℕ) : Bool :=
  decide (r.val ≤ 13 → ¬ Fits 19 r q f (Twenty.last r f) ∧ ¬ Fits 21 r q f (last r f))

private theorem last_checked :
    ((List.range 27).all fun r => (List.range 9).all fun q =>
      (List.range 9).all (lastCheck (r : ZMod 27) q)) = true := by
  decide +kernel

/-- The checked potentials restrict every joint score and spread witness to 39 rows. -/
theorem aggregate_profiles {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (s q H : ℕ) (r : ZMod 27)
    (hs : PrefixSize s) (hm : r.val ≤ 13)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, localHorizontal s q (a i) (b i) (c i)) ≤ H)
    (hfit : Fits s r q (∑ i ∈ I, spread (a i).val (b i).val (c i).val) H) :
    ∃ low ≤ H, (s, r.val, q, ∑ i ∈ I, spread (a i).val (b i).val (c i).val, low) ∈ profileRows := by
  let f := ∑ i ∈ I, spread (a i).val (b i).val (c i).val
  have hq := hfit.1
  have hfg : f ≤ q := hfit.2.1
  have hq8 : q < 9 := by omega
  have hf8 : f < 9 := by omega
  have lower (v : ℕ) (hv : v ≤ H) : Fits s r q f v :=
    ⟨hq, hfg, hv.trans hfit.2.2.1,
      (Nat.add_le_add_right (Nat.add_le_add_right hv _) _).trans hfit.2.2.2⟩
  have hLast := all_range (all_range (all_range last_checked r.val r.val_lt) q hq8) f hf8
  simp only [lastCheck, ZMod.natCast_zmod_val, decide_eq_true_eq] at hLast
  by_cases h21 : s = 21
  · subst s
    have hsum := last_sum I a b c (by change f ≤ 8; omega)
    rw [hr] at hsum
    change (∑ i ∈ I, lastLocal (a i) (b i) (c i)) ≤ H at hh
    exact ((hLast hm).2 (lower _ (hsum.trans hh))).elim
  by_cases h19 : s = 19
  · subst s
    have hsum := Twenty.last_sum I a b c (by change f ≤ 8; omega)
    rw [hr] at hsum
    change (∑ i ∈ I, Twenty.lastLocal (a i) (b i) (c i)) ≤ H at hh
    exact ((hLast hm).1 (lower _ (hsum.trans hh))).elim
  have hs' : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 := by
    unfold PrefixSize at hs
    omega
  obtain ⟨p, hps, hp, hlocal⟩ := profile_of_shiftCount s q hs'
  have hsum := M_sum_le I a b c p (by change f ≤ 8; omega)
  simp only [hr, hlocal] at hsum
  simp only [localHorizontal, ite_eq_right h21, ite_eq_right h19] at hh
  have hlow : M p r f ≤ H := hsum.trans hh
  have hrow := all_range (all_range (all_range (aggregate_checked p) r.val r.val_lt) q hq8) f hf8
  simp only [aggregateCheck, ZMod.natCast_zmod_val, decide_eq_true_eq, hps] at hrow
  exact ⟨_, hlow, hrow ⟨hm, hp, lower _ hlow⟩⟩


/-- A strict 23-shift counterexample has actual fibers in one of the 39 checked rows. -/
theorem counterexample_profiles {n : ℕ}
    (A B : Finset (Ambient n)) (hn : 4 ≤ n) (ht : B.card < 3 ^ n) (hA : A.card = 23)
    (hbad : proposed 23 B.card < shiftTripleCount A B)
    (finish : ∀ (C : Finset (Ambient n)) (P : GreedyPrefix C 11)
      {j : ℕ} (Q : GreedyPrefix C j) (z : Ambient n)
      (W : Submodule F (Ambient n)) [Fintype W] (e : Ambient n ≃+ (Cube × F) × W)
      (D : Finset Cube),
      Q.shifts ⊆ P.shifts →
      (cubeHorizontal D).map (liftProductShift e) = Q.shifts →
      let a := fun i => Eighteen.sliceOccupancy (productFiber e C i) 0
      let b := fun i => Eighteen.sliceOccupancy (productFiber e C i) 1
      let c := fun i => Eighteen.sliceOccupancy (productFiber e C i) 2
      let s := Q.shifts.card
      let r := (C.card : ZMod 27)
      let q := C.card - shiftCount C z
      let f := ∑ i : W, spread (a i).val (b i).val (c i).val
      let H := s * C.card - shiftTripleCount Q.shifts C
      cyclicDistance r = cyclicDistance (B.card : ZMod 27) →
      (∑ i : W, tripleResidue (a i) (b i) (c i)) = r →
      (∑ i : W, localHorizontal s q (a i) (b i) (c i)) ≤ H →
      Fits s r q f H →
      (∀ d ∈ P.shifts, C.card - shiftCount C d + 1 ≤ min (cyclicDistance r) 9) →
      (∀ d ∉ Q.shifts, shiftCount C d ≤ shiftCount C z) →
      23 * C.card + 2 ≤ shiftTripleCount P.shifts C + deficit 23 r →
      ∀ low ≤ H, (s, r.val, q, f, low) ∈ profileRows → False) : False := by
  apply transverse_reduction23 A B hn ht hA hbad
  intro C P j Q z W _ e D hQP hmap _ _ _ _ _ _ _ a b c s r q f H hs hm hdist hr hh hfit hcap hout hmargin
  obtain ⟨low, hlow, hrow⟩ := aggregate_profiles univ a b c s q H r hs hm hr hh hfit
  exact finish C P Q z W e D hQP hmap hdist hr hh hfit hcap hout hmargin low hlow hrow

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree
