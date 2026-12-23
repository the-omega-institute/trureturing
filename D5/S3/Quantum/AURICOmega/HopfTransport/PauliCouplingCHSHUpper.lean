/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSHUpper
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCHSHUpper
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: Fixed Pauli marginals determine an attained maximum spin CHSH score. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH
import Mathlib.Topology.Order.Compact

/-!
The Bell character tetrahedron and the three compatibility cuts project to an
axis-aligned rectangle clipped by two diagonal strips. An optimal squared
radius lies on one of the rectangle edges. Each of the three projections
therefore needs only four edge scores.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSHUpper

namespace UpperPhysicalBridge

open Convexity
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequalCuts
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH.CharacterClip

abbrev Law := StdSimplex ℝ (Fin 4)

/-- Lower endpoint of the binary XOR compatibility interval in character coordinates. -/
private def cutLower (P R : Law) (k : Fin 3) : ℝ :=
  |characterExpectation P.weights k + characterExpectation R.weights k| - 1

/-- Upper endpoint of the binary XOR compatibility interval in character coordinates. -/
private def cutUpper (P R : Law) (k : Fin 3) : ℝ :=
  1 - |characterExpectation P.weights k - characterExpectation R.weights k|

/-- Convert the frozen four-label coupling criterion to character intervals for a given XOR law. -/
private theorem exists_coupling_iff_character_intervals (P R Q : Law) :
    (∃ m, HasMarginals P.weights R.weights m ∧ ∀ k, xorWeight m k = Q.weights k) ↔
      ∀ k : Fin 3, cutLower P R k ≤ characterExpectation Q.weights k ∧
        characterExpectation Q.weights k ≤ cutUpper P R k := by
  rw [exists_coupling_iff_cuts]
  constructor
  · intro h k
    have hk := h k.succ (Fin.succ_ne_zero k)
    dsimp at hk
    rw [outside_as_character, outside_as_character, outside_as_character] at hk
    exact (interval_cut_iff _ _ _).mp hk
  · intro h k hk
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, j.succ = k := ⟨k.pred hk, Fin.succ_pred k hk⟩
    dsimp
    rw [outside_as_character, outside_as_character, outside_as_character]
    exact (interval_cut_iff _ _ _).mpr (h j)

/-- A character vector is realized by one joint table exactly when it lies in the
character tetrahedron and in each of the three sharp coordinate intervals. -/
private theorem exists_coupling_iff_character_coordinates (P R : Law) (z : Fin 3 → ℝ) :
    (∃ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧ ∀ k, xorWeight m k = Q.weights k) ∧
      characterExpectation Q.weights = z) ↔
    EvenTet (z 0) (z 1) (z 2) ∧ ∀ k : Fin 3, cutLower P R k ≤ z k ∧ z k ≤ cutUpper P R k := by
  constructor
  · rintro ⟨Q, hcoupling, rfl⟩
    exact ⟨expectations_even Q,
      (exists_coupling_iff_character_intervals P R Q).mp hcoupling⟩
  · rintro ⟨htet, hintervals⟩
    have hrecovered : characterExpectation (inverseLaw htet).weights = z := by
      funext k
      refine (inverse_expectations htet k).trans ?_
      fin_cases k <;> rfl
    refine ⟨inverseLaw htet, (exists_coupling_iff_character_intervals P R _).mpr ?_, hrecovered⟩
    rw [hrecovered]
    exact hintervals

end UpperPhysicalBridge

open Set UpperPhysicalBridge
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSH.CharacterClip
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal

private def pairs (l u m v s d : ℝ) : Set (ℝ × ℝ) :=
  {p | l ≤ p.1 ∧ p.1 ≤ u ∧ m ≤ p.2 ∧ p.2 ≤ v ∧
    |p.1 + p.2| ≤ s ∧ |p.1 - p.2| ≤ d}

private def radiusSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

private theorem pairs_compact (l u m v s d : ℝ) : IsCompact (pairs l u m v s d) := by
  rw [show pairs l u m v s d = (Icc l u ×ˢ Icc m v) ∩
      {p : ℝ × ℝ | |p.1 + p.2| ≤ s ∧ |p.1 - p.2| ≤ d} by
    ext p
    simp only [pairs, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc]
    tauto]
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  have hSum : Continuous (fun p : ℝ × ℝ => |p.1 + p.2|) := by fun_prop
  have hDiff : Continuous (fun p : ℝ × ℝ => |p.1 - p.2|) := by fun_prop
  exact (isClosed_le hSum continuous_const).inter (isClosed_le hDiff continuous_const)

private theorem square_between {x l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    x ^ 2 ≤ max (l ^ 2) (u ^ 2) := by
  rcases le_or_gt 0 x with hp | hn
  · exact (sq_le_sq.mpr (by rw [abs_of_nonneg hp, abs_of_nonneg (hp.trans hu)]; exact hu)).trans
      (le_max_right _ _)
  · exact (sq_le_sq.mpr (by rw [abs_of_nonpos hn.le, abs_of_nonpos (hl.trans hn.le)]; linarith)).trans
      (le_max_left _ _)

private theorem movable {a b l u m v s d : ℝ}
    (hl : l < a) (hu : a < u) (hm : m < b) (hv : b < v)
    (hs : |a + b| ≤ s) (hd : |a - b| ≤ d)
    (hSlack : |a + b| < s ∨ |a - b| < d) :
    ∃ p q, p ∈ pairs l u m v s d ∧ q ∈ pairs l u m v s d ∧
      2 * radiusSq (a,b) < radiusSq p + radiusSq q := by
  have extend (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
      (hpos : 0 < x ^ 2 + y ^ 2)
      (hS : x + y = 0 ∨ |a+b| < s)
      (hD : x - y = 0 ∨ |a-b| < d)
      (hSum : |x+y| ≤ 1) (hDiff : |x-y| ≤ 1) :
      ∃ p q, p ∈ pairs l u m v s d ∧ q ∈ pairs l u m v s d ∧
        2 * radiusSq (a,b) < radiusSq p + radiusSq q := by
    let eS := if x + y = 0 then 1 else s - |a+b|
    let eD := if x - y = 0 then 1 else d - |a-b|
    have heS : 0 < eS := by
      dsimp [eS]
      split
      · norm_num
      · rcases hS with h | h
        · contradiction
        · linarith
    have heD : 0 < eD := by
      dsimp [eD]
      split
      · norm_num
      · rcases hD with h | h
        · contradiction
        · linarith
    let e := min (min (a-l) (u-a)) (min (min (b-m) (v-b)) (min eS eD))
    have he : 0 < e := by
      dsimp only [e]
      simp only [lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, heS, heD⟩⟩
    have hea : e ≤ a-l := min_le_left _ _ |>.trans (min_le_left _ _)
    have heu : e ≤ u-a := min_le_left _ _ |>.trans (min_le_right _ _)
    have heb : e ≤ b-m := min_le_right _ _ |>.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hev : e ≤ v-b := min_le_right _ _ |>.trans ((min_le_left _ _).trans (min_le_right _ _))
    have heS' : e ≤ eS := min_le_right _ _ |>.trans ((min_le_right _ _).trans (min_le_left _ _))
    have heD' : e ≤ eD := min_le_right _ _ |>.trans ((min_le_right _ _).trans (min_le_right _ _))
    have signed (t : ℝ) (ht : |t| ≤ e) : (a+t*x,b+t*y) ∈ pairs l u m v s d := by
      have hbnd (w : ℝ) (hw : |w| ≤ 1) : |t*w| ≤ e := by
        rw [abs_mul]
        calc
          |t| * |w| ≤ |t| * 1 := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
          _ ≤ e := by simpa using ht
      have hX := abs_le.mp (hbnd x hx)
      have hY := abs_le.mp (hbnd y hy)
      change l ≤ a+t*x ∧ a+t*x ≤ u ∧ m ≤ b+t*y ∧ b+t*y ≤ v ∧
        |a+t*x+(b+t*y)| ≤ s ∧ |a+t*x-(b+t*y)| ≤ d
      refine ⟨by linarith [hX.1], by linarith [hX.2], by linarith [hY.1],
        by linarith [hY.2], ?_, ?_⟩
      · rw [show a+t*x+(b+t*y) = a+b+t*(x+y) by ring]
        by_cases h : x + y = 0
        · simpa [h] using hs
        · have hh := abs_add_le (a+b) (t*(x+y))
          have hv' : e ≤ s - |a+b| := by simpa [eS, h] using heS'
          linarith [hbnd (x+y) hSum]
      · rw [show a+t*x-(b+t*y) = a-b+t*(x-y) by ring]
        by_cases h : x - y = 0
        · simpa [h] using hd
        · have hh := abs_add_le (a-b) (t*(x-y))
          have hv' : e ≤ d - |a-b| := by simpa [eD, h] using heD'
          linarith [hbnd (x-y) hDiff]
    refine ⟨(a+e*x,b+e*y), (-e*x+a,-e*y+b),
      signed e (by simp [abs_of_nonneg he.le]), ?_, ?_⟩
    · simpa only [add_comm a, add_comm b] using
        signed (-e) (by simp [abs_of_nonneg he.le])
    · have h := mul_pos (sq_pos_of_pos he) hpos
      dsimp [radiusSq]
      nlinarith only [h]
  rcases hSlack with h | h
  · by_cases hh : |a-b| < d
    · exact extend 1 0 (by norm_num) (by norm_num) (by norm_num)
        (Or.inr h) (Or.inr hh) (by norm_num) (by norm_num)
    · exact extend (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
        (Or.inr h) (Or.inl (by ring)) (by norm_num) (by norm_num)
  · exact extend (1/2) (-1/2) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by ring)) (Or.inr h) (by norm_num) (by norm_num)

private theorem maximum_on_edge {l u m v s d : ℝ}
    (hl : -1 ≤ l) (hu : u ≤ 1) (hm : -1 ≤ m) (hv : v ≤ 1)
    (hsd : 2 ≤ s + d) (hn : (pairs l u m v s d).Nonempty) :
    ∃ p ∈ pairs l u m v s d,
      (p.1 = l ∨ p.1 = u ∨ p.2 = m ∨ p.2 = v) ∧
      ∀ q ∈ pairs l u m v s d, radiusSq q ≤ radiusSq p := by
  have hc : Continuous radiusSq := by unfold radiusSq; fun_prop
  obtain ⟨⟨a,b⟩, hp, hmax⟩ := (pairs_compact l u m v s d).exists_isMaxOn hn hc.continuousOn
  refine ⟨(a,b), hp, ?_, fun q hq => hmax hq⟩
  rcases hp with ⟨haL, haU, hbL, hbU, hs, hd⟩
  by_contra hn
  change ¬ (a = l ∨ a = u ∨ b = m ∨ b = v) at hn
  have haL' : l < a := lt_of_le_of_ne haL (fun h => hn (Or.inl h.symm))
  have haU' : a < u := lt_of_le_of_ne haU (fun h => hn (Or.inr (Or.inl h)))
  have hbL' : m < b := lt_of_le_of_ne hbL (fun h => hn (Or.inr (Or.inr (Or.inl h.symm))))
  have hbU' : b < v := lt_of_le_of_ne hbU (fun h => hn (Or.inr (Or.inr (Or.inr h))))
  change |a+b| ≤ s at hs
  change |a-b| ≤ d at hd
  have hSlack : |a+b| < s ∨ |a-b| < d := by
    by_contra hh
    have hS : |a+b| = s := le_antisymm hs (le_of_not_gt (fun h => hh (Or.inl h)))
    have hD : |a-b| = d := le_antisymm hd (le_of_not_gt (fun h => hh (Or.inr h)))
    rcases le_or_gt 0 (a+b) with hA | hA <;> rcases le_or_gt 0 (a-b) with hB | hB
    · rw [abs_of_nonneg hA] at hS
      rw [abs_of_nonneg hB] at hD
      linarith
    · rw [abs_of_nonneg hA] at hS
      rw [abs_of_nonpos hB.le] at hD
      linarith
    · rw [abs_of_nonpos hA.le] at hS
      rw [abs_of_nonneg hB] at hD
      linarith
    · rw [abs_of_nonpos hA.le] at hS
      rw [abs_of_nonpos hB.le] at hD
      linarith
  obtain ⟨p,q,hp,hq,hbetter⟩ := movable haL' haU' hbL' hbU' hs hd hSlack
  have hpmax : radiusSq p ≤ radiusSq (a,b) := hmax hp
  have hqmax : radiusSq q ≤ radiusSq (a,b) := hmax hq
  exact (not_lt_of_ge (by linarith only [hpmax, hqmax])) hbetter

private theorem slice_iff (l u m v s d a b : ℝ) :
    (a,b) ∈ pairs l u m v s d ↔
      l ≤ a ∧ a ≤ u ∧
      max m (max (-s-a) (a-d)) ≤ b ∧ b ≤ min v (min (s-a) (a+d)) := by
  change (l ≤ a ∧ a ≤ u ∧ m ≤ b ∧ b ≤ v ∧ |a+b| ≤ s ∧ |a-b| ≤ d) ↔ _
  simp only [abs_le, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h1,h2,h3,h4,⟨h5,h6⟩,⟨h7,h8⟩⟩
    exact ⟨h1,h2,⟨h3,by linarith,by linarith⟩,⟨h4,by linarith,by linarith⟩⟩
  · rintro ⟨h1,h2,⟨h3,h4,h5⟩,⟨h6,h7,h8⟩⟩
    exact ⟨h1,h2,h3,h6,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private def sliceLow (m s d e : ℝ) : ℝ := max m (max (-s-e) (e-d))

private def sliceHigh (v s d e : ℝ) : ℝ := min v (min (s-e) (e+d))

private def fixedScore (m v s d e : ℝ) : ℝ :=
    e ^ 2 + max (sliceLow m s d e ^ 2) (sliceHigh v s d e ^ 2)

private def pairUpper (l u m v s d : ℝ) : ℝ :=
    max (max (fixedScore m v s d l) (fixedScore m v s d u))
      (max (fixedScore l u s d m) (fixedScore l u s d v))

private theorem pairs_swap (l u m v s d a b : ℝ) :
    (a,b) ∈ pairs l u m v s d ↔ (b,a) ∈ pairs m v l u s d := by
  unfold pairs
  simp only [mem_ofPred_eq]
  rw [add_comm b a, abs_sub_comm b a]
  tauto

private theorem fixedScore_bound {l u m v s d a b : ℝ} (h : (a,b) ∈ pairs l u m v s d) :
    radiusSq (a,b) ≤ fixedScore m v s d a := by
  obtain ⟨_, _, hL, hU⟩ := (slice_iff l u m v s d a b).mp h
  exact add_le_add_right (square_between hL hU) _

private theorem fixedScore_attained {l u m v s d a : ℝ} (h : ∃ b, (a,b) ∈ pairs l u m v s d) :
    ∃ b, (a,b) ∈ pairs l u m v s d ∧ radiusSq (a,b) = fixedScore m v s d a := by
  obtain ⟨b,h⟩ := h
  obtain ⟨haL,haU,hbL,hbU⟩ := (slice_iff l u m v s d a b).mp h
  let lower := sliceLow m s d a
  let upper := sliceHigh v s d a
  have hEnds : lower ≤ upper := hbL.trans hbU
  rcases le_total (lower ^ 2) (upper ^ 2) with h | h
  · refine ⟨upper, (slice_iff l u m v s d a _).mpr ⟨haL,haU,hEnds,le_rfl⟩, ?_⟩
    change a ^ 2 + upper ^ 2 = a ^ 2 + max (lower ^ 2) (upper ^ 2)
    rw [max_eq_right h]
  · refine ⟨lower, (slice_iff l u m v s d a _).mpr ⟨haL,haU,le_rfl,hEnds⟩, ?_⟩
    change a ^ 2 + lower ^ 2 = a ^ 2 + max (lower ^ 2) (upper ^ 2)
    rw [max_eq_left h]

private theorem pairUpper_attained {l u m v s d : ℝ}
    (hl : -1 ≤ l) (hu : u ≤ 1) (hm : -1 ≤ m) (hv : v ≤ 1) (hsd : 2 ≤ s+d)
    (hl' : ∃ b, (l,b) ∈ pairs l u m v s d) (hu' : ∃ b, (u,b) ∈ pairs l u m v s d)
    (hm' : ∃ a, (a,m) ∈ pairs l u m v s d) (hv' : ∃ a, (a,v) ∈ pairs l u m v s d) :
    ∃ p ∈ pairs l u m v s d, radiusSq p = pairUpper l u m v s d ∧
      ∀ q ∈ pairs l u m v s d, radiusSq q ≤ pairUpper l u m v s d := by
  have hn : (pairs l u m v s d).Nonempty := by
    obtain ⟨b,hb⟩ := hl'
    exact ⟨(l,b),hb⟩
  obtain ⟨⟨a,b⟩, hab, he, hmax⟩ := maximum_on_edge hl hu hm hv hsd hn
  have hswap : (b,a) ∈ pairs m v l u s d := (pairs_swap ..).mp hab
  have hComm (x y : ℝ) : radiusSq (x,y) = radiusSq (y,x) := by simp [radiusSq, add_comm]
  have h1 : radiusSq (a,b) ≤ pairUpper l u m v s d := by
    change a = l ∨ a = u ∨ b = m ∨ b = v at he
    rcases he with h | h | h | h
    · subst a
      exact (fixedScore_bound hab).trans ((le_max_left _ _).trans (le_max_left _ _))
    · subst a
      exact (fixedScore_bound hab).trans ((le_max_right _ _).trans (le_max_left _ _))
    · subst b
      rw [hComm]
      exact (fixedScore_bound hswap).trans ((le_max_left _ _).trans (le_max_right _ _))
    · subst b
      rw [hComm]
      exact (fixedScore_bound hswap).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2 : pairUpper l u m v s d ≤ radiusSq (a,b) := by
    unfold pairUpper
    simp only [max_le_iff]
    have bound1 (e : ℝ) (he : ∃ b, (e,b) ∈ pairs l u m v s d) :
        fixedScore m v s d e ≤ radiusSq (a,b) := by
      obtain ⟨b',hb',hval⟩ := fixedScore_attained he
      exact hval ▸ hmax _ hb'
    have bound2 (e : ℝ) (he : ∃ a, (a,e) ∈ pairs l u m v s d) :
        fixedScore l u s d e ≤ radiusSq (a,b) := by
      obtain ⟨a',ha'⟩ := he
      have hw : ∃ a', (e,a') ∈ pairs m v l u s d :=
        ⟨a', (pairs_swap ..).mp ha'⟩
      obtain ⟨u',hu',hval⟩ := fixedScore_attained hw
      rw [← hval, hComm]
      exact hmax _ ((pairs_swap ..).mpr hu')
    exact ⟨⟨bound1 l hl', bound1 u hu'⟩, bound2 m hm', bound2 v hv'⟩
  exact ⟨(a,b),hab,le_antisymm h1 h2,fun q hq => (hmax q hq).trans h1⟩

private theorem tet_swap {a b c : ℝ} (h : EvenTet a b c) : EvenTet b a c := by
  rcases h with ⟨h1,h2,h3,h4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem tet_rotate {a b c : ℝ} (h : EvenTet a b c) : EvenTet c a b := by
  rcases h with ⟨h1,h2,h3,h4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem tet_abs_pair {a b c x y z : ℝ} (h : EvenTet a b c) (h' : EvenTet x y z) :
    |b+y| + |c+z| ≤ 2 + |a+x| := by
  rcases h with ⟨h1,h2,h3,h4⟩
  rcases h' with ⟨g1,g2,g3,g4⟩
  have hplus := le_abs_self (a+x)
  have hminus := neg_le_abs (a+x)
  rcases le_or_gt 0 (b+y) with hB | hB <;> rcases le_or_gt 0 (c+z) with hC | hC
  · rw [abs_of_nonneg hB, abs_of_nonneg hC]
    linarith
  · rw [abs_of_nonneg hB, abs_of_nonpos hC.le]
    linarith
  · rw [abs_of_nonpos hB.le, abs_of_nonneg hC]
    linarith
  · rw [abs_of_nonpos hB.le, abs_of_nonpos hC.le]
    linarith

private theorem abs_add_diff_sum {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x+y|+|x-y| ≤ 2 := by
  have h := clip_nearest_zero hx hy
  linarith only [h.1, h.2.1]

private theorem slice_nonempty {a b c x y z t : ℝ} (hA : EvenTet a b c) (hX : EvenTet x y z)
    (hL : |a+x| - 1 ≤ t) (hU : t ≤ 1 - |a-x|) :
    ∃ v, (t,v) ∈ pairs (|a+x|-1) (1-|a-x|) (|b+y|-1) (1-|b-y|)
      (2-|c-z|) (2-|c+z|) := by
  have hb := (tet_bounds hA).2.1
  have hy := (tet_bounds hX).2.1
  have hc := (tet_bounds hA).2.2
  have hz := (tet_bounds hX).2.2
  have hB := abs_add_diff_sum hb hy
  have hC := abs_add_diff_sum hc hz
  have hCplus := abs_nonneg (c+z)
  have hCminus := abs_nonneg (c-z)
  have ht0 : -1 ≤ t := by linarith [abs_nonneg (a+x)]
  have ht1 : t ≤ 1 := by linarith [abs_nonneg (a-x)]
  have h₁ := tet_abs_pair hA hX
  have h₂ := tet_abs_pair hA (show EvenTet x (-y) (-z) from (evenTet_signed false true x y z).2 hX)
  have h₃ := tet_abs_pair hA (show EvenTet (-x) y (-z) from (evenTet_signed true false x y z).2 hX)
  have h₄ := tet_abs_pair hA (show EvenTet (-x) (-y) z from (evenTet_signed true true x y z).2 hX)
  simp only [← sub_eq_add_neg] at h₂ h₃ h₄
  refine ⟨sliceLow (|b+y|-1) (2-|c-z|) (2-|c+z|) t,
    (slice_iff ..).mpr ⟨hL,hU,le_rfl,?_⟩⟩
  unfold sliceLow
  simp only [max_le_iff, le_min_iff]
  exact ⟨⟨by linarith,by linarith,by linarith⟩,
    ⟨by linarith,by linarith,by linarith⟩, ⟨by linarith,by linarith,by linarith⟩⟩


private theorem tet_slice_iff (a b c : ℝ) :
    EvenTet a b c ↔ |a+b|-1 ≤ c ∧ c ≤ 1-|a-b| := by
  change (0 ≤ 1+a+b+c ∧ 0 ≤ 1+a-b-c ∧ 0 ≤ 1-a+b-c ∧ 0 ≤ 1-a-b+c) ↔ _
  have h₁ : |a+b|-1 ≤ c ↔ |a+b| ≤ c+1 := by constructor <;> intro h <;> linarith
  have h₂ : c ≤ 1-|a-b| ↔ |a-b| ≤ 1-c := by constructor <;> intro h <;> linarith
  rw [h₁,h₂,abs_le,abs_le]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem project_pair {a b c l u m v i j : ℝ} (ht : EvenTet a b c)
    (ha : l ≤ a ∧ a ≤ u) (hb : m ≤ b ∧ b ≤ v) (hc : i ≤ c ∧ c ≤ j) :
    (a,b) ∈ pairs l u m v (1+j) (1-i) := by
  obtain ⟨hS,hD⟩ := (tet_slice_iff a b c).mp ht
  exact ⟨ha.1,ha.2,hb.1,hb.2,by linarith [hc.2],by linarith [hc.1]⟩

private theorem complete_pair {a b l u m v i j : ℝ}
    (hl : -1 ≤ l) (hu : u ≤ 1) (hm : -1 ≤ m) (hv : v ≤ 1) (hij : i ≤ j)
    (h : (a,b) ∈ pairs l u m v (1+j) (1-i)) : ∃ c, EvenTet a b c ∧ i ≤ c ∧ c ≤ j := by
  obtain ⟨haL,haU,hbL,hbU,hS,hD⟩ := h
  change l ≤ a at haL
  change a ≤ u at haU
  change m ≤ b at hbL
  change b ≤ v at hbU
  change |a+b| ≤ 1+j at hS
  change |a-b| ≤ 1-i at hD
  have hab := abs_add_diff_sum
    (abs_le.mpr ⟨hl.trans haL,haU.trans hu⟩) (abs_le.mpr ⟨hm.trans hbL,hbU.trans hv⟩)
  refine ⟨max i (|a+b|-1), (tet_slice_iff _ _ _).mpr
    ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩,
    le_max_left _ _, max_le hij (by linarith)⟩

private theorem coordinate_pair_optimum {a b c x y z : ℝ} (ht : EvenTet a b c) (hr : EvenTet x y z) :
    let l := |a+x|-1
    let u := 1-|a-x|
    let m := |b+y|-1
    let v := 1-|b-y|
    let s := 1+(1-|c-z|)
    let d := 1-(|c+z|-1)
    ∃ p ∈ pairs l u m v s d, radiusSq p = pairUpper l u m v s d ∧
      ∀ q ∈ pairs l u m v s d, radiusSq q ≤ pairUpper l u m v s d := by
  have hab := abs_add_diff_sum (tet_bounds ht).1 (tet_bounds hr).1
  have hby := abs_add_diff_sum (tet_bounds ht).2.1 (tet_bounds hr).2.1
  have hcz := abs_add_diff_sum (tet_bounds ht).2.2 (tet_bounds hr).2.2
  have h0 : |a+x|-1 ≤ 1-|a-x| := by linarith
  have h1 : |b+y|-1 ≤ 1-|b-y| := by linarith
  let l := |a+x|-1
  let u := 1-|a-x|
  let m := |b+y|-1
  let v := 1-|b-y|
  let s := 1+(1-|c-z|)
  let d := 1-(|c+z|-1)
  change ∃ p ∈ pairs l u m v s d, radiusSq p = pairUpper l u m v s d ∧
    ∀ q ∈ pairs l u m v s d, radiusSq q ≤ pairUpper l u m v s d
  have hs : s = 2-|c-z| := by dsimp [s]; ring
  have hd : d = 2-|c+z| := by dsimp [d]; ring
  rw [hs,hd]
  apply pairUpper_attained
  · dsimp [l]; linarith [abs_nonneg (a+x)]
  · dsimp [u]; linarith [abs_nonneg (a-x)]
  · dsimp [m]; linarith [abs_nonneg (b+y)]
  · dsimp [v]; linarith [abs_nonneg (b-y)]
  · linarith
  · exact slice_nonempty ht hr le_rfl h0
  · exact slice_nonempty ht hr h0 le_rfl
  · obtain ⟨w,hw⟩ := slice_nonempty (tet_swap ht) (tet_swap hr) le_rfl h1
    exact ⟨w,(pairs_swap ..).mp hw⟩
  · obtain ⟨w,hw⟩ := slice_nonempty (tet_swap ht) (tet_swap hr) h1 le_rfl
    exact ⟨w,(pairs_swap ..).mp hw⟩

private def compatible (P R : Law) (z : Fin 3 → ℝ) : Prop :=
    EvenTet (z 0) (z 1) (z 2) ∧ ∀ k, cutLower P R k ≤ z k ∧ z k ≤ cutUpper P R k

private def orients (d : Fin 3) : Fin 3 → Fin 3 :=
  (![![0,1,2], ![0,2,1], ![1,2,0]] : Fin 3 → Fin 3 → Fin 3) d

private theorem tet_orient {z : Fin 3 → ℝ} (d : Fin 3) (h : EvenTet (z 0) (z 1) (z 2)) :
    EvenTet (z (orients d 0)) (z (orients d 1)) (z (orients d 2)) := by
  have ht : EvenTet (z 0) (z 1) (z 2) := h
  fin_cases d
  · exact ht
  · exact tet_swap (tet_rotate ht)
  · exact tet_rotate (tet_rotate ht)

private def unorient (d : Fin 3) (a b c : ℝ) : Fin 3 → ℝ :=
  (![![a,b,c], ![a,c,b], ![c,a,b]] : Fin 3 → Fin 3 → ℝ) d

private theorem tet_unorient {a b c : ℝ} (d : Fin 3) (h : EvenTet a b c) :
    EvenTet (unorient d a b c 0) (unorient d a b c 1) (unorient d a b c 2) := by
  fin_cases d
  · exact h
  · exact tet_swap (tet_rotate h)
  · exact tet_rotate h

private theorem unorient_at (d k : Fin 3) (a b c : ℝ) :
    unorient d a b c (orients d k) = (![a,b,c] : Fin 3 → ℝ) k := by
  fin_cases d <;> fin_cases k <;> rfl

private theorem orients_surj (d : Fin 3) (k : Fin 3) : ∃ j, orients d j = k := by
  fin_cases d <;> fin_cases k
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

/-- Maximum squared radius in the two-axis projection indexed by the order
(0,1,2), (0,2,1), or (1,2,0). -/
private def planeUpper (P R : Law) (d : Fin 3) : ℝ :=
  let i := orients d 0
  let j := orients d 1
  let k := orients d 2
  pairUpper (cutLower P R i) (cutUpper P R i) (cutLower P R j) (cutUpper P R j)
    (1 + cutUpper P R k) (1 - cutLower P R k)

private theorem coordinate_bounds (P R : Law) (k : Fin 3) :
    -1 ≤ cutLower P R k ∧ cutLower P R k ≤ cutUpper P R k ∧ cutUpper P R k ≤ 1 := by
  have h (Q : Law) : |characterExpectation Q.weights k| ≤ 1 := by
    have ht := tet_bounds (tet_orient 0 (expectations_even Q))
    fin_cases k
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2
  have hBoth := abs_add_diff_sum (h P) (h R)
  unfold cutLower cutUpper
  exact ⟨by linarith [abs_nonneg (characterExpectation P.weights k + characterExpectation R.weights k)],
    by linarith,
    by linarith [abs_nonneg (characterExpectation P.weights k - characterExpectation R.weights k)]⟩

private theorem planeUpper_exact (P R : Law) (d : Fin 3) :
    let pScore (z : Fin 3 → ℝ) := z (orients d 0)^2 + z (orients d 1)^2
    (∀ z, compatible P R z → pScore z ≤ planeUpper P R d) ∧
    ∃ z, compatible P R z ∧ pScore z = planeUpper P R d := by
  let i := orients d 0
  let j := orients d 1
  let k := orients d 2
  let l := cutLower P R i
  let u := cutUpper P R i
  let m := cutLower P R j
  let v := cutUpper P R j
  let n := cutLower P R k
  let w := cutUpper P R k
  have h := coordinate_pair_optimum (tet_orient d (expectations_even P))
    (tet_orient d (expectations_even R))
  change ∃ p ∈ pairs l u m v (1+w) (1-n), radiusSq p = planeUpper P R d ∧
    ∀ q ∈ pairs l u m v (1+w) (1-n), radiusSq q ≤ planeUpper P R d at h
  obtain ⟨⟨a,b⟩,hab,hval,hmax⟩ := h
  constructor
  · intro z hz
    exact hmax _ (project_pair (tet_orient d hz.1) (hz.2 i) (hz.2 j) (hz.2 k))
  · have hI := coordinate_bounds P R i
    have hJ := coordinate_bounds P R j
    have hK := coordinate_bounds P R k
    obtain ⟨c,ht,hcL,hcU⟩ := complete_pair hI.1 hI.2.2 hJ.1 hJ.2.2 hK.2.1 hab
    refine ⟨unorient d a b c, ⟨tet_unorient d ht, ?_⟩, ?_⟩
    · intro x
      obtain ⟨y,rfl⟩ := orients_surj d x
      rw [unorient_at]
      fin_cases y
      · exact ⟨hab.1,hab.2.1⟩
      · exact ⟨hab.2.2.1,hab.2.2.2.1⟩
      · exact ⟨hcL,hcU⟩
    · change unorient d a b c (orients d 0)^2 +
        unorient d a b c (orients d 1)^2 = planeUpper P R d
      rw [unorient_at,unorient_at]
      exact hval

/-- The upper squared spin score is four times the maximum of the three
optimal squared radii, each obtained from its four interval-edge scores. -/
def highestSpinChshSquared (P R : Law) : ℝ :=
  4 * max (planeUpper P R 0) (max (planeUpper P R 1) (planeUpper P R 2))

private theorem coordinate_maximum (P R : Law) :
    (∀ z, compatible P R z → pairScore z ≤ highestSpinChshSquared P R) ∧
    ∃ z, compatible P R z ∧ pairScore z = highestSpinChshSquared P R := by
  have h₀ := planeUpper_exact P R 0
  have h₁ := planeUpper_exact P R 1
  have h₂ := planeUpper_exact P R 2
  have hb : ∀ z, compatible P R z → pairScore z ≤ highestSpinChshSquared P R := by
    intro z hz
    unfold pairScore highestSpinChshSquared
    exact mul_le_mul_of_nonneg_left
      (max_le_max (h₀.1 z hz) (max_le_max (h₁.1 z hz) (h₂.1 z hz))) (by norm_num)
  refine ⟨hb,?_⟩
  have pick (d : Fin 3) (hd : max (planeUpper P R 0) (max (planeUpper P R 1) (planeUpper P R 2)) =
      planeUpper P R d) : ∃ z, compatible P R z ∧ pairScore z = highestSpinChshSquared P R := by
    obtain ⟨z,hz,hEq⟩ := (planeUpper_exact P R d).2
    refine ⟨z,hz,le_antisymm (hb z hz) ?_⟩
    unfold highestSpinChshSquared pairScore
    rw [hd,← hEq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    fin_cases d
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total (max (planeUpper P R 1) (planeUpper P R 2)) (planeUpper P R 0) with h | h
  · exact pick 0 (max_eq_left h)
  · rcases le_total (planeUpper P R 2) (planeUpper P R 1) with h' | h'
    · exact pick 1 (by rw [max_eq_right h,max_eq_left h'])
    · exact pick 2 (by rw [max_eq_right h,max_eq_right h'])

/-- For any two Pauli marginals, the twelve two-axis interval-edge scores give
an upper bound for the squared spin score and one joint table attains it. -/
theorem maximal_spin_chsh_squared (P R : Law) :
    let optimum := highestSpinChshSquared P R
    (∀ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧ ∀ k, xorWeight m k = Q.weights k) →
      pairScore (characterExpectation Q.weights) ≤ optimum) ∧
    ∃ Q : Law, (∃ m, HasMarginals P.weights R.weights m ∧ ∀ k, xorWeight m k = Q.weights k) ∧
      pairScore (characterExpectation Q.weights) = optimum := by
  obtain ⟨hb,z,hz,he⟩ := coordinate_maximum P R
  constructor
  · intro Q hQ
    exact hb _ ((exists_coupling_iff_character_coordinates P R _).mp ⟨Q,hQ,rfl⟩)
  · obtain ⟨Q,hQ,hzQ⟩ := (exists_coupling_iff_character_coordinates P R z).mpr hz
    exact ⟨Q,hQ,by rw [hzQ,he]⟩

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCHSHUpper
