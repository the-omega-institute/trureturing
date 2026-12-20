/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicCoordinateRows
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicCoordinateRows
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Cubic Coordinate Rows for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerAffineFlips
import Mathlib.Algebra.Polynomial.Degree.Lemmas

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine

/-- The left negative sign bits of a signed word. -/
def negativeBit (s : ℕ → ℤ) (e : ℕ) : Bool := decide (s e = -1)

/-- Ordinary mismatch on the left, undoing the central correction in the decoder. -/
def labelMismatch (h : ℕ) (a b c : Bool) (e : ℕ) : Bool :=
  decide (defectBit a b c (e + 1) + (if e + 1 = h then 1 else 0) = 1)

theorem signed_congr_edges (s t : ℕ → ℤ) (n : ℕ)
    (h : ∀ e < n - 1, s e = t e) : (signed s 0 n : ℤ[X]) = signed t 0 n := by
  ext d
  rw [signed_coeff_eq_sum_matchings, signed_coeff_eq_sum_matchings]
  exact Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun e he => by
    have hedge := ((mem_matchings _ _ _).mp hM).2.1 e he
    simp [h e (by omega)]

theorem vertex_count_eq (K : ℕ) (hK : 1 ≤ K) :
    2 ^ K - 1 = 2 * (halfSize K - 1) + 1 := by
  have := dyadicSize K hK
  have : 0 < halfSize K := pow_pos (by decide) _
  omega

/-- Decoding gives equality on the entire path without packing an unbounded
Boolean function into a finite mask. -/
theorem fiber_word_of_label (s : ℕ → ℤ) (K : ℕ) (a b c : Bool) (hK : 1 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K a b c) :
    ∀ e < 2 * (halfSize K - 1),
      s e = fiberWord (halfSize K - 1) (labelMismatch (halfSize K - 1) a b c)
        (negativeBit s) e := by
  let h := halfSize K - 1
  have hvertices : 2 ^ K - 1 = 2 * h + 1 := vertex_count_eq K hK
  have hsign (e : ℕ) (he : e < 2 * h) : s e = 1 ∨ s e = -1 := hs e (by omega)
  have hmis (e : ℕ) (he : e < h) :
      (if s e = s (mirror h e) then 0 else 1 : ZMod 2) =
        defectBit a b c (e + 1) + (if e + 1 = h then 1 else 0) := by
    have H := correctedMismatch_eq_defectBit_of_mod_four_label s K a b c hK hs hl e he
    unfold correctedMismatch at H
    rw [show 2 ^ K - 3 - e = mirror h e by unfold mirror; omega] at H
    have hcancel : ∀ u v t : ZMod 2, u + t = v → u = v + t := by decide
    exact hcancel _ _ _ H
  have hright (e : ℕ) (he : e < h) :
      negativeBit s (mirror h e) =
        (negativeBit s e ^^ labelMismatch h a b c e) := by
    have hbit : labelMismatch h a b c e = decide (s e ≠ s (mirror h e)) := by
      unfold labelMismatch
      rw [← hmis e he]
      by_cases hf : s e = s (mirror h e) <;> simp [hf]
    rw [hbit]
    rcases hsign e (by omega) with h₁ | h₁ <;>
      rcases hsign (mirror h e) (by unfold mirror; omega) with h₂ | h₂ <;>
      simp [negativeBit, h₁, h₂]
  intro e he
  have hf : fiberBit h (labelMismatch h a b c) (negativeBit s) e = negativeBit s e := by
    by_cases hel : e < h
    · simp [fiberBit, hel]
    · have her : mirror h e < h := by unfold mirror; omega
      have hrev : mirror h (mirror h e) = e := by unfold mirror; omega
      simpa [fiberBit, hel, hrev] using (hright (mirror h e) her).symm
  unfold fiberWord
  rw [hf]
  rcases hsign e he with he' | he' <;> simp [negativeBit, he']

theorem matchingPolynomial_eq_fiber (s : ℕ → ℤ) (K : ℕ) (a b c : Bool) (hK : 1 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K a b c) :
    matchingPolynomial s K =
      signed (fiberWord (halfSize K - 1) (labelMismatch (halfSize K - 1) a b c)
        (negativeBit s)) 0 (2 * (halfSize K - 1) + 1) := by
  rw [matchingPolynomial, vertex_count_eq K hK]
  apply signed_congr_edges
  intro e he
  exact fiber_word_of_label s K a b c hK hs hl e (by omega)

theorem normalized_negativeBit {s : ℕ → ℤ} {K : ℕ} (hc : s (halfSize K - 2) = 1) :
    negativeBit s (halfSize K - 1 - 1) = false := by
  simp [negativeBit, Nat.sub_sub, hc]

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine

abbrev R8 := ZMod 8

private def singletonFlip (i j : ℕ) : Bool := decide (j = i)

def rowSum (S : List ℕ) (P : ℤ[X]) : ℤ :=
  (S.map P.coeff).sum

private def rowRead (S : List ℕ) : R8[X] →ₗ[R8] R8 where
  toFun P := (S.map P.coeff).sum
  map_add' P Q := by
    induction S with
    | nil => simp
    | cons d S ih => simp [coeff_add, ih]; abel
  map_smul' a P := by
    induction S with
    | nil => simp
    | cons d S ih =>
      change (a • P).coeff d + (S.map (a • P).coeff).sum =
        (RingHom.id R8) a • (P.coeff d + (S.map P.coeff).sum)
      rw [ih, smul_add, smul_eq_C_mul, coeff_C_mul]
      rfl

private theorem rowRead_cast (S : List ℕ) (P : ℤ[X]) :
    rowRead S (P.map (Int.castRingHom R8)) = (rowSum S P : R8) := by
  induction S with
  | nil =>
    change (0 : R8) = ((0 : ℤ) : R8)
    rw [Int.cast_zero]
  | cons d S ih =>
    change (P.map (Int.castRingHom R8)).coeff d + rowRead S _ =
      (P.coeff d + rowSum S P : ℤ)
    rw [ih, coeff_map, Int.cast_add]
    rfl

private theorem rowRead_affine (S : List ℕ) (h : ℕ) (k z : ℕ → Bool)
    (hz : z (h - 1) = false)
    (hbase : (rowSum S (signed (fiberWord h k (fun _ => false)) 0 (2*h+1)) : R8) = 4)
    (hcol : ∀ i < h - 1,
      (rowSum S (signed (fiberWord h k (singletonFlip i)) 0 (2*h+1)) : R8) = 4) :
    (rowSum S (signed (fiberWord h k z) 0 (2*h+1)) : R8) = 4 := by
  let D : (ℕ → Bool) → ℤ[X] := fun v => signed (fiberWord h k v) 0 (2*h+1)
  let base : ℕ → Bool := fun _ => false
  have hdiff (v : ℕ → Bool) (hv : v (h - 1) = false) :
      (rowSum S (D v) : R8) - (rowSum S (D base) : R8) =
        ∑ j ∈ Finset.range (h - 1), (4 * (bit (v j) : R8)) * rowRead S (flipColumn h k j) := by
    have H := congrArg (rowRead S) (normalized_flip_mod8 h k v base hv rfl)
    rw [Polynomial.map_sub, map_sub, rowRead_cast, rowRead_cast] at H
    change _ = rowRead S (C (4 : R8) * flipCorrection h k v base) at H
    simp only [flipCorrection, base, show bit false = 0 by rfl, Nat.cast_zero,
      add_zero, Finset.mul_sum, map_sum, ← mul_assoc, ← smul_eq_C_mul,
      LinearMap.map_smul, smul_eq_mul] at H
    exact H
  have hzero (i : ℕ) (hi : i ∈ Finset.range (h - 1)) :
      (4 : R8) * rowRead S (flipColumn h k i) = 0 := by
    have hi' := Finset.mem_range.mp hi
    have H := hdiff (singletonFlip i) (by simp [singletonFlip, hi'.ne.symm])
    rw [hbase, hcol _ hi', sub_self, Finset.sum_eq_single_of_mem i hi] at H
    · simpa [singletonFlip, bit] using H.symm
    · intro j _ hj
      simp [singletonFlip, bit, hj]
  have H := hdiff z hz
  rw [hbase, Finset.sum_eq_zero (fun i hi => by
    rw [mul_right_comm, hzero i hi, zero_mul]), sub_eq_zero] at H
  exact H

/-- A coefficient vector truncated at the highest row being read. -/
private def coefficientRows (s : ℕ → ℤ) (width : ℕ) : ℕ → List ℤ × List ℤ
  | 0 => let initial := 1 :: List.replicate width 0
         (initial, initial)
  | n + 1 =>
      let (previous, current) := coefficientRows s width n
      (current, List.zipWith (fun b a => b + s n * a) current (0 :: previous))

private theorem coefficientRows_correct (s : ℕ → ℤ) (width n d : ℕ) (hd : d ≤ width) :
    (coefficientRows s width n).1[d]? = some ((signed s 0 n).coeff d) ∧
    (coefficientRows s width n).2[d]? = some ((signed s 0 (n + 1)).coeff d) := by
  induction n generalizing d with
  | zero =>
      cases d with
      | zero => simp [coefficientRows]
      | succ d =>
          have hd' : d < width := by omega
          simp [coefficientRows, List.getElem?_replicate_of_lt hd',
            show signed s 0 0 = 1 from rfl, coeff_one]
  | succ n ih =>
      have hh := (ih d hd).2
      refine ⟨hh, ?_⟩
      simp only [coefficientRows, List.getElem?_zipWith, hh]
      cases d with
      | zero => simp
      | succ d =>
          rw [List.getElem?_cons_succ, (ih d (by omega)).1, signed_coeff_succ]
          simp

def cubicRowsSix (a b : Bool) : List ℕ :=
  match a, b with
  | false, false => [5, 7, 10, 14, 20, 28]
  | true, false => [5, 10, 20]
  | false, true => [4, 8, 9, 16, 18, 20, 28]
  | true, true => [4, 8, 16, 18, 20, 25, 28]

theorem cubicRowsSix_mem (a b : Bool) (d : ℕ) (hd : d ∈ cubicRowsSix a b) :
    4 ≤ d ∧ d ≤ 31 := by
  cases a <;> cases b <;> simp [cubicRowsSix] at hd <;> omega

private def readComputedRows (s : ℕ → ℤ) (width n : ℕ) (S : List ℕ) : ℤ :=
  let v := (coefficientRows s width n).2
  (S.map fun d => (v[d]?).getD 0).sum

private theorem readComputedRows_correct (s : ℕ → ℤ) (width n : ℕ) (S : List ℕ)
    (hS : ∀ d ∈ S, d ≤ width) :
    readComputedRows s width n S = rowSum S (signed s 0 (n + 1)) := by
  unfold readComputedRows rowSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  rw [(coefficientRows_correct _ _ _ _ (hS d hd)).2]
  rfl

private def computedRowSum (a b : Bool) (z : ℕ → Bool) : ℤ :=
  readComputedRows (fiberWord 31 (labelMismatch 31 a b true) z) 28 62 (cubicRowsSix a b)

private theorem computedRowSum_correct (a b : Bool) (z : ℕ → Bool) :
    computedRowSum a b z =
      rowSum (cubicRowsSix a b) (signed (fiberWord 31 (labelMismatch 31 a b true) z) 0 63) :=
  readComputedRows_correct _ _ _ _ (fun d hd => by
    cases a <;> cases b <;> simp [cubicRowsSix] at hd <;> omega)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
set_option cbv.maxSteps 1000000 in
private theorem six_certificate (a b : Bool) :
    computedRowSum a b (fun _ => false) % 8 = 4 ∧
    (List.range 30).all (fun i => decide (computedRowSum a b (singletonFlip i) % 8 = 4)) = true := by
  cases a <;> cases b <;> exact ⟨by decide_cbv, by decide_cbv⟩

/-- The four modulo-eight row witnesses at the first large size, for every
normalized signed word carrying the indicated full label. -/
theorem cubic_row_witness_six_normalized (s : ℕ → ℤ) (a b : Bool)
    (hs : EdgeSigns s 6) (hl : ModFourLabel s 6 a b true) (hc : s 30 = 1) :
    Int.ModEq 8 (rowSum (cubicRowsSix a b) (matchingPolynomial s 6)) 4 := by
  have heq := matchingPolynomial_eq_fiber s 6 a b true (by decide) hs hl
  change matchingPolynomial s 6 =
    signed (fiberWord 31 (labelMismatch 31 a b true) (negativeBit s)) 0 63 at heq
  rw [heq]
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  change (rowSum (cubicRowsSix a b)
    (signed (fiberWord 31 (labelMismatch 31 a b true) (negativeBit s)) 0 63) : R8) = 4
  apply rowRead_affine _ 31 _ _ (by simp [negativeBit, hc])
  · rw [← computedRowSum_correct]
    change _ = ((4 : ℤ) : R8)
    exact (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (by
      simpa [Int.ModEq] using (six_certificate a b).1)
  · intro i hi
    rw [← computedRowSum_correct]
    change _ = ((4 : ℤ) : R8)
    apply (ZMod.intCast_eq_intCast_iff _ _ 8).mpr
    change computedRowSum a b (singletonFlip i) % 8 = 4
    exact of_decide_eq_true (List.all_eq_true.mp (six_certificate a b).2 i
      (List.mem_range.mpr hi))

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine

theorem signed_coeff_negate (s : ℕ → ℤ) (n d : ℕ) :
    (signed (fun i => -s i) 0 n).coeff d = (-1 : ℤ)^d * (signed s 0 n).coeff d := by
  rw [signed_coeff_eq_sum_matchings, signed_coeff_eq_sum_matchings, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hcard := ((mem_matchings n d M).mp hM).1
  calc
    _ = ∏ e ∈ M, (-1 : ℤ) * s (0+e) :=
      Finset.prod_congr rfl (fun e _ => (neg_one_mul (s (0+e))).symm)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]

theorem mod_four_label_negate {s : ℕ → ℤ} {K : ℕ} {a b c : Bool}
    (hl : ModFourLabel s K a b c) : ModFourLabel (fun i => -s i) K a b c := by
  unfold ModFourLabel at *
  have hneg : matchingPolynomial (fun i => -s i) K = (matchingPolynomial s K).comp (-X) :=
    (signed_comp_neg_X s 0 (2^K-1)).symm
  rw [hneg, map_comp, Polynomial.map_neg, map_X, hl]
  simp only [labelPolynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_ofNat, map_C, map_X,
    add_comp, mul_comp, one_comp, ofNat_comp, pow_comp, C_comp, X_comp]
  have H : (2 : (ZMod 4)[X]) + 2 = 0 := by
    change C (2 : ZMod 4) + C 2 = 0
    rw [← map_add, show (2 : ZMod 4) + 2 = 0 by decide, map_zero]
  linear_combination (-(C ((Int.castRingHom (ZMod 4)) (bit a : ℤ)) * X +
    C ((Int.castRingHom (ZMod 4)) (bit c : ℤ)) * X^3)) * H

theorem high_coeff_dvd_four {s : ℕ → ℤ} {K : ℕ} {a b c : Bool}
    (hl : ModFourLabel s K a b c) (d : ℕ) (hd : 3 < d) :
    (4 : ℤ) ∣ (matchingPolynomial s K).coeff d := by
  have h := congrArg (fun P : (ZMod 4)[X] => P.coeff d) hl
  have hz : (labelPolynomial a b c).coeff d = 0 := by
    have h1 : 1 ≠ d := by omega
    have h2 : d ≠ 2 := by omega
    have h3 : d ≠ 3 := by omega
    have h0 : d ≠ 0 := by omega
    change (1 + C (2 : ℤ) * (C (bit a : ℤ) * X + C (bit b : ℤ) * X^2 +
      C (bit c : ℤ) * X^3)).coeff d = 0
    simp [coeff_add, coeff_one, coeff_X, coeff_X_pow, h0, h1, h2, h3]
  rw [coeff_map, coeff_map, hz, map_zero] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h

private theorem rowSum_modEq (S : List ℕ) (P Q : ℤ[X]) (h : ∀ d ∈ S, Int.ModEq 8 (P.coeff d) (Q.coeff d)) :
    Int.ModEq 8 (rowSum S P) (rowSum S Q) := by
  induction S with
  | nil => exact Int.ModEq.refl _
  | cons d S ih =>
    change Int.ModEq 8 (P.coeff d + rowSum S P) (Q.coeff d + rowSum S Q)
    exact (h d List.mem_cons_self).add (ih (fun j hj => h j (List.mem_cons_of_mem d hj)))

private theorem modEq_negate_pow (d : ℕ) (q : ℤ) :
    Int.ModEq 8 ((-1 : ℤ)^d * (4*q)) (4*q) := by
  rcases neg_one_pow_eq_or (R := ℤ) d with h | h
  · rw [h, one_mul]
  · rw [h]
    exact Int.modEq_iff_dvd.mpr ⟨q, by ring⟩

private theorem rowSum_negate {s : ℕ → ℤ} {K : ℕ} {a b c : Bool}
    (hl : ModFourLabel s K a b c) (S : List ℕ) (hS : ∀ d ∈ S, 3 < d) :
    Int.ModEq 8 (rowSum S (matchingPolynomial (fun i => -s i) K))
      (rowSum S (matchingPolynomial s K)) := by
  apply rowSum_modEq
  intro d hd
  have hn : (matchingPolynomial (fun i => -s i) K).coeff d =
      (-1 : ℤ)^d * (matchingPolynomial s K).coeff d := signed_coeff_negate s (2^K-1) d
  obtain ⟨q, hq⟩ := high_coeff_dvd_four hl d (hS d hd)
  rw [hn, hq]
  exact modEq_negate_pow d q

def cubicRowSetSix (a b : Bool) : Finset ℕ := (cubicRowsSix a b).toFinset

/-- All four c=1 labels have a modulo-eight row witness at K=6. -/
theorem cubic_row_witness_six (s : ℕ → ℤ) (a b : Bool)
    (hs : EdgeSigns s 6) (hl : ModFourLabel s 6 a b true) :
    Int.ModEq 8 (∑ d ∈ cubicRowSetSix a b, (matchingPolynomial s 6).coeff d) 4 := by
  have hn : (cubicRowsSix a b).Nodup := by cases a <;> cases b <;> decide
  rw [cubicRowSetSix, List.sum_toFinset _ hn]
  change Int.ModEq 8 (rowSum (cubicRowsSix a b) (matchingPolynomial s 6)) 4
  rcases hs 30 (by decide) with hc | hc
  · exact cubic_row_witness_six_normalized s a b hs hl hc
  · have hs' : EdgeSigns (fun i => -s i) 6 := by
      intro i hi
      rcases hs i hi with h | h <;> simp [h]
    have h := cubic_row_witness_six_normalized (fun i => -s i) a b hs'
      (mod_four_label_negate hl) (by simp [hc])
    exact (rowSum_negate hl (cubicRowsSix a b)
      (fun d hd => (cubicRowsSix_mem a b d hd).1)).symm.trans h

end BlattnerAffine

end
