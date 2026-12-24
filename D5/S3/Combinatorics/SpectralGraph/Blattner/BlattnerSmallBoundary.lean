/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSmallBoundary
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSmallBoundary
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicUniform.quadratic_label_of_degree_three; instance=D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerSmallBoundary.degree_le_two_at_four_or_five
   digest: A modular checker eliminates cubic continuants at the first two sizes. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerAffineFlips
import Mathlib.Algebra.Polynomial.Degree.Lemmas

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine

private abbrev R₈ := ZMod 8

def boundarySingletonFlip (i j : ℕ) : Bool := decide (j = i)

private theorem coeff_affine (h : ℕ) (k z : ℕ → Bool) (hz : z (h - 1) = false) (d : ℕ) :
    ((signed (fiberWord h k z) 0 (2 * h + 1)).coeff d : R₈) =
      ((signed (fiberWord h k (fun _ => false)) 0 (2 * h + 1)).coeff d : R₈) +
      ∑ i ∈ Finset.range (h - 1), if z i then
        ((signed (fiberWord h k (boundarySingletonFlip i)) 0 (2 * h + 1)).coeff d : R₈) -
        ((signed (fiberWord h k (fun _ => false)) 0 (2 * h + 1)).coeff d : R₈)
        else 0 := by
  let P : (ℕ → Bool) → ℤ[X] := fun w => signed (fiberWord h k w) 0 (2 * h + 1)
  have hdiff (w : ℕ → Bool) (hw : w (h - 1) = false) :
      ((P w).coeff d : R₈) - ((P (fun _ => false)).coeff d : R₈) =
        ∑ i ∈ Finset.range (h - 1), (4 : R₈) * (bit (w i) : R₈) *
          (flipColumn h k i : R₈[X]).coeff d := by
    have H := congrArg (fun p : R₈[X] => p.coeff d) (normalized_flip_mod8 h k w (fun _ => false) hw rfl)
    rw [coeff_map, coeff_sub, show (4 : R₈[X]) = C (4 : R₈) by rw [map_ofNat],
      coeff_C_mul, flipCorrection, finsetSum_coeff, Finset.mul_sum] at H
    change (((P w).coeff d - (P (fun _ => false)).coeff d : ℤ) : R₈) = _ at H
    rw [Int.cast_sub] at H
    change ((P w).coeff d : R₈) - ((P (fun _ => false)).coeff d : R₈) = _
    rw [H]
    exact Finset.sum_congr rfl fun i _ => by
      rw [coeff_C_mul]
      simp only [show bit false = 0 by rfl, Nat.cast_zero, add_zero, mul_assoc]
  have hsingle (i : ℕ) (hi : i ∈ Finset.range (h - 1)) :
      ((P (boundarySingletonFlip i)).coeff d : R₈) - ((P (fun _ => false)).coeff d : R₈) =
        4 * (flipColumn h k i : R₈[X]).coeff d := by
    have hi' := Finset.mem_range.mp hi
    rw [hdiff _ (by simp [boundarySingletonFlip, hi'.ne.symm])]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [boundarySingletonFlip, bit]
    · intro j _ hj
      simp [boundarySingletonFlip, bit, hj]
  apply (sub_eq_iff_eq_add.mp (hdiff z hz)).trans
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hsingle i hi]
  cases z i <;> simp [bit]

/-- A coefficient vector truncated at `width`, with a previous row for
the two-step signed recurrence. -/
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

def boundaryComputedRow (h : ℕ) (k z : ℕ → Bool) : List ℤ :=
  (coefficientRows (fiberWord h k z) h (2 * h)).2

private theorem computedRow_coeff (h : ℕ) (k z : ℕ → Bool) (d : ℕ) (hd : d ≤ h) :
    ((boundaryComputedRow h k z)[d]?).getD 0 =
      (signed (fiberWord h k z) 0 (2 * h + 1)).coeff d := by
  rw [boundaryComputedRow, (coefficientRows_correct _ _ _ _ hd).2]
  rfl

/-- Packed masks contain one bit for each high coefficient, starting at
degree four. Each bit represents a residue of zero or four modulo eight. -/
def boundaryFourBit (b : Bool) : R₈ := 4 * (bit b : R₈)

private theorem fourBit_xor (u v : Bool) : boundaryFourBit (u ^^ v) = boundaryFourBit u + boundaryFourBit v := by
  cases u <;> cases v <;> decide

def boundaryPredict : List ℕ → ℕ → ℕ → ℕ
  | [], residual, _ => residual
  | column :: columns, residual, mask =>
      boundaryPredict columns (if mask.testBit 0 then residual ^^^ column else residual) (mask / 2)

/-- Enumerate precisely the masks whose packed high residual vanishes. -/
private def survivors : List ℕ → ℕ → List ℕ
  | [], residual => if residual = 0 then [0] else []
  | column :: columns, residual =>
      (survivors columns residual).map (fun mask => 2 * mask) ++
        (survivors columns (residual ^^^ column)).map (fun mask => 2 * mask + 1)

private theorem mem_survivors (columns : List ℕ) (residual mask : ℕ) :
    mask ∈ survivors columns residual ↔
      mask < 2 ^ columns.length ∧ boundaryPredict columns residual mask = 0 := by
  induction columns generalizing residual mask with
  | nil =>
      by_cases hr : residual = 0
      · simp [survivors, boundaryPredict, hr]
      · simp [survivors, boundaryPredict, hr]
  | cons column columns ih =>
      have hbit : mask.testBit 0 = decide (mask % 2 = 1) := by
        simp [Nat.testBit_eq_decide_div_mod_eq]
      rw [survivors, List.mem_append, List.mem_map, List.mem_map]
      simp only [ih, List.length_cons, pow_succ, boundaryPredict, hbit]
      constructor
      · rintro (⟨m, ⟨hm, hp⟩, he⟩ | ⟨m, ⟨hm, hp⟩, he⟩) <;>
          have hquot : mask / 2 = m := by omega
        · have hmod : mask % 2 ≠ 1 := by omega
          simp [hmod, hquot, hp, show mask < 2 ^ columns.length * 2 by omega]
        · have hmod : mask % 2 = 1 := by omega
          simp [hmod, hquot, hp, show mask < 2 ^ columns.length * 2 by omega]
      · rintro ⟨hm, hp⟩
        have hdiv : mask / 2 < 2 ^ columns.length := by omega
        by_cases hmod : mask % 2 = 1
        · exact Or.inr ⟨mask / 2, ⟨hdiv, by simpa [hmod] using hp⟩, by omega⟩
        · exact Or.inl ⟨mask / 2, ⟨hdiv, by simpa [hmod] using hp⟩, by omega⟩

private theorem predict_coeff (columns : List ℕ) (residual mask d : ℕ) :
    boundaryFourBit ((boundaryPredict columns residual mask).testBit d) =
      boundaryFourBit (residual.testBit d) +
        ∑ i ∈ Finset.range columns.length, if mask.testBit i then
          boundaryFourBit (((columns[i]?).getD 0).testBit d) else 0 := by
  induction columns generalizing residual mask with
  | nil => simp [boundaryPredict]
  | cons column columns ih =>
      rw [boundaryPredict, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have hshift (i : ℕ) : (mask / 2).testBit i = mask.testBit (i + 1) :=
        Nat.testBit_div_two_pow (n := 1) _ _
      simp only [hshift]
      cases mask.testBit 0 <;> simp [Nat.testBit_xor, fourBit_xor, add_assoc, add_comm,
        add_left_comm]

theorem boundaryPredict_lt (n : ℕ) (columns : List ℕ) (residual mask : ℕ)
    (hr : residual < 2 ^ n) (hc : ∀ c ∈ columns, c < 2 ^ n) :
    boundaryPredict columns residual mask < 2 ^ n := by
  induction columns generalizing residual mask with
  | nil => exact hr
  | cons c columns ih =>
      rw [boundaryPredict]
      apply ih
      · split
        · exact Nat.xor_lt_two_pow hr (hc c (by simp))
        · exact hr
      · exact fun d hd => hc d (List.mem_cons_of_mem _ hd)

private def readCoeff (row : List ℤ) (d : ℕ) : ℤ := (row[d]?).getD 0

def boundaryRowAgrees (h : ℕ) (row origin : List ℤ) (packed : ℕ) : Bool :=
  (List.range (h - 3)).all fun d =>
    decide (((readCoeff row (d + 4) - readCoeff origin (d + 4) : ℤ) : R₈) =
      boundaryFourBit (packed.testBit d))

def boundaryAffineRowsAgree (h : ℕ) (k : ℕ → Bool) (base : ℕ) (columns : List ℕ) : Bool :=
  let origin := boundaryComputedRow h k (fun _ => false)
  boundaryRowAgrees h origin [] base &&
    (List.range (h - 1)).all fun i =>
      boundaryRowAgrees h (boundaryComputedRow h k (boundarySingletonFlip i)) origin ((columns[i]?).getD 0)

private def excludesExactCubic (h : ℕ) (k : ℕ → Bool) (mask : ℕ) : Bool :=
  let row := boundaryComputedRow h k mask.testBit
  (readCoeff row 3 == 0) || (List.range (h - 3)).any fun d => readCoeff row (d + 4) != 0

private theorem rowAgrees_at {h : ℕ} {row origin : List ℤ} {packed : ℕ}
    (hh : boundaryRowAgrees h row origin packed = true) (d : ℕ) (hd : d < h - 3) :
    ((readCoeff row (d + 4) - readCoeff origin (d + 4) : ℤ) : R₈) =
      boundaryFourBit (packed.testBit d) :=
  of_decide_eq_true (List.all_eq_true.mp hh d (List.mem_range.mpr hd))

theorem boundaryMatch_packed_prediction (h : ℕ) (k : ℕ → Bool) (base mask : ℕ) (columns : List ℕ)
    (hlen : columns.length = h - 1) (hm : mask < 2 ^ (h - 1))
    (hag : boundaryAffineRowsAgree h k base columns = true) (d : ℕ) (hd : d < h - 3) :
    ((signed (fiberWord h k mask.testBit) 0 (2 * h + 1)).coeff (d + 4) : R₈) =
      boundaryFourBit ((boundaryPredict columns base mask).testBit d) := by
  obtain ⟨hbase, hcols⟩ := Bool.and_eq_true_iff.mp hag
  have hdegree : d + 4 ≤ h := by omega
  have hb := rowAgrees_at hbase d hd
  simp only [readCoeff, List.getElem?_nil, Option.getD_none, sub_zero,
    computedRow_coeff _ _ _ _ hdegree] at hb
  rw [coeff_affine h k _ (Nat.testBit_lt_two_pow hm), predict_coeff, hlen, hb]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hcol := rowAgrees_at (List.all_eq_true.mp hcols i
    (List.mem_range.mpr (Finset.mem_range.mp hi))) d hd
  simp only [readCoeff, computedRow_coeff _ _ _ _ hdegree, Int.cast_sub] at hcol
  rw [hb] at hcol
  rw [hcol]

private theorem exclusion_from_certificate (h : ℕ) (k : ℕ → Bool) (base mask : ℕ)
    (columns : List ℕ) (hm : mask < 2 ^ (h - 1))
    (hfit : columns.length = h - 1 ∧ base < 2 ^ (h - 3) ∧
      columns.all (fun c => decide (c < 2 ^ (h - 3))) = true)
    (hag : boundaryAffineRowsAgree h k base columns = true)
    (htest : (survivors columns base).all (excludesExactCubic h k) = true)
    (hh : 3 ≤ h) (hd : (signed (fiberWord h k mask.testBit) 0 (2 * h + 1)).natDegree ≤ 3) :
    (signed (fiberWord h k mask.testBit) 0 (2 * h + 1)).coeff 3 = 0 := by
  obtain ⟨hlen, hbase, hcols⟩ := hfit
  have hres_lt := boundaryPredict_lt (h - 3) columns base mask hbase
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp hcols c hc))
  have hres : boundaryPredict columns base mask = 0 := by
    apply Nat.eq_of_testBit_eq
    intro d
    rw [Nat.zero_testBit]
    by_cases hdegree : d < h - 3
    · have hzero : (signed (fiberWord h k mask.testBit) 0 (2 * h + 1)).coeff (d + 4) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have H := boundaryMatch_packed_prediction h k base mask columns hlen hm hag d hdegree
      rw [hzero, Int.cast_zero] at H
      have hbit : ∀ b : Bool, 0 = boundaryFourBit b → b = false := by decide
      exact hbit _ H
    · exact Nat.testBit_lt_two_pow (hres_lt.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
  have hmem : mask ∈ survivors columns base := (mem_survivors columns base mask).mpr
    ⟨by simpa only [hlen] using hm, hres⟩
  have hexact := List.all_eq_true.mp htest mask hmem
  unfold excludesExactCubic at hexact
  rcases Bool.or_eq_true_iff.mp hexact with hc | hc
  · simpa [readCoeff, computedRow_coeff _ _ _ _ hh] using hc
  · obtain ⟨d, hm', hc'⟩ := List.any_eq_true.mp hc
    have hdeg : d + 4 ≤ h := by have := List.mem_range.mp hm'; omega
    have hzero : (signed (fiberWord h k mask.testBit) 0 (2 * h + 1)).coeff (d + 4) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    simp [readCoeff, computedRow_coeff _ _ _ _ hdeg, hzero] at hc'

private structure BoundaryCertificate where
  mismatch : ℕ
  base : ℕ
  columns : List ℕ

private def fitsHighRows (h : ℕ) (certificate : BoundaryCertificate) : Prop :=
  certificate.columns.length = h - 1 ∧ certificate.base < 2 ^ (h - 3) ∧
    certificate.columns.all (fun c => decide (c < 2 ^ (h - 3))) = true

private instance (h : ℕ) (certificate : BoundaryCertificate) :
    Decidable (fitsHighRows h certificate) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def boundaryLabelMismatch (h : ℕ) (a b c : Bool) (e : ℕ) : Bool :=
  decide (defectBit a b c (e + 1) + (if e + 1 = h then 1 else 0) = 1)

private theorem pack_sign_bits (z : ℕ → Bool) (n : ℕ) :
    ∃ m < 2 ^ n, ∀ i < n, m.testBit i = z i := by
  induction n generalizing z with
  | zero => exact ⟨0, by decide, fun i h => by omega⟩
  | succ n ih =>
      obtain ⟨m, hm, hbits⟩ := ih (fun i => z (i + 1))
      refine ⟨2 * m + bit (z 0), ?_, ?_⟩
      · have hbit : bit (z 0) ≤ 1 := by cases z 0 <;> decide
        rw [pow_succ]
        omega
      · intro i hi
        cases i with
        | zero =>
            rw [Nat.testBit_zero]
            cases z 0 <;> simp [bit, Nat.add_mod]
        | succ i =>
            have hdiv : (2 * m + bit (z 0)) / 2 = m := by
              cases z 0
              · simp [bit]
              · change (2 * m + 1) / 2 = m
                omega
            have hshift := Nat.testBit_div_two_pow (n := 1) (2 * m + bit (z 0)) i
            rw [pow_one, hdiv] at hshift
            exact hshift.symm.trans (hbits i (by omega))

private theorem signed_congr_edges (s t : ℕ → ℤ) (n : ℕ) (h : ∀ e < n - 1, s e = t e) :
    (signed s 0 n : ℤ[X]) = signed t 0 n := by
  ext d
  rw [signed_coeff_eq_sum_matchings, signed_coeff_eq_sum_matchings]
  exact Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun e he => by
    have hedge := ((mem_matchings _ _ _).mp hM).2.1 e he
    simp [h e (by omega)]

theorem boundaryFiber_of_decoded (s : ℕ → ℤ) (K : ℕ) (a b c : Bool) (hK : 1 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K a b c)
    (hcenter : s (halfSize K - 2) = 1)
    (q : ℕ) (hq : ∀ e : Fin (halfSize K - 1), q.testBit e = boundaryLabelMismatch (halfSize K - 1) a b c e) :
    ∃ mask < 2 ^ (halfSize K - 2), matchingPolynomial s K =
      signed (fiberWord (halfSize K - 1) q.testBit mask.testBit) 0 (2 * (halfSize K - 1) + 1) := by
  let h := halfSize K - 1
  have hpos : 0 < halfSize K := pow_pos (by decide) _
  have hpow : 2 ^ K = 2 * h + 2 := by have := dyadicSize K hK; dsimp [h]; omega
  have hcenter' : s (h - 1) = 1 := by
    simpa only [h, Nat.sub_sub, Nat.reduceAdd] using hcenter
  have hsign (e : ℕ) (he : e < 2 * h) : s e = 1 ∨ s e = -1 := hs e (by omega)
  let z : ℕ → Bool := fun e => decide (s e = -1)
  obtain ⟨mask, hm, hbits⟩ := pack_sign_bits z (h - 1)
  have hbits' (e : ℕ) (he : e < h) : mask.testBit e = z e := by
    by_cases hne : e < h - 1
    · exact hbits e hne
    · have he' : e = h - 1 := by omega
      rw [he', Nat.testBit_lt_two_pow hm]
      simp [z, hcenter']
  have hmis (e : ℕ) (he : e < h) :
      (if s e = s (mirror h e) then 0 else 1 : ZMod 2) =
        defectBit a b c (e + 1) + (if e + 1 = h then 1 else 0) := by
    have H := correctedMismatch_eq_defectBit_of_mod_four_label s K a b c hK hs hl e he
    unfold correctedMismatch at H
    rw [show 2 ^ K - 3 - e = mirror h e by unfold mirror; omega] at H
    have hcancel : ∀ u v t : ZMod 2, u + t = v → u = v + t := by decide
    exact hcancel _ _ _ H
  have hright (e : ℕ) (he : e < h) : z (mirror h e) = (z e ^^ q.testBit e) := by
    rw [hq ⟨e, he⟩]
    have hbit : boundaryLabelMismatch h a b c e = decide (s e ≠ s (mirror h e)) := by
      unfold boundaryLabelMismatch
      rw [← hmis e he]
      by_cases hf : s e = s (mirror h e) <;> simp [hf]
    rw [hbit]
    rcases hsign e (by omega) with h₁ | h₁ <;>
      rcases hsign (mirror h e) (by unfold mirror; omega) with h₂ | h₂ <;>
      simp [z, h₁, h₂]
  have hvertices : 2 ^ K - 1 = 2 * h + 1 := by omega
  refine ⟨mask, by simpa only [h, Nat.sub_sub, Nat.reduceAdd] using hm, ?_⟩
  rw [matchingPolynomial, hvertices]
  apply signed_congr_edges
  intro e he
  have he' : e < 2 * h := by omega
  have hf : fiberBit h q.testBit mask.testBit e = z e := by
    by_cases hel : e < h
    · simp [fiberBit, hel, hbits' e hel]
    · have her : mirror h e < h := by unfold mirror; omega
      have hrev : mirror h (mirror h e) = e := by unfold mirror; omega
      simpa [fiberBit, hel, hbits' _ her, hrev] using (hright (mirror h e) her).symm
  unfold fiberWord
  rw [hf]
  rcases hsign e he' with he'' | he'' <;> simp [z, he'']

/-- Ordinary mismatch masks, base residues, and singleton flip columns.
Bits in the last two fields are indexed by degree minus four. -/
private def boundaryCertificate (K : ℕ) (a b c : Bool) : BoundaryCertificate :=
  match K, a, b, c with
  | 4, false, false, false => ⟨64, 1, [4, 5, 1, 1, 5, 4]⟩
  | 4, false, false, true => ⟨94, 12, [4, 5, 11, 11, 5, 4]⟩
  | 4, false, true, false => ⟨115, 5, [4, 1, 5, 5, 1, 4]⟩
  | 4, false, true, true => ⟨109, 8, [4, 1, 15, 15, 1, 4]⟩
  | 4, true, false, false => ⟨63, 3, [12, 13, 3, 3, 13, 12]⟩
  | 4, true, false, true => ⟨33, 14, [12, 13, 9, 9, 13, 12]⟩
  | 4, true, true, false => ⟨12, 7, [12, 9, 7, 7, 9, 12]⟩
  | 4, true, true, true => ⟨18, 10, [12, 9, 13, 13, 9, 12]⟩
  | 5, false, false, false => ⟨16384, 16, [1036, 1289, 327, 342, 1308, 1048, 16, 16, 1048, 1308, 342, 327, 1289, 1036]⟩
  | 5, false, false, true => ⟨24094, 157, [1036, 1289, 2893, 2908, 1436, 1176, 144, 144, 1176, 1436, 2902, 2887, 1289, 1036]⟩
  | 5, false, true, false => ⟨29491, 84, [1036, 269, 1347, 1362, 280, 1112, 80, 80, 1112, 284, 1366, 1351, 265, 1036]⟩
  | 5, false, true, true => ⟨27949, 217, [1036, 269, 3913, 3928, 408, 1240, 208, 208, 1240, 412, 3926, 3911, 265, 1036]⟩
  | 5, true, false, false => ⟨16383, 50, [3076, 3329, 837, 852, 3476, 3216, 48, 48, 3224, 3484, 854, 839, 3337, 3084]⟩
  | 5, true, false, true => ⟨8673, 191, [3076, 3329, 2383, 2398, 3348, 3088, 176, 176, 3096, 3356, 2390, 2375, 3337, 3084]⟩
  | 5, true, true, false => ⟨3276, 118, [3076, 2309, 1857, 1872, 2448, 3280, 112, 112, 3288, 2460, 1878, 1863, 2313, 3084]⟩
  | 5, true, true, true => ⟨4818, 251, [3076, 2309, 3403, 3418, 2320, 3152, 240, 240, 3160, 2332, 3414, 3399, 2313, 3084]⟩
  | _, _, _, _ => ⟨0, 0, []⟩

private def certificateValid (K : ℕ) (a b c : Bool) : Prop :=
  let h := halfSize K - 1
  let v := boundaryCertificate K a b c
  (∀ e : Fin h, v.mismatch.testBit e = boundaryLabelMismatch h a b c e) ∧
    fitsHighRows h v ∧ boundaryAffineRowsAgree h v.mismatch.testBit v.base v.columns = true ∧
    (survivors v.columns v.base).all (excludesExactCubic h v.mismatch.testBit) = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 5000000 in
private theorem certificates_four (a b c : Bool) : certificateValid 4 a b c := by
  cases a <;> cases b <;> cases c <;>
    exact ⟨by decide, by decide, by decide_cbv, by decide_cbv⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 5000000 in
private theorem certificates_five (a b c : Bool) : certificateValid 5 a b c := by
  cases a <;> cases b <;> cases c <;>
    exact ⟨by decide, by decide, by decide_cbv, by decide_cbv⟩

private theorem normalized_coeff_three_zero (s : ℕ → ℤ) (K : ℕ) (hK : K = 4 ∨ K = 5)
    (hs : EdgeSigns s K) (hcenter : s (halfSize K - 2) = 1)
    (hd : (matchingPolynomial s K).natDegree ≤ 3) :
    (matchingPolynomial s K).coeff 3 = 0 := by
  have hK' : 4 ≤ K := by omega
  have hh : 3 ≤ halfSize K - 1 := by rcases hK with rfl | rfl <;> decide
  obtain ⟨a, b, c, hl, _⟩ := eight_residue_partition s K hK' hs hd
  have H : certificateValid K a b c := by
    rcases hK with rfl | rfl
    · exact certificates_four a b c
    · exact certificates_five a b c
  obtain ⟨hmismatch, hfit, hagree, hexact⟩ := H
  let v := boundaryCertificate K a b c
  obtain ⟨mask, hmask, heq⟩ :=
    boundaryFiber_of_decoded s K a b c (by omega) hs hl hcenter v.mismatch hmismatch
  rw [heq] at hd ⊢
  apply exclusion_from_certificate (halfSize K - 1) v.mismatch.testBit v.base mask v.columns
    (by simpa only [Nat.sub_sub, Nat.reduceAdd] using hmask) hfit hagree hexact hh hd

private theorem normalized_degree_le_two (s : ℕ → ℤ) (K : ℕ) (hK : K = 4 ∨ K = 5)
    (hs : EdgeSigns s K) (hcenter : s (halfSize K - 2) = 1)
    (hd : (matchingPolynomial s K).natDegree ≤ 3) :
    (matchingPolynomial s K).natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd'
  by_cases h : d = 3
  · rw [h]
    exact normalized_coeff_three_zero s K hK hs hcenter hd
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- At both boundary sizes, a signed word of degree at most three has degree
at most two. The finite checks cover all eight decoded labels at each size. -/
theorem degree_le_two_at_four_or_five (s : ℕ → ℤ) (K : ℕ) (hK : K = 4 ∨ K = 5)
    (hs : EdgeSigns s K) (hd : (matchingPolynomial s K).natDegree ≤ 3) :
    (matchingPolynomial s K).natDegree ≤ 2 := by
  have hindex : halfSize K - 2 < 2 ^ K - 2 := by rcases hK with rfl | rfl <;> decide
  rcases hs _ hindex with hp | hn
  · exact normalized_degree_le_two s K hK hs hp hd
  · let t : ℕ → ℤ := fun i => -s i
    have ht : EdgeSigns t K := by
      intro e he
      rcases hs e he with h | h <;> simp [t, h]
    have hp' : t (halfSize K - 2) = 1 := by simp [t, hn]
    have heq : matchingPolynomial t K = (matchingPolynomial s K).comp (-X) :=
      (signed_comp_neg_X s 0 (2 ^ K - 1)).symm
    have hdeg : (matchingPolynomial t K).natDegree = (matchingPolynomial s K).natDegree := by
      rw [heq, natDegree_comp]
      simp
    rw [← hdeg]
    exact normalized_degree_le_two t K hK ht hp' (hdeg ▸ hd)

end BlattnerAffine

end
