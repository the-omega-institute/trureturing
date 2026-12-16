/- GID: D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.LaurentSeries]
   utility: none
   digest: Ding’s original modulus-nine series has least homogeneous 2-Mahler order twenty-two. -/

import D5.S1.Recurrence.DingOriginalIndicator.ANineMahlerCertificateData
import D5.S1.Recurrence.DingOriginalIndicator.AEightMahlerOrder

/-! Ding, arXiv:2612.17056v2, (10.1) and §13, Question 5 at modulus nine. -/

open scoped BigOperators Matrix LaurentSeries
open Matrix

namespace D5.S1.Recurrence.DingOriginalIndicator.ANine

open CertificateData
open AEight (sumRow map_sumRow sumRow_mulVec vector_get_ofFn
  lowerTerms lowerFactor upperFactor lowerFactor_triangular upperFactor_triangular sparse_mul
  coeff_poly_mul_of_degree_le_three argument argument_eq)
open DingDualIndicator
open AFive (rationalOrders rational_order_iff)
open AFour (signedMinors signedMinors_mul det_ne_zero_of_evaluation rational_det_of_modular)

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ
private abbrev F := ZMod 101
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
private abbrev source : ℕ → ℕ := (sourceSolution 9).val

/-- The generating function of the original Ding sequence at modulus nine. -/
def aNineSeries : PowerSeries ℚ := indicatorSeries (sourceSolution 9).val

-- The seed is followed by the pairs for (1,0), …, (1,8), (3,1), (6,1).
-- The last entry stores the first value when it is divisible by nine.
private def evenRows : Fin 24 → List (Fin 24)
  | 0 => [0]
  | 1 => [17]
  | 2 => [17, 18]
  | 3 => [1]
  | 4 => [1, 2]
  | 5 => [3]
  | 6 => [3, 4]
  | 7 => [5]
  | 8 => [5, 6]
  | 9 => [7]
  | 10 => [7, 8]
  | 11 => [9]
  | 12 => [9, 10]
  | 13 => [11]
  | 14 => [11, 12]
  | 15 => [13]
  | 16 => [13, 14]
  | 17 => [15]
  | 18 => [15, 16]
  | 19 => [19]
  | 20 => [19, 20]
  | 21 => [21]
  | 22 => [21, 22]
  | 23 => [23]
  | _ => []

private def oddRows : Fin 24 → List (Fin 24)
  | 0 => []
  | 1 => [1, 2]
  | 2 => [2]
  | 3 => [0]
  | 4 => [0]
  | 5 => [15, 16]
  | 6 => [16]
  | 7 => [7, 8]
  | 8 => [8]
  | 9 => [21, 22]
  | 10 => [22]
  | 11 => [3, 4]
  | 12 => [4]
  | 13 => [13, 14]
  | 14 => [14]
  | 15 => [19, 20]
  | 16 => [20]
  | 17 => [9, 10]
  | 18 => [10]
  | 19 => [11, 12]
  | 20 => [12]
  | 21 => [5, 6]
  | 22 => [6]
  | 23 => [17, 18, 23, 23]
  | _ => []

private def initial (i : Fin 24) : ℕ := if i = 0 then 1 else 0

private def admissible (r s : Fin 9) : Prop :=
  r = 0 ∨ r.val % 3 ≠ 0 ∨ s.val % 3 ≠ 0

private def unitInverse (r : Fin 9) : Fin 9 :=
  ![0, 1, 5, 0, 7, 2, 0, 4, 8] r

-- Normalize by the first unit, or by the second unit in the two exceptional classes.
private def block (r s : Fin 9) : Fin 12 :=
  if r = 0 then 11
  else if r.val % 3 ≠ 0 then Fin.ofNat 12 (s * unitInverse r).val
  else if r * unitInverse s = 3 then 9 else 10

private def evenBlock (k : Fin 12) : Fin 12 :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10, 11] k

private def oddBlock (k : Fin 12) : Fin 12 :=
  ![0, 5, 10, 3, 8, 9, 6, 2, 11, 7, 4, 11] k

private def place (k : Fin 12) (u v : ℕ) (i : Fin 24) : ℕ :=
  if k = 11 then if i = 23 then u else 0
  else if i.val = 1 + 2*k.val then u else if i.val = 2 + 2*k.val then v else 0

set_option maxHeartbeats 6000000 in
-- Check each destination coordinate for both digits and each source block.
private theorem place_routes (k : Fin 12) (u v : ℕ) :
    let w := if k = 11 then u+u else u+v
    place (evenBlock k) u w = (fun i => sumRow (evenRows i) (place k u v)) ∧
      place (oddBlock k) w v = (fun i => sumRow (oddRows i) (place k u v)) := by
  fin_cases k <;> constructor <;>
    (funext i; fin_cases i <;>
      norm_num [evenBlock, oddBlock, place, sumRow, evenRows, oddRows])

private def residue (u : ℕ) : Fin 9 := Fin.ofNat 9 u

private theorem residue_add (u v : ℕ) : residue (u+v) = residue u + residue v :=
  Fin.ext (Nat.add_mod u v 9)

private theorem residue_eq_zero (u : ℕ) : residue u = 0 ↔ 9 ∣ u :=
  Fin.ext_iff.trans Nat.dvd_iff_mod_eq_zero.symm

private def next (u v : ℕ) : ℕ := if 9 ∣ u then u+u else u+v

private theorem residue_next (u v : ℕ) :
    residue (next u v) = if residue u = 0 then 0 else residue u + residue v := by
  by_cases h : residue u = 0
  · rw [next, ite_eq_left ((residue_eq_zero u).mp h), residue_add, ite_eq_left h, h, zero_add]
  · rw [next, ite_eq_right (mt (residue_eq_zero u).mpr h), residue_add, ite_eq_right h]

private theorem block_routes : ∀ r s : Fin 9, admissible r s →
    let w := if r = 0 then 0 else r+s
    (admissible r w ∧ admissible w s) ∧
      (block r w = evenBlock (block r s) ∧ block w s = oddBlock (block r s)) := by
  unfold admissible
  decide +kernel

private theorem block_divisible : ∀ r s : Fin 9, block r s = 11 ↔ r = 0 := by
  decide +kernel

private def pairState (u v : ℕ) : Fin 24 → ℕ :=
  place (block (residue u) (residue v)) u v

private theorem pair_digits (u v : ℕ) (h : admissible (residue u) (residue v)) :
    pairState u (next u v) = (fun i => sumRow (evenRows i) (pairState u v)) ∧
      pairState (next u v) v = (fun i => sumRow (oddRows i) (pairState u v)) := by
  have routes := (block_routes _ _ h).2
  rw [← residue_next] at routes
  change place (block (residue u) (residue (next u v))) u (next u v) = _ ∧
    place (block (residue (next u v)) (residue v)) (next u v) v = _
  rw [routes.1, routes.2]
  have hw : (if block (residue u) (residue v) = 11 then u+u else u+v) = next u v := by
    rw [next, if_congr ((block_divisible _ _).trans (residue_eq_zero u)) rfl rfl]
  simpa only [hw, pairState] using place_routes (block (residue u) (residue v)) u v

private theorem source_even (n : ℕ) (hn : 0 < n) : source (2*n) = source n :=
  ((sourceSolution 9).property.2.2 n hn).1

private theorem source_odd (n : ℕ) (hn : 0 < n) :
    source (2*n+1) = next (source n) (source (n+1)) := by
  have h := ((sourceSolution 9).property.2.2 n hn).2
  change source (2*n+1) = source n + source (n + if 9 ∣ source n then 0 else 1) at h
  rw [h, next]
  split <;> simp [*]

private theorem source_one : source 1 = 1 := (sourceSolution 9).property.2.1

private theorem source_two : source 2 = 1 := (source_even 1 (by decide)).trans source_one

private theorem source_admissible (n : ℕ) (hn : 0 < n) :
    admissible (residue (source n)) (residue (source (n+1))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hbase : n = 1
    · subst n
      rw [source_one, show 1+1 = 2 by decide, source_two]
      unfold admissible
      decide +kernel
    have hm : 0 < n/2 := by omega
    have h := (block_routes _ _ (ih (n/2) (by omega) hm)).1
    rw [← residue_next, ← source_odd _ hm] at h
    by_cases he : n % 2 = 0
    · rw [← show 2*(n/2) = n by omega, source_even _ hm]
      exact h.1
    · rw [← show 2*(n/2)+1 = n by omega, show 2*(n/2)+1+1 = 2*(n/2+1) by omega,
        source_even _ (by omega)]
      exact h.2

private def digitVector (n : ℕ) : Fin 24 → ℕ :=
  if n = 0 then initial else pairState (source n) (source (n+1))

private theorem digit_even (n : ℕ) :
    digitVector (2*n) = fun i => sumRow (evenRows i) (digitVector n) := by
  by_cases hn : n = 0
  · subst n
    decide +kernel
  · rw [digitVector, ite_eq_right (by omega), source_even _ (by omega), source_odd _ (by omega),
      digitVector, ite_eq_right hn]
    exact (pair_digits _ _ (source_admissible n (by omega))).1

private theorem digit_odd (n : ℕ) :
    digitVector (2*n+1) = fun i => sumRow (oddRows i) (digitVector n) := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.mul_zero, Nat.zero_add, digitVector, one_ne_zero, ite_false, ite_true,
      source_one, source_two, Nat.reduceAdd]
    decide +kernel
  · rw [digitVector, ite_eq_right (by omega), show 2*n+1+1 = 2*(n+1) by omega,
      source_even _ (by omega), source_odd _ (by omega), digitVector, ite_eq_right hn]
    exact (pair_digits _ _ (source_admissible n (by omega))).2

private def outputRows : List (Fin 24) := [1,3,5,7,9,11,13,15,17,19,21,23]

set_option maxHeartbeats 1000000 in
-- Check the output on each source block, including the divisible state.
private theorem digit_read (n : ℕ) : source n = sumRow outputRows (digitVector n) := by
  by_cases h : n = 0
  · subst n
    rw [show source 0 = 0 from (sourceSolution 9).property.1]
    decide +kernel
  · rw [digitVector, ite_eq_right h, pairState]
    generalize block (residue (source n)) (residue (source (n+1))) = k
    fin_cases k <;> norm_num [place, outputRows, sumRow]


private def raw (i : Fin 24) : Series :=
  PowerSeries.mk fun n => (digitVector n i : ℚ)

private theorem raw_recurrence (i : Fin 24) :
    raw i = sumRow (evenRows i) (twice ∘ raw) +
      PowerSeries.X * sumRow (oddRows i) (twice ∘ raw) := by
  have h (row : List (Fin 24)) :
      ∀ n, PowerSeries.coeff n (sumRow row raw) =
        (↑(sumRow row (digitVector n)) : ℚ) := by
    intro n
    rw [map_sumRow (PowerSeries.coeff n)]
    change _ = (Nat.castAddMonoidHom ℚ) (sumRow row (digitVector n))
    rw [map_sumRow (Nat.castAddMonoidHom ℚ)]
    congr 1
    funext j
    exact PowerSeries.coeff_mk _ _
  ext n
  rw [← map_sumRow twice (evenRows i), ← map_sumRow twice (oddRows i)]
  simp only [map_add, AFive.coeff_shifted, twice, expand, PowerSeries.coeff_expand, h]
  rw [raw, PowerSeries.coeff_mk]
  by_cases he : n % 2 = 0
  · simp only [show 2 ∣ n by omega, ite_true, he, zero_ne_one, ite_false, add_zero]
    rw [← congrFun (digit_even (n/2)) i, show 2*(n/2) = n by omega]
  · simp only [show ¬ 2 ∣ n by omega, ite_false, show n % 2 = 1 by omega, ite_true, zero_add]
    rw [← congrFun (digit_odd (n/2)) i, show 2*(n/2)+1 = n by omega]

private theorem raw_output : aNineSeries = sumRow outputRows raw := by
  ext n
  rw [aNineSeries, indicatorSeries, PowerSeries.coeff_mk, map_sumRow (PowerSeries.coeff n)]
  change (source n : ℚ) = _
  rw [digit_read]
  change (Nat.castAddMonoidHom ℚ) (sumRow outputRows (digitVector n)) = _
  rw [map_sumRow (Nat.castAddMonoidHom ℚ)]
  congr 1
  funext i
  change (digitVector n i : ℚ) = (PowerSeries.coeff n) (raw i)
  rw [raw, PowerSeries.coeff_mk]

-- The odd child produces the two exceptional coordinates from the even child's
-- complementary coordinates. At the following even child both comparisons persist.
private theorem delayed_digits (n : ℕ) :
    digitVector (n+1) 19 = digitVector n 14 ∧
    digitVector (n+1) 21 = digitVector n 8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n % 2 = 0
    · rw [← show 2*(n/2) = n by omega, digit_odd, digit_even]
      exact ⟨rfl, rfl⟩
    · rw [← show 2*(n/2)+1 = n by omega, show 2*(n/2)+1+1 = 2*(n/2+1) by omega]
      have hE := digit_even (n/2+1)
      have hO := digit_odd (n/2)
      obtain ⟨h19, h21⟩ := ih (n/2) (by omega)
      exact ⟨(congrFun hE 19).trans (h19.trans (congrFun hO 14).symm),
        (congrFun hE 21).trans (h21.trans (congrFun hO 8).symm)⟩

private theorem raw_delayed :
    raw 19 = PowerSeries.X * raw 14 ∧ raw 21 = PowerSeries.X * raw 8 := by
  refine ⟨?_, ?_⟩ <;> ext n <;> cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, raw, PowerSeries.constantCoeff_mk]
    decide +kernel
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [raw, PowerSeries.coeff_mk, Nat.cast_inj]
    first | exact (delayed_digits n).1 | exact (delayed_digits n).2

private def keep (i : Fin 22) : Fin 24 :=
  if i.val < 19 then Fin.ofNat 24 i.val
  else if i.val = 19 then 20 else Fin.ofNat 24 (i.val + 2)

private def insertCoord (i : Fin 24) : Fin 22 :=
  match i.val with
  | 19 => 14
  | 20 => 19
  | 21 => 8
  | 22 => 20
  | 23 => 21
  | n => Fin.ofNat 22 n

private def dropped (i : Fin 24) : Prop := i = 19 ∨ i = 21

private instance (i : Fin 24) : Decidable (dropped i) :=
  inferInstanceAs (Decidable (i = 19 ∨ i = 21))

private theorem keep_insertCoord : ∀ i, ¬ dropped i → keep (insertCoord i) = i := by
  unfold dropped
  decide +kernel

private def insertion {R : Type*} [CommRing R] (x : R) : Matrix (Fin 24) (Fin 22) R :=
  of fun i j => if j = insertCoord i then (if dropped i then x else 1) else 0

private theorem insertion_mulVec {R : Type*} [CommRing R] (x : R) (u : Fin 22 → R)
    (i : Fin 24) :
    (insertion x *ᵥ u) i = (if dropped i then x else 1) * u (insertCoord i) := by
  simp [insertion, mulVec, dotProduct, ite_mul]

private def coordinates (i : Fin 22) : Series := raw (keep i)

private theorem raw_insertion : raw = insertion (PowerSeries.X : Series) *ᵥ coordinates := by
  funext i
  rw [insertion_mulVec]
  by_cases h : dropped i
  · rw [ite_eq_left h]
    obtain h | h := h
    · subst i
      exact raw_delayed.1
    · subst i
      exact raw_delayed.2
  · rw [ite_eq_right h, one_mul, coordinates, keep_insertCoord _ h]

private def transition {R : Type*} [CommRing R] (x : R) : Matrix (Fin 22) (Fin 22) R :=
  of fun i j =>
    sumRow (evenRows (keep i)) (fun k => insertion (x^2) k j) +
      x * sumRow (oddRows (keep i)) (fun k => insertion (x^2) k j)

private def output {R : Type*} [CommRing R] (x : R) : Fin 22 → R :=
  fun j => sumRow outputRows (fun k => insertion x k j)

private theorem map_insertion {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (i : Fin 24) (j : Fin 22) : f (insertion x i j) = insertion (f x) i j := by
  simp only [insertion, of_apply]
  split <;> simp_all [apply_ite f]

private theorem map_transition {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    (transition x).map f = transition (f x) := by
  funext i j
  simp only [transition, of_apply, Matrix.map_apply, map_add, map_mul,
    map_sumRow f, Function.comp_def, map_insertion, map_pow]

private theorem map_output {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f ∘ output x = output (f x) := by
  funext j
  simp only [output, Function.comp_apply, map_sumRow f, Function.comp_def, map_insertion]

private theorem series_output : aNineSeries = output PowerSeries.X ⬝ᵥ coordinates := by
  rw [raw_output, raw_insertion]
  exact (sumRow_mulVec _ _ _).symm

private theorem coordinates_recurrence :
    coordinates = transition (PowerSeries.X : Series) *ᵥ (twice ∘ coordinates) := by
  have h : twice ∘ raw = insertion (PowerSeries.X ^ 2 : Series) *ᵥ (twice ∘ coordinates) := by
    funext i
    rw [Function.comp_apply, raw_insertion, insertion_mulVec, map_mul, insertion_mulVec]
    congr 1
    split <;> simp [twice, expand, PowerSeries.expand_X]
  funext i
  rw [show coordinates i = raw (keep i) from rfl, raw_recurrence, h]
  symm
  let A := insertion (PowerSeries.X ^ 2 : Series)
  let u := twice ∘ coordinates
  change (∑ j, (sumRow (evenRows (keep i)) (fun k => A k j) +
    PowerSeries.X * sumRow (oddRows (keep i)) (fun k => A k j)) * u j) = _
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  change (fun j => sumRow (evenRows (keep i)) (fun k => A k j)) ⬝ᵥ u +
    PowerSeries.X * ((fun j => sumRow (oddRows (keep i)) (fun k => A k j)) ⬝ᵥ u) = _
  rw [sumRow_mulVec, sumRow_mulVec]


private def sample : ℕ → ℕ → Vector ℕ 24
  | 0, _ => Vector.ofFn initial
  | t+1, n =>
    let prev := sample t (n/2)
    let rows := if n % 2 = 0 then evenRows else oddRows
    Vector.ofFn fun i => sumRow (rows i) prev.get

private theorem sample_eq (t n : ℕ) (hn : n < 2 ^ t) : (sample t n).get = digitVector n := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    funext i
    change (Vector.ofFn initial)[i.val]'i.isLt = digitVector 0 i
    rw [Vector.getElem_ofFn]
    simp only [digitVector, ite_true]
  | succ t ih =>
    have hm : n/2 < 2^t := by rw [pow_succ] at hn; omega
    have hstep : (sample (t+1) n).get =
        fun i => sumRow ((if n % 2 = 0 then evenRows else oddRows) i) (sample t (n/2)).get := by
      funext i
      change (Vector.ofFn _)[i.val]'i.isLt = _
      exact Vector.getElem_ofFn i.isLt
    rw [hstep, ih _ hm]
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h, ← digit_even, show 2*(n/2) = n by omega]
    · rw [ite_eq_right h, ← digit_odd, show 2*(n/2)+1 = n by omega]

/-! The degree allowance is stable under taking either binary section after
multiplication by the transition. -/

private def cap (j : Fin 22) : ℕ := if j = 8 ∨ j = 14 then 2 else 1

private theorem cap_range (j : Fin 22) : 1 ≤ cap j ∧ cap j ≤ 2 := by
  unfold cap
  split <;> decide

private def delayDegree (i : Fin 24) : ℕ := if dropped i then 2 else 0

private theorem stable_rows : ∀ i : Fin 22, ∀ k : Fin 24,
    (k ∈ evenRows (keep i) → cap i + delayDegree k ≤ 2 * cap (insertCoord k)) ∧
    (k ∈ oddRows (keep i) → cap i + (1 + delayDegree k) ≤ 2 * cap (insertCoord k)) := by
  decide +kernel

private theorem row_degree (row : List (Fin 24)) (i j : Fin 22) (d : ℕ)
    (h : ∀ k ∈ row, cap i + (d + delayDegree k) ≤ 2 * cap (insertCoord k)) :
    ((Polynomial.X : Poly)^d *
      sumRow row (fun k => insertion ((Polynomial.X : Poly)^2) k j)).natDegree
      ≤ 2 * cap j - cap i := by
  unfold sumRow
  rw [← List.sum_map_mul_left]
  induction row with
  | nil => simp
  | cons k row ih =>
    rw [List.map_cons, List.sum_cons]
    apply Polynomial.natDegree_add_le_of_degree_le
    · by_cases hk : j = insertCoord k
      · subst j
        have hb := h k (List.mem_cons_self ..)
        by_cases hd : dropped k
        · simp only [insertion, of_apply, hd, ite_true]
          rw [← pow_add, Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
          simp only [delayDegree, hd, ite_true] at hb
          omega
        · simp only [insertion, of_apply, hd, ite_true, ite_false, mul_one,
            Polynomial.natDegree_pow, Polynomial.natDegree_X]
          simp only [delayDegree, hd, ite_false] at hb
          omega
      · simp [insertion, hk]
    · exact ih (fun l hl => h l (List.mem_cons_of_mem _ hl))

private theorem transition_degree (i j : Fin 22) :
    (transition (Polynomial.X : Poly) i j).natDegree ≤ 2 * cap j - cap i := by
  change (sumRow (evenRows (keep i)) (fun k => insertion ((Polynomial.X : Poly)^2) k j) +
    Polynomial.X * sumRow (oddRows (keep i)) (fun k => insertion ((Polynomial.X : Poly)^2) k j)
    ).natDegree ≤ 2 * cap j - cap i
  apply Polynomial.natDegree_add_le_of_degree_le
  · simpa only [pow_zero, one_mul] using
      row_degree (evenRows (keep i)) i j 0 (fun k hk => by
        simpa only [zero_add] using (stable_rows i k).1 hk)
  · simpa only [pow_one] using
      row_degree (oddRows (keep i)) i j 1 (fun k => (stable_rows i k).2)

set_option maxHeartbeats 3000000 in
-- Check pairwise distinctness of the 46 columns.
private theorem column_injective : Function.Injective coefficientColumn := by
  change ∀ i j : Fin 46, coefficientColumn i = coefficientColumn j → i = j
  decide +kernel

set_option maxHeartbeats 3000000 in
-- Check that every allowed monomial has a column.
private theorem column_cover : ∀ j : Fin 4 × Fin 22, j.1.val ≤ cap j.2 →
    ∃ i : Fin 46, coefficientColumn i = j := by
  decide +kernel

/-! The coefficient minor uses these 46 monomials and the indicated sample indices. -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Recompute each stored coefficient row from the binary digit recurrence.
private theorem sampleRows_eq (n : Fin 93) :
    sampleRows.get n = Vector.ofFn (fun i => (sample 7 n.val).get (keep i)) := by
  fin_cases n <;> decide +kernel

private theorem testIndex_lt (i : Fin 46) : testIndex i < 93 := by
  fin_cases i <;> decide +kernel

private def coefficientTest : Matrix (Fin 46) (Fin 46) ℕ :=
  of fun i j =>
    let (shift, coord) := coefficientColumn j
    if shift.val ≤ testIndex i then
      (sampleRows.get ⟨testIndex i - shift.val,
        lt_of_le_of_lt (Nat.sub_le ..) (testIndex_lt i)⟩).get coord
    else 0

private theorem coefficientTest_entry (i j : Fin 46) :
    (coefficientTest i j : ℚ) =
      if (coefficientColumn j).1.val ≤ testIndex i then
        PowerSeries.coeff (testIndex i - (coefficientColumn j).1.val)
          (coordinates (coefficientColumn j).2)
      else 0 := by
  simp only [coefficientTest, Matrix.of_apply]
  split_ifs
  · rw [sampleRows_eq]
    simp only [vector_get_ofFn, coordinates, raw, PowerSeries.coeff_mk]
    have h := sample_eq 7 (testIndex i - (coefficientColumn j).1.val) (by
      have := testIndex_lt i
      omega)
    exact congrArg (Nat.cast : ℕ → ℚ) (congrFun h (keep (coefficientColumn j).2))
  · simp

-- The checked factor product and the pivot sign determine the original determinant.
private theorem det_of_factors {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (perm : Equiv.Perm (Fin m)) (lower : Array (List (Fin m × ℕ))) (upper : Array (Array ℕ))
    (d : F)
    (hd : (↑(↑(Equiv.Perm.sign perm) : ℤ) : F) * d =
      (List.ofFn fun i : Fin m => lowerFactor lower i i).prod *
        (List.ofFn fun i : Fin m => upperFactor upper i i).prod)
    (he : ∀ i : Fin m, (List.finRange m).all (fun j => decide (
        ((lowerTerms lower i).map fun t => (t.2 : F) * upperFactor upper t.1 j).sum =
          A (perm i) j)) = true) :
    A.det = d := by
  have heq : lowerFactor lower * upperFactor upper = A.submatrix perm id := by
    funext i j
    rw [Matrix.mul_apply]
    change (∑ k, (((lowerTerms lower i).map fun t =>
      if k = t.1 then (t.2 : F) else 0).sum) * upperFactor upper k j) = _
    rw [sparse_mul]
    exact of_decide_eq_true (List.all_eq_true.mp (he i) j (by simp))
  have h := congrArg Matrix.det heq
  rw [det_mul, det_of_isLowerTriangular _ (lowerFactor_triangular lower),
    det_of_isUpperTriangular (upperFactor_triangular upper), det_permute] at h
  rw [← Fin.prod_ofFn, ← Fin.prod_ofFn] at h
  have hsign : IsUnit (↑(↑(Equiv.Perm.sign perm) : ℤ) : F) :=
    (Equiv.Perm.sign perm).isUnit.map (Int.castRingHom F)
  exact mul_left_cancel₀ hsign.ne_zero (h.symm.trans hd.symm)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Verify the sparse matrix product against the source-bound coefficient minor.
private theorem coefficient_det :
    (coefficientTest.map (Nat.castRingHom F)).det = 62 := by
  apply det_of_factors _ coefficientPerm coefficientLower coefficientUpper
  · simp only [coefficientPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
    decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

private theorem bounded_relation_zero (p : Fin 22 → Poly)
    (hdegree : ∀ i, (p i).natDegree ≤ cap i) (hp : (emb ∘ p) ⬝ᵥ coordinates = 0) : p = 0 := by
  let A := coefficientTest.map (Nat.castRingHom ℚ)
  let v : Fin 46 → ℚ := fun j => (p (coefficientColumn j).2).coeff (coefficientColumn j).1.val
  have hA : A.det ≠ 0 := rational_det_of_modular _ (by rw [coefficient_det]; decide +kernel)
  have hAv : A *ᵥ v = 0 := by
    funext i
    let n := testIndex i
    let summand (j : Fin 4 × Fin 22) : ℚ :=
      (p j.2).coeff j.1.val * if j.1.val ≤ n then
        PowerSeries.coeff (n - j.1.val) (coordinates j.2) else 0
    have h := congrArg (PowerSeries.coeff n) hp
    have h3 (j : Fin 22) : (p j).natDegree ≤ 3 :=
      (hdegree j).trans ((cap_range j).2.trans (by decide))
    simp only [dotProduct, Function.comp_apply, map_zero, map_sum,
      coeff_poly_mul_of_degree_le_three _ (h3 _)] at h
    have htotal : ∑ j, summand j = 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact h
    change (∑ j : Fin 46, (coefficientTest i j : ℚ) * v j) = 0
    simp only [v, coefficientTest_entry, mul_comm (ite _ _ _) (_ : ℚ)]
    change (∑ j : Fin 46, summand (coefficientColumn j)) = 0
    let e : Fin 46 ↪ Fin 4 × Fin 22 := ⟨coefficientColumn, column_injective⟩
    change (∑ j : Fin 46, summand (e j)) = 0
    rw [← Finset.sum_map, ← htotal]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hj' : cap j.2 < j.1.val := by
      by_contra! hc
      obtain ⟨k, hk⟩ := column_cover j hc
      exact hj (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hk⟩)
    dsimp [summand]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdegree _).trans_lt hj'), zero_mul]
  have hv : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hA hAv
  funext i
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ cap i
  · have h4 : n < 4 := by have := (cap_range i).2; omega
    obtain ⟨j, hj⟩ := column_cover (⟨n, h4⟩, i) hn
    have he := congrFun hv j
    simpa only [v, hj, Pi.zero_apply, Polynomial.coeff_zero] using he
  · rw [Pi.zero_apply, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hdegree i).trans_lt (by omega))

private theorem independent_coordinates (hdet : (transition (Polynomial.X : Poly)).det ≠ 0)
    (p : Fin 22 → Poly) (hp : (emb ∘ p) ⬝ᵥ coordinates = 0) : p = 0 := by
  suffices h : ∀ D : ℕ, ∀ r : Fin 22 → Poly, (∀ i, (r i).natDegree ≤ cap i + D) →
      (emb ∘ r) ⬝ᵥ coordinates = 0 → r = 0 by
    exact h (∑ i, (p i).natDegree) p (fun i => (Finset.single_le_sum
      (f := fun j : Fin 22 => (p j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_add_left _ _)) hp
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro r hr hrV
    by_cases hD : D = 0
    · exact bounded_relation_zero r (by simpa only [hD, add_zero] using hr) hrV
    let q := r ᵥ* transition (Polynomial.X : Poly)
    have hq (j : Fin 22) : (q j).natDegree ≤ 2 * cap j + D := by
      change (∑ i, r i * transition (Polynomial.X : Poly) i j).natDegree ≤ 2 * cap j + D
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      have h := Polynomial.natDegree_mul_le_of_le (hr i) (transition_degree i j)
      have hi := (cap_range i).2
      have hj := (cap_range j).1
      exact h.trans (by omega)
    have hqV : (emb ∘ q) ⬝ᵥ (twice ∘ coordinates) = 0 := by
      have hmap : emb ∘ q = (emb ∘ r) ᵥ* transition (PowerSeries.X : Series) := by
        funext i
        change emb ((r ᵥ* _) i) = _
        rw [RingHom.map_vecMul, map_transition]
        simp [emb]
      rwa [hmap, ← dotProduct_mulVec, ← coordinates_recurrence]
    have hs (k : Fin 2) : sectionPoly k ∘ q = 0 := by
      apply ih (D/2) (by omega) _ _ (section_relation (by decide) k q coordinates hqV)
      intro j
      change (sectionPoly k (q j)).natDegree ≤ cap j + D/2
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [coeff_sectionPoly]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have := hq j
      omega
    apply vecMul_eq_zero_of_det_ne_zero hdet
    change q = 0
    funext i
    exact eq_zero_of_sections (by decide) _ (fun k => congrFun (hs k) i)

private def observationRow {R : Type*} [CommRing R] (x : R) :
    (s : ℕ) → Fin (s + 1) → Vector R 22
  | 0, _ => Vector.ofFn (output x)
  | s+1, i => Fin.lastCases (Vector.ofFn (output (argument x (s+1))))
      (fun k => Vector.ofFn ((observationRow x s k).get ᵥ* transition (argument x s))) i

private irreducible_def observation {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    Matrix (Fin (s + 1)) (Fin 22) R := of fun i => (observationRow x s i).get

private theorem observation_last {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    observation x s (Fin.last s) = output (x^(2^s)) := by
  rw [observation_def]
  cases s <;> funext j <;>
    simp [observationRow, vector_get_ofFn, argument_eq]

private theorem observation_prefix {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    (observation x (s+1)).submatrix Fin.castSucc id =
      observation x s * transition (x^(2^s)) := by
  funext i j
  rw [observation_def x (s + 1), observation_def x s]
  simp [observationRow, vector_get_ofFn, argument_eq, Matrix.mul_apply,
    vecMul, dotProduct]

private theorem map_observation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) : (observation x s).map f = observation (f x) s := by
  induction s with
  | zero =>
    funext i j
    have e : i = Fin.last 0 := (Fin.eq_zero i).trans (Fin.eq_zero (Fin.last 0)).symm
    simp only [e, Matrix.map_apply, observation_last, pow_zero, pow_one]
    exact congrFun (map_output f x) j
  | succ s ih =>
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Matrix.map_apply, observation_last]
      rw [← map_pow]
      exact congrFun (map_output f (x^(2^(s+1)))) j
    · have h₁ := congrFun (congrFun (observation_prefix x s) k) j
      have h₂ := congrFun (congrFun (observation_prefix (f x) s) k) j
      change observation x (s+1) k.castSucc j = _ at h₁
      change observation (f x) (s+1) k.castSucc j = _ at h₂
      rw [Matrix.map_apply, h₁, h₂, RingHom.map_matrix_mul, ih, map_transition, map_pow]

private theorem dilate_coordinates (s : ℕ) : dilate s ∘ coordinates =
    transition ((PowerSeries.X : Series)^(2^s)) *ᵥ (dilate (s + 1) ∘ coordinates) := by
  funext i
  change (dilate s).toRingHom (coordinates i) = _
  rw [congrFun coordinates_recurrence i, RingHom.map_mulVec, map_transition]
  change (transition (dilate s PowerSeries.X) *ᵥ _) i = _
  rw [dilate_X]
  have h : (dilate s).toRingHom ∘ (twice ∘ coordinates) = dilate (s + 1) ∘ coordinates :=
    funext fun j => (dilate_succ s (coordinates j)).symm
  rw [h]

private theorem read_dilate (s : ℕ) :
    dilate s aNineSeries =
      output ((PowerSeries.X : Series)^(2^s)) ⬝ᵥ (dilate s ∘ coordinates) := by
  change (dilate s).toRingHom aNineSeries = _
  rw [series_output, RingHom.map_dotProduct, map_output]
  change output (dilate s PowerSeries.X) ⬝ᵥ _ = _
  rw [dilate_X]
  rfl

private theorem observation_series (s : ℕ) (i : Fin (s + 1)) :
    dilate i.val aNineSeries =
      observation (PowerSeries.X : Series) s i ⬝ᵥ (dilate s ∘ coordinates) := by
  induction s with
  | zero =>
    have e : i = Fin.last 0 := (Fin.eq_zero i).trans (Fin.eq_zero (Fin.last 0)).symm
    rw [e, observation_last]
    exact read_dilate 0
  | succ s ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [observation_last]
      exact read_dilate (s+1)
    · rw [show k.castSucc.val = k.val from rfl, ih k, dilate_coordinates s, dotProduct_mulVec]
      congr 1
      exact (congrFun (observation_prefix (PowerSeries.X : Series) s) k).symm

private theorem scalar_relation (s : ℕ) (p : Fin (s + 1) → Poly) :
    (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aNineSeries) =
      (emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s)) ⬝ᵥ (dilate s ∘ coordinates) := by
  rw [show (fun i : Fin (s + 1) => dilate i.val aNineSeries) =
    observation (PowerSeries.X : Series) s *ᵥ (dilate s ∘ coordinates) from
      funext (observation_series s), dotProduct_mulVec]
  congr 1
  funext i
  symm
  change emb ((p ᵥ* observation (Polynomial.X : Poly) s) i) = _
  rw [RingHom.map_vecMul, map_observation]
  simp [emb]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Check the sparse factorization of the constant transition.
private theorem constant_transition_mod : (transition (0 : F)).det = 1 := by
  apply det_of_factors _ constantPerm constantLower constantUpper
  · simp only [constantPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
    decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
private theorem transition_det_ne_zero : (transition (Polynomial.X : Poly)).det ≠ 0 := by
  refine det_ne_zero_of_evaluation _ (transition (0 : ℤ)) (transition (0 : F)) 0 ?_ ?_
    (by rw [constant_transition_mod]; decide +kernel)
  · rw [map_transition, map_transition, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero]
  · rw [map_transition, map_zero]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Check the sparse factorization at the last dilation argument modulo 101.
private theorem final_transition_mod : (transition (97 : F)).det = 51 := by
  apply det_of_factors _ finalPerm finalLower finalUpper
  · simp only [finalPerm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
    decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

private def storedRow (s i : ℕ) : Vector F 22 :=
  (observationSamples s).getD i (Vector.replicate 22 0)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
-- Check the final row of each level against the reduced output.
private theorem storedRow_last (s : Fin 22) :
    storedRow s.val s.val = Vector.ofFn (output (argument (2 : F) s.val)) := by
  fin_cases s <;> decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
-- Check each level from the immediately preceding stored level.
private theorem storedRow_step (s : Fin 21) :
    (List.finRange (s.val+1)).all (fun i => decide (
      storedRow (s.val+1) i.val =
        Vector.ofFn ((storedRow s.val i.val).get ᵥ* transition (argument (2 : F) s.val)))) =
      true := by
  fin_cases s <;> decide +kernel

private theorem storedRow_eq (s : ℕ) (hs : s < 22) (i : Fin (s + 1)) :
    observationRow (2 : F) s i = storedRow s i.val := by
  induction s with
  | zero =>
    have h := storedRow_last ⟨0, by decide⟩
    rw [show i.val = 0 from congrArg Fin.val (Fin.eq_zero i)]
    exact h.symm
  | succ s ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [observationRow, Fin.lastCases_last]
      exact (storedRow_last ⟨s+1, hs⟩).symm
    · rw [observationRow, Fin.lastCases_castSucc, ih (by omega)]
      exact (of_decide_eq_true (List.all_eq_true.mp
        (storedRow_step ⟨s, by omega⟩) k (by simp))).symm

private def storedObservation : Matrix (Fin 22) (Fin 22) F :=
  of fun i j => (storedRow 21 i.val).get j

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Check the sparse factorization of the first twenty-two observation rows.
private theorem observation_mod : (observation (2 : F) 21).det = 15 := by
  have h : observation (2 : F) 21 = storedObservation := by
    rw [observation_def]
    funext i j
    exact congrArg (fun r : Vector F 22 => r.get j) (storedRow_eq 21 (by decide) i)
  rw [h]
  apply det_of_factors _ observationPerm observationLower observationUpper
  · simp only [observationPerm]
    decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

private theorem observation_det_ne_zero : (observation (Polynomial.X : Poly) 21).det ≠ 0 := by
  refine det_ne_zero_of_evaluation _ (observation (2 : ℤ) 21) (observation (2 : F) 21) 2 ?_ ?_
    (by rw [observation_mod]; decide +kernel)
  · rw [map_observation, map_observation, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_ofNat]
  · rw [map_observation, map_ofNat]

private theorem final_transition_det_ne_zero :
    (transition ((Polynomial.X : Poly)^(2^21))).det ≠ 0 := by
  refine det_ne_zero_of_evaluation _ (transition ((2 : ℤ)^(2^21)))
    (transition ((2 : F)^(2^21))) 2 ?_ ?_ ?_
  · rw [map_transition, map_transition, map_pow, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, map_ofNat]
  · rw [map_transition, map_pow, map_ofNat]
  · rw [← argument_eq, show argument (2 : F) 21 = 97 by decide +kernel]
    have h : (-1 : F)^22 * ((observation (2 : F) 21).det * (transition (97 : F)).det) = 58 := by
      rw [observation_mod, final_transition_mod]
      decide +kernel
    intro hz
    rw [hz, mul_zero, mul_zero] at h
    exact (by decide : (0 : F) ≠ 58) h

set_option maxRecDepth 16000 in
/-- The coefficient of each dilation is the signed maximal minor deleting that row. -/
noncomputable def aNineOperator : Fin 23 → Polynomial ℚ :=
  signedMinors (observation (Polynomial.X : Poly) 22)

private theorem last_minor {R : Type*} [CommRing R] (x : R) :
    signedMinors (observation x 22) (Fin.last 22) =
      (-1 : R)^22 * ((observation x 21).det * (transition (x^(2^21))).det) := by
  rw [signedMinors, Fin.succAbove_last, observation_prefix, Matrix.det_mul]
  rfl

set_option maxRecDepth 16000 in
private theorem operator_spec :
    aNineOperator (Fin.last 22) ≠ 0 ∧
      (∑ i : Fin 23, (aNineOperator i : PowerSeries ℚ) * dilate i.val aNineSeries) = 0 := by
  constructor
  · rw [aNineOperator, last_minor]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mul_ne_zero observation_det_ne_zero final_transition_det_ne_zero)
  · have h : (emb ∘ aNineOperator) ⬝ᵥ (fun i => dilate i.val aNineSeries) = 0 := by
      rw [scalar_relation, aNineOperator, signedMinors_mul]
      simp [dotProduct, emb]
    simpa only [dotProduct, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] using h

private theorem independent_observations (p : Fin 22 → Poly)
    (hp : (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aNineSeries) = 0) : p = 0 := by
  rw [scalar_relation] at hp
  let q := p ᵥ* observation (Polynomial.X : Poly) 21
  have hd : (2 : ℕ)^21 ≠ 0 := pow_ne_zero _ (by decide)
  have hs (r : Fin (2^21)) : sectionPoly r ∘ q = 0 :=
    independent_coordinates transition_det_ne_zero _ (section_relation hd r q coordinates hp)
  apply vecMul_eq_zero_of_det_ne_zero observation_det_ne_zero
  funext i
  exact eq_zero_of_sections hd _ (fun r => congrFun (hs r) i)

private theorem exclude_lower (k : ℕ) (hk : k < 22)
    (h : HasHomogeneousMahlerOrder aNineSeries k) : False := by
  obtain ⟨p, hnz, hp⟩ := h
  let e : Fin (k+1) ↪ Fin 22 := Fin.castLEEmb (by omega)
  let q : Fin 22 → Poly := Function.extend e p 0
  have hq : (emb ∘ q) ⬝ᵥ (fun i => dilate i.val aNineSeries) = 0 := by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      have he (i : Fin (k+1)) : (e i).val = i.val := rfl
      simpa only [Function.comp_apply, q, e.injective.extend_apply, he, emb,
        Polynomial.coeToPowerSeries.ringHom_apply, dilate, expand]
        using hp
    · intro i _ hi
      have hq_i : q i = 0 :=
        Function.extend_apply' p (0 : Fin 22 → Poly) i (by simpa using hi)
      simp [Function.comp_apply, hq_i]
  have he := congrFun (independent_observations q hq) (e (Fin.last k))
  exact hnz ((e.injective.extend_apply p 0 (Fin.last k)).symm.trans he)

/-- Order twenty-two is attained by the signed-minor operator and is least over
polynomial and rational-function coefficients. -/
theorem ding_q5_a_nine :
    IsLeast (homogeneousMahlerOrders aNineSeries) 22 ∧
    aNineOperator (Fin.last 22) ≠ 0 ∧
    (∑ i : Fin 23, (aNineOperator i : PowerSeries ℚ) * dilate i.val aNineSeries) = 0 ∧
    IsLeast (rationalOrders aNineSeries) 22 := by
  have h : IsLeast (homogeneousMahlerOrders aNineSeries) 22 := by
    refine ⟨⟨aNineOperator, operator_spec⟩, ?_⟩
    intro k hk
    by_contra! hn
    exact exclude_lower k hn hk
  refine ⟨h, operator_spec.1, operator_spec.2, ?_⟩
  exact ⟨(rational_order_iff _ _).2 h.1, fun _ hk => h.2 ((rational_order_iff _ _).1 hk)⟩

end D5.S1.Recurrence.DingOriginalIndicator.ANine
