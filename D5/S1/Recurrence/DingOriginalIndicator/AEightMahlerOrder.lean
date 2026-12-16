/- GID: D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.LaurentSeries]
   utility: none
   digest: Ding’s original modulus-eight series has least homogeneous 2-Mahler order twenty-one. -/

import D5.S1.Recurrence.DingOriginalIndicator.AEightMahlerCertificateData
import D5.S1.Recurrence.DingOriginalIndicator.Transcendence
import D5.S1.Recurrence.DingDualIndicator.AFiveMahlerOrder

/-! Ding, arXiv:2612.17056v2, (10.1) and §13, Question 5 at modulus eight. -/

open scoped BigOperators Matrix LaurentSeries
open Matrix

namespace D5.S1.Recurrence.DingOriginalIndicator.AEight

open CertificateData
open DingDualIndicator
open AFive (rationalOrders rational_order_iff)
open AFour (signedMinors signedMinors_mul det_ne_zero_of_evaluation rational_det_of_modular)

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ
private abbrev F := ZMod 101
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
private abbrev source : ℕ → ℕ := (sourceSolution 8).val

/-- The generating function of the original Ding sequence at modulus eight. -/
def aEightSeries : PowerSeries ℚ := indicatorSeries (sourceSolution 8).val

-- The seed precedes the pairs for (1,0), …, (1,7), (2,1), (2,3), (4,1).
-- The final entry keeps only the first coordinate of the divisible state.
private def evenRows (i : Fin 24) : List (Fin 24) :=
  match i.val with
  | 0 => [0]
  | 1 => [15]
  | 2 => [15, 16]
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
  | 17 => [19]
  | 18 => [19, 20]
  | 19 => [17]
  | 20 => [17, 18]
  | 21 => [21]
  | 22 => [21, 22]
  | _ => [23]

private def oddRows (i : Fin 24) : List (Fin 24) :=
  match i.val with
  | 0 => []
  | 1 => [1, 2]
  | 2 => [2]
  | 3 => [0]
  | 4 => [0]
  | 5 => [13, 14]
  | 6 => [14]
  | 7 => [17, 18]
  | 8 => [18]
  | 9 => [9, 10]
  | 10 => [10]
  | 11 => [21, 22]
  | 12 => [22]
  | 13 => [5, 6]
  | 14 => [6]
  | 15 => [19, 20]
  | 16 => [20]
  | 17 => [3, 4]
  | 18 => [4]
  | 19 => [11, 12]
  | 20 => [12]
  | 21 => [7, 8]
  | 22 => [8]
  | _ => [15, 16, 23, 23]

def sumRow {R : Type*} [AddMonoid R] (row : List (Fin 24)) (v : Fin 24 → R) : R :=
  (row.map v).sum

private def initial (i : Fin 24) : ℕ := if i = 0 then 1 else 0

private def admissible (r s : Fin 8) : Prop :=
  r = 0 ∨ r.val % 2 = 1 ∨ s.val % 2 = 1

-- Each odd residue modulo eight is its own inverse. When the first residue
-- is even, normalize by the odd second residue and group its unit orbit.
private def block (r s : Fin 8) : Fin 12 :=
  if r = 0 then 11
  else if r.val % 2 = 1 then Fin.ofNat 12 (r*s).val
  else if (r*s).val = 4 then 10
  else if (r*s).val = 2 then 8 else 9

private def evenBlock (k : Fin 12) : Fin 12 :=
  ![1,2,3,4,5,6,7,0,9,8,10,11] k

private def oddBlock (k : Fin 12) : Fin 12 :=
  ![0,8,6,10,4,9,2,11,3,7,5,11] k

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

private def residue (u : ℕ) : Fin 8 := Fin.ofNat 8 u

private theorem residue_add (u v : ℕ) : residue (u+v) = residue u + residue v :=
  Fin.ext (Nat.add_mod u v 8)

private theorem residue_eq_zero (u : ℕ) : residue u = 0 ↔ 8 ∣ u :=
  Fin.ext_iff.trans Nat.dvd_iff_mod_eq_zero.symm

private def next (u v : ℕ) : ℕ := if 8 ∣ u then u+u else u+v

private theorem residue_next (u v : ℕ) :
    residue (next u v) = if residue u = 0 then 0 else residue u + residue v := by
  by_cases h : residue u = 0
  · rw [next, ite_eq_left ((residue_eq_zero u).mp h), residue_add, ite_eq_left h, h, zero_add]
  · rw [next, ite_eq_right (mt (residue_eq_zero u).mpr h), residue_add, ite_eq_right h]

private theorem block_routes : ∀ r s : Fin 8, admissible r s →
    let w := if r = 0 then 0 else r+s
    (admissible r w ∧ admissible w s) ∧
      (block r w = evenBlock (block r s) ∧ block w s = oddBlock (block r s)) := by
  unfold admissible
  decide +kernel

private theorem block_divisible : ∀ r s : Fin 8, block r s = 11 ↔ r = 0 := by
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
  ((sourceSolution 8).property.2.2 n hn).1

private theorem source_odd (n : ℕ) (hn : 0 < n) :
    source (2*n+1) = next (source n) (source (n+1)) := by
  have h := ((sourceSolution 8).property.2.2 n hn).2
  change source (2*n+1) = source n + source (n + if 8 ∣ source n then 0 else 1) at h
  rw [h, next]
  split <;> simp [*]

private theorem source_one : source 1 = 1 := (sourceSolution 8).property.2.1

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
    rw [show source 0 = 0 from (sourceSolution 8).property.1]
    decide +kernel
  · rw [digitVector, ite_eq_right h, pairState]
    generalize block (residue (source n)) (residue (source (n+1))) = k
    fin_cases k <;> norm_num [place, outputRows, sumRow]


theorem map_sumRow {R S H : Type*} [AddMonoid R] [AddMonoid S]
    [FunLike H R S] [AddMonoidHomClass H R S] (f : H) (row : List (Fin 24)) (v : Fin 24 → R) :
    f (sumRow row v) = sumRow row (f ∘ v) := by
  simp only [sumRow, map_list_sum, List.map_map, Function.comp_def]

theorem sumRow_mulVec {R : Type*} [Semiring R] {m : ℕ}
    (row : List (Fin 24)) (A : Matrix (Fin 24) (Fin m) R) (u : Fin m → R) :
    (fun j => sumRow row (fun k => A k j)) ⬝ᵥ u = sumRow row (A *ᵥ u) := by
  induction row with
  | nil => simp [sumRow, dotProduct]
  | cons k row ih =>
    simp only [sumRow, List.map_cons, List.sum_cons, dotProduct, mulVec] at ih ⊢
    simp only [add_mul, Finset.sum_add_distrib, ih]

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

private theorem raw_output : aEightSeries = sumRow outputRows raw := by
  ext n
  rw [aEightSeries, indicatorSeries, PowerSeries.coeff_mk, map_sumRow (PowerSeries.coeff n)]
  change (source n : ℚ) = _
  rw [digit_read]
  change (Nat.castAddMonoidHom ℚ) (sumRow outputRows (digitVector n)) = _
  rw [map_sumRow (Nat.castAddMonoidHom ℚ)]
  congr 1
  funext i
  change (digitVector n i : ℚ) = (PowerSeries.coeff n) (raw i)
  rw [raw, PowerSeries.coeff_mk]

-- At odd indices each deleted row is the corresponding even row at its parent.
-- At even indices the two relations for (2,1) and (2,3) exchange roles.
private theorem delayed_digits (n : ℕ) :
    digitVector (n+1) 17 = digitVector n 6 ∧
    digitVector (n+1) 19 = digitVector n 14 ∧
    digitVector (n+1) 21 = digitVector n 10 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n % 2 = 0
    · rw [← show 2*(n/2) = n by omega, digit_odd, digit_even]
      exact ⟨rfl, rfl, rfl⟩
    · rw [← show 2*(n/2)+1 = n by omega, show 2*(n/2)+1+1 = 2*(n/2+1) by omega]
      have hE := digit_even (n/2+1)
      have hO := digit_odd (n/2)
      obtain ⟨h17,h19,h21⟩ := ih (n/2) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · exact (congrFun hE 17).trans (h19.trans (congrFun hO 6).symm)
      · exact (congrFun hE 19).trans (h17.trans (congrFun hO 14).symm)
      · exact (congrFun hE 21).trans (h21.trans (congrFun hO 10).symm)

private theorem raw_delayed :
    raw 17 = PowerSeries.X * raw 6 ∧ raw 19 = PowerSeries.X * raw 14 ∧
    raw 21 = PowerSeries.X * raw 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext n <;> cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, raw, PowerSeries.constantCoeff_mk]
    decide +kernel
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [raw, PowerSeries.coeff_mk, Nat.cast_inj]
    first | exact (delayed_digits n).1 | exact (delayed_digits n).2.1 | exact (delayed_digits n).2.2

private def keep (i : Fin 21) : Fin 24 :=
  if i.val < 17 then Fin.ofNat 24 i.val
  else if i.val < 20 then Fin.ofNat 24 (2*i.val-16) else 23

private def insertCoord (i : Fin 24) : Fin 21 :=
  match i.val with
  | 17 => 6
  | 18 => 17
  | 19 => 14
  | 20 => 18
  | 21 => 10
  | 22 => 19
  | 23 => 20
  | n => Fin.ofNat 21 n

private def dropped (i : Fin 24) : Prop := i = 17 ∨ i = 19 ∨ i = 21

private instance (i : Fin 24) : Decidable (dropped i) :=
  inferInstanceAs (Decidable (i = 17 ∨ i = 19 ∨ i = 21))

private theorem keep_insertCoord : ∀ i, ¬ dropped i → keep (insertCoord i) = i := by
  unfold dropped
  decide +kernel

private def insertion {R : Type*} [CommRing R] (x : R) : Matrix (Fin 24) (Fin 21) R :=
  of fun i j => if j = insertCoord i then (if dropped i then x else 1) else 0

private theorem insertion_mulVec {R : Type*} [CommRing R] (x : R) (u : Fin 21 → R)
    (i : Fin 24) :
    (insertion x *ᵥ u) i = (if dropped i then x else 1) * u (insertCoord i) := by
  simp [insertion, mulVec, dotProduct, ite_mul]

private def coordinates (i : Fin 21) : Series := raw (keep i)

private theorem raw_insertion : raw = insertion (PowerSeries.X : Series) *ᵥ coordinates := by
  funext i
  rw [insertion_mulVec]
  by_cases h : dropped i
  · rw [ite_eq_left h]
    obtain h | h | h := h
    · subst i
      exact raw_delayed.1
    · subst i
      exact raw_delayed.2.1
    · subst i
      exact raw_delayed.2.2
  · rw [ite_eq_right h, one_mul, coordinates, keep_insertCoord _ h]

private def transition {R : Type*} [CommRing R] (x : R) : Matrix (Fin 21) (Fin 21) R :=
  of fun i j =>
    sumRow (evenRows (keep i)) (fun k => insertion (x^2) k j) +
      x * sumRow (oddRows (keep i)) (fun k => insertion (x^2) k j)

private def output {R : Type*} [CommRing R] (x : R) : Fin 21 → R :=
  fun j => sumRow outputRows (fun k => insertion x k j)

private theorem map_insertion {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (i : Fin 24) (j : Fin 21) : f (insertion x i j) = insertion (f x) i j := by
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

private theorem series_output : aEightSeries = output PowerSeries.X ⬝ᵥ coordinates := by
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


/-! Triangular certificates over the field of 101 elements. -/

def lowerTerms {m : ℕ} (rows : Array (List (Fin m × ℕ))) (i : Fin m) :
    List (Fin m × ℕ) :=
  (rows.getD i.val []).filter (fun t => decide (t.1 ≤ i))

def lowerFactor {m : ℕ} (rows : Array (List (Fin m × ℕ))) :
    Matrix (Fin m) (Fin m) F :=
  of fun i j => ((lowerTerms rows i).map fun t => if j = t.1 then (t.2 : F) else 0).sum

def upperFactor {m : ℕ} (rows : Array (Array ℕ)) :
    Matrix (Fin m) (Fin m) F :=
  of fun (i j : Fin m) => if i ≤ j then ((rows.getD i.val #[]).getD (j.val-i.val) 0 : F) else 0

theorem lowerFactor_triangular {m : ℕ} (rows : Array (List (Fin m × ℕ))) :
    (lowerFactor rows).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  change ((lowerTerms rows i).map _).sum = (0 : F)
  have h : ∀ t ∈ lowerTerms rows i, j ≠ t.1 := by
    intro t ht he
    have hle : t.1 ≤ i := of_decide_eq_true (List.mem_filter.mp ht).2
    exact (not_le_of_gt hij) (he ▸ hle)
  revert h
  generalize lowerTerms rows i = ts
  intro h
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ite_eq_right (h t (by simp)), zero_add]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem upperFactor_triangular {m : ℕ} (rows : Array (Array ℕ)) :
    (upperFactor (m := m) rows).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [upperFactor, not_le_of_gt hij]

theorem sparse_mul {m : ℕ} (ts : List (Fin m × ℕ)) (v : Fin m → F) :
    (∑ k, ((ts.map fun t => if k = t.1 then (t.2 : F) else 0).sum) * v k) =
      (ts.map fun t => (t.2 : F) * v t.1).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem det_ne_zero_of_factors {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (lower : Array (List (Fin m × ℕ))) (upper : Array (Array ℕ))
    (hl : ∀ i : Fin m, lowerFactor lower i i ≠ 0)
    (hu : ∀ i : Fin m, upperFactor upper i i ≠ 0)
    (he : ∀ i : Fin m, (List.finRange m).all (fun j => decide (
        ((lowerTerms lower i).map fun t => (t.2 : F) * upperFactor upper t.1 j).sum =
          A i j)) = true) :
    A.det ≠ 0 := by
  have heq : lowerFactor lower * upperFactor upper = A := by
    funext i j
    rw [Matrix.mul_apply]
    change (∑ k, (((lowerTerms lower i).map fun t =>
      if k = t.1 then (t.2 : F) else 0).sum) * upperFactor upper k j) = _
    rw [sparse_mul]
    exact of_decide_eq_true (List.all_eq_true.mp (he i) j (by simp))
  rw [← heq, det_mul, det_of_isLowerTriangular _ (lowerFactor_triangular lower),
    det_of_isUpperTriangular (upperFactor_triangular upper)]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hl i)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hu i)

private theorem det_ne_zero_of_permuted_rows {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (perm : Equiv.Perm (Fin m)) (h : (A.submatrix perm id).det ≠ 0) : A.det ≠ 0 := by
  rw [Matrix.det_permute] at h
  exact right_ne_zero_of_mul h

theorem vector_get_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) (i : Fin m) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'i.isLt = f i
  exact Vector.getElem_ofFn i.isLt

/-- Sample a binary digit system by materializing the state at each digit. -/
def sample (seed : Fin 24 → ℕ) (evenRows oddRows : Fin 24 → List (Fin 24)) :
    ℕ → ℕ → Vector ℕ 24
  | 0, _ => Vector.ofFn seed
  | t + 1, n =>
    let prev := sample seed evenRows oddRows t (n / 2)
    let rows := if n % 2 = 0 then evenRows else oddRows
    Vector.ofFn fun i => sumRow (rows i) prev.get

/-- The sampler agrees with any source satisfying the seed and binary digit laws. -/
theorem sample_eq (seed : Fin 24 → ℕ) (evenRows oddRows : Fin 24 → List (Fin 24))
    (digitVector : ℕ → Fin 24 → ℕ) (seed_eq : digitVector 0 = seed)
    (digit_even : ∀ n, digitVector (2 * n) = fun i => sumRow (evenRows i) (digitVector n))
    (digit_odd : ∀ n, digitVector (2 * n + 1) = fun i => sumRow (oddRows i) (digitVector n))
    (t n : ℕ) (hn : n < 2 ^ t) :
    (sample seed evenRows oddRows t n).get = digitVector n := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    funext i
    rw [sample, vector_get_ofFn, seed_eq]
  | succ t ih =>
    have hm : n / 2 < 2 ^ t := by rw [pow_succ] at hn; omega
    have hstep : (sample seed evenRows oddRows (t + 1) n).get =
        fun i => sumRow ((if n % 2 = 0 then evenRows else oddRows) i)
          (sample seed evenRows oddRows t (n / 2)).get := by
      rw [sample]
      exact funext (vector_get_ofFn _)
    rw [hstep, ih _ hm]
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h, ← digit_even, show 2 * (n / 2) = n by omega]
    · rw [ite_eq_right h, ← digit_odd, show 2 * (n / 2) + 1 = n by omega]

private def coefficientColumn : Fin 84 ≃ Fin 4 × Fin 21 :=
  (finProdFinEquiv (m := 4) (n := 21)).symm

/-! Degree-three coefficient minor. Rows are listed in pivot order. -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Verify the stored vectors against the digit recurrence at each sampled index.
private theorem sampleRows_eq (n : Fin 101) :
    sampleRows.get n = Vector.ofFn (fun i => (sample initial evenRows oddRows 7 n.val).get (keep i)) := by
  fin_cases n <;> decide +kernel

private theorem testIndex_lt (i : Fin 84) : testIndex i < 101 := by
  fin_cases i <;> decide +kernel

private def coefficientTest : Matrix (Fin 84) (Fin 84) ℕ :=
  of fun i j =>
    let (shift, coord) := coefficientColumn j
    if shift.val ≤ testIndex i then
      (sampleRows.get ⟨testIndex i - shift.val,
        lt_of_le_of_lt (Nat.sub_le ..) (testIndex_lt i)⟩).get coord
    else 0

set_option maxHeartbeats 1000000 in
-- Elaborate the coefficient lookup without normalizing the sample table.
private theorem coefficientTest_entry (i j : Fin 84) :
    (coefficientTest i j : ℚ) =
      if (coefficientColumn j).1.val ≤ testIndex i then
        PowerSeries.coeff (testIndex i - (coefficientColumn j).1.val)
          (coordinates (coefficientColumn j).2)
      else 0 := by
  simp only [coefficientTest, Matrix.of_apply]
  split_ifs
  · rw [sampleRows_eq]
    simp only [vector_get_ofFn, coordinates, raw, PowerSeries.coeff_mk]
    have h := sample_eq initial evenRows oddRows digitVector (by simp [digitVector])
      digit_even digit_odd 7 (testIndex i - (coefficientColumn j).1.val) (by
      have := testIndex_lt i
      omega)
    exact congrArg (Nat.cast : ℕ → ℚ) (congrFun h (keep (coefficientColumn j).2))
  · simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Check the product of the sparse lower and upper factors one row at a time.
private theorem coefficient_det :
    (coefficientTest.map (Nat.castRingHom F)).det ≠ 0 := by
  apply det_ne_zero_of_factors _ coefficientLower coefficientUpper
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

theorem coeff_poly_mul_of_degree_le_three (p : Poly) (hp : p.natDegree ≤ 3)
    (f : Series) (n : ℕ) :
    PowerSeries.coeff n (emb p * f) =
      ∑ j : Fin 4, p.coeff j.val * if j.val ≤ n then PowerSeries.coeff (n-j.val) f else 0 := by
  have hx : emb p = ∑ j : Fin 4, PowerSeries.C (p.coeff j.val) * PowerSeries.X ^ j.val := by
    have h := p.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
    rw [← Fin.sum_univ_eq_sum_range] at h
    conv_lhs => rw [h]
    simp [emb]
  rw [hx, Finset.sum_mul, map_sum]
  simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']

private theorem bounded_relation_zero (p : Fin 21 → Poly)
    (hdegree : ∀ i, (p i).natDegree ≤ 3) (hp : (emb ∘ p) ⬝ᵥ coordinates = 0) : p = 0 := by
  let A := coefficientTest.map (Nat.castRingHom ℚ)
  let v : Fin 84 → ℚ := fun j => (p (coefficientColumn j).2).coeff (coefficientColumn j).1.val
  have hA : A.det ≠ 0 := rational_det_of_modular _ coefficient_det
  have hAv : A *ᵥ v = 0 := by
    funext i
    have h := congrArg (PowerSeries.coeff (testIndex i)) hp
    simp only [dotProduct, Function.comp_apply, map_zero, map_sum,
      coeff_poly_mul_of_degree_le_three _ (hdegree _)] at h
    change (∑ j : Fin 84, (coefficientTest i j : ℚ) * v j) = 0
    simp only [v, coefficientTest_entry, mul_comm (ite _ _ _) (_ : ℚ)]
    rw [← coefficientColumn.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [Equiv.apply_symm_apply] using h
  have hv : v = 0 :=
    vecMul_eq_zero_of_det_ne_zero (by simpa using hA : Aᵀ.det ≠ 0)
      (by simpa only [vecMul_transpose] using hAv)
  funext i
  apply Polynomial.ext
  intro n
  by_cases hn : n < 4
  · have he := congrFun hv (coefficientColumn.symm (⟨n, hn⟩, i))
    simpa [v] using he
  · rw [Pi.zero_apply, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegree i) (by omega))

private theorem sumRow_degree (row : List (Fin 24)) (f : Fin 24 → Poly) (d : ℕ)
    (h : ∀ k, (f k).natDegree ≤ d) : (sumRow row f).natDegree ≤ d := by
  induction row with
  | nil => simp [sumRow]
  | cons k row ih =>
    change (f k + sumRow row f).natDegree ≤ d
    exact Polynomial.natDegree_add_le_of_degree_le (h k) ih

set_option maxHeartbeats 1000000 in
-- Reduce the degree bound to the three possible entries of the insertion matrix.
private theorem transition_degree (i j : Fin 21) :
    (transition (Polynomial.X : Poly) i j).natDegree ≤ 3 := by
  let v (k : Fin 24) : Poly := insertion ((Polynomial.X : Poly)^2) k j
  have hi (k : Fin 24) : (v k).natDegree ≤ 2 := by
    simp only [v, insertion, of_apply]
    split_ifs <;> simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X,
      Polynomial.natDegree_one, Polynomial.natDegree_zero] <;> decide
  change (sumRow (evenRows (keep i)) v + Polynomial.X * sumRow (oddRows (keep i)) v).natDegree ≤ 3
  have he := sumRow_degree (evenRows (keep i)) v 2 hi
  have ho := sumRow_degree (oddRows (keep i)) v 2 hi
  exact Polynomial.natDegree_add_le_of_degree_le (he.trans (by decide))
    (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X (R := ℚ)).le ho)

private theorem independent_coordinates (hdet : (transition (Polynomial.X : Poly)).det ≠ 0)
    (p : Fin 21 → Poly) (hp : (emb ∘ p) ⬝ᵥ coordinates = 0) : p = 0 := by
  suffices h : ∀ D : ℕ, ∀ r : Fin 21 → Poly, (∀ i, (r i).natDegree ≤ D) →
      (emb ∘ r) ⬝ᵥ coordinates = 0 → r = 0 by
    exact h (∑ i, (p i).natDegree) p (fun i =>
      Finset.single_le_sum (f := fun j : Fin 21 => (p j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hp
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro r hr hrV
    by_cases hD : D ≤ 3
    · exact bounded_relation_zero r (fun i => (hr i).trans hD) hrV
    let q := r ᵥ* transition (Polynomial.X : Poly)
    have hq (i : Fin 21) : (q i).natDegree ≤ D+3 := by
      change (∑ j : Fin 21, r j * transition (Polynomial.X : Poly) j i).natDegree ≤ D+3
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact Polynomial.natDegree_mul_le_of_le (hr j) (transition_degree j i)
    have hqV : (emb ∘ q) ⬝ᵥ (twice ∘ coordinates) = 0 := by
      have hmap : emb ∘ q = (emb ∘ r) ᵥ* transition (PowerSeries.X : Series) := by
        funext i
        change emb ((r ᵥ* _) i) = _
        rw [RingHom.map_vecMul, map_transition]
        simp [emb]
      rwa [hmap, ← dotProduct_mulVec, ← coordinates_recurrence]
    have hs (k : Fin 2) : sectionPoly k ∘ q = 0 :=
      ih ((D+3)/2) (by omega) _ (fun i => section_degree k _ _ (hq i))
        (section_relation (by decide) k q coordinates hqV)
    apply vecMul_eq_zero_of_det_ne_zero hdet
    change q = 0
    funext i
    exact eq_zero_of_sections (by decide) _ (fun k => congrFun (hs k) i)


def argument {R : Type*} [Monoid R] (x : R) : ℕ → R
  | 0 => x
  | s+1 => argument x s ^ 2

theorem argument_eq {R : Type*} [Monoid R] (x : R) (s : ℕ) :
    argument x s = x ^ (2 ^ s) := by
  induction s with
  | zero => simp [argument]
  | succ s ih => rw [argument, ih, pow_succ (2 : ℕ), pow_mul]

/-- A table of materialized rows agrees with the observation matrix when its
last row and each step agree with the observation recurrence. -/
theorem observation_eq_stored {R : Type*} [CommRing R] {n levels : ℕ}
    (transition : R → Matrix (Fin n) (Fin n) R) (output : R → Fin n → R)
    (x : R) (storedRow : ℕ → ℕ → Vector R n)
    (last : ∀ s : Fin levels, storedRow s.val s.val = Vector.ofFn (output (argument x s.val)))
    (step : ∀ s, s + 1 < levels → ∀ i : Fin (s + 1),
      storedRow (s + 1) i.val =
        Vector.ofFn ((storedRow s i.val).get ᵥ* transition (argument x s)))
    (s : ℕ) (hs : s < levels) (i : Fin (s + 1)) :
    MahlerObservation.dilatedMatrix transition output x s i = (storedRow s i.val).get := by
  have hlast (k : ℕ) (hk : k < levels) :
      MahlerObservation.dilatedMatrix transition output x k (Fin.last k) =
        (storedRow k k).get := by
    rw [MahlerObservation.dilated_last, ← argument_eq]
    have h : storedRow k k = Vector.ofFn (output (argument x k)) := last ⟨k, hk⟩
    exact (congrArg Vector.get h |>.trans (funext (vector_get_ofFn _))).symm
  induction s with
  | zero =>
    have hi : i = Fin.last 0 := (Fin.eq_zero i).trans (Fin.eq_zero (Fin.last 0)).symm
    rw [hi]
    exact hlast 0 hs
  | succ s ih =>
    refine Fin.lastCases (hlast (s + 1) hs) (fun k => ?_) i
    have h := congrFun (MahlerObservation.dilated_prefix transition output x s) k
    change MahlerObservation.dilatedMatrix transition output x (s + 1) k.castSucc =
      MahlerObservation.dilatedMatrix transition output x s k ᵥ*
        transition (x ^ (2 ^ s)) at h
    rw [h, ih (by omega), ← argument_eq]
    exact (congrArg Vector.get (step s hs k) |>.trans (funext (vector_get_ofFn _))).symm

private irreducible_def observation {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    Matrix (Fin (s + 1)) (Fin 21) R :=
  MahlerObservation.dilatedMatrix transition output x s

private theorem observation_last {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    observation x s (Fin.last s) = output (x^(2^s)) := by
  rw [observation_def]
  exact MahlerObservation.dilated_last transition output x s

private theorem observation_prefix {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    (observation x (s+1)).submatrix Fin.castSucc id =
      observation x s * transition (x^(2^s)) := by
  rw [observation_def x (s + 1), observation_def x s]
  exact MahlerObservation.dilated_prefix transition output x s

private theorem map_observation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) : (observation x s).map f = observation (f x) s := by
  rw [observation_def x s, observation_def (f x) s]
  exact MahlerObservation.map_dilatedMatrix transition output f transition output
    (map_transition f) (map_output f) x s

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
    dilate s aEightSeries =
      output ((PowerSeries.X : Series)^(2^s)) ⬝ᵥ (dilate s ∘ coordinates) := by
  change (dilate s).toRingHom aEightSeries = _
  rw [series_output, RingHom.map_dotProduct, map_output]
  change output (dilate s PowerSeries.X) ⬝ᵥ _ = _
  rw [dilate_X]
  rfl

private theorem observation_series (s : ℕ) (i : Fin (s + 1)) :
    dilate i.val aEightSeries =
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
    (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aEightSeries) =
      (emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s)) ⬝ᵥ (dilate s ∘ coordinates) := by
  rw [show (fun i : Fin (s + 1) => dilate i.val aEightSeries) =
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
private theorem constant_transition_mod : (transition (0 : F)).det ≠ 0 := by
  apply det_ne_zero_of_permuted_rows _ constantPerm
  apply det_ne_zero_of_factors _ constantLower constantUpper
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

private theorem transition_det_ne_zero : (transition (Polynomial.X : Poly)).det ≠ 0 := by
  refine det_ne_zero_of_evaluation _ (transition (0 : ℤ)) (transition (0 : F)) 0 ?_ ?_
    constant_transition_mod
  · rw [map_transition, map_transition, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero]
  · rw [map_transition, map_zero]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Check the sparse factorization at the last dilation argument modulo 101.
private theorem final_transition_mod : (transition (81 : F)).det ≠ 0 := by
  apply det_ne_zero_of_permuted_rows _ finalPerm
  apply det_ne_zero_of_factors _ finalLower finalUpper
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel


private def storedRow (s i : ℕ) : Vector F 21 :=
  (observationSamples s).getD i (Vector.replicate 21 0)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
-- Check the final row of each level against the reduced output.
private theorem storedRow_last (s : Fin 21) :
    storedRow s.val s.val = Vector.ofFn (output (argument (2 : F) s.val)) := by
  fin_cases s <;> decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
-- Check each level from the immediately preceding stored level.
private theorem storedRow_step (s : Fin 20) :
    (List.finRange (s.val+1)).all (fun i => decide (
      storedRow (s.val+1) i.val =
        Vector.ofFn ((storedRow s.val i.val).get ᵥ* transition (argument (2 : F) s.val)))) =
      true := by
  fin_cases s <;> decide +kernel

private theorem storedRow_eq (s : ℕ) (hs : s < 21) (i : Fin (s + 1)) :
    observation (2 : F) s i = (storedRow s i.val).get := by
  rw [observation_def]
  exact observation_eq_stored transition output (2 : F) storedRow storedRow_last
    (fun k hk j =>
      of_decide_eq_true (List.all_eq_true.mp (storedRow_step ⟨k, by omega⟩) j (by simp)))
    s hs i

private def storedObservation : Matrix (Fin 21) (Fin 21) F :=
  of fun i j => (storedRow 20 i.val).get j

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Check the sparse factorization of the first twenty-one observation rows.
private theorem observation_mod : (observation (2 : F) 20).det ≠ 0 := by
  have h : observation (2 : F) 20 = storedObservation := by
    funext i j
    exact congrFun (storedRow_eq 20 (by decide) i) j
  rw [h]
  apply det_ne_zero_of_factors _ observationLower observationUpper
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

private theorem observation_det_ne_zero : (observation (Polynomial.X : Poly) 20).det ≠ 0 := by
  refine det_ne_zero_of_evaluation _ (observation (2 : ℤ) 20) (observation (2 : F) 20) 2 ?_ ?_
    observation_mod
  · rw [map_observation, map_observation, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_ofNat]
  · rw [map_observation, map_ofNat]

private theorem final_transition_det_ne_zero :
    (transition ((Polynomial.X : Poly)^(2^20))).det ≠ 0 := by
  refine det_ne_zero_of_evaluation _ (transition ((2 : ℤ)^(2^20)))
    (transition ((2 : F)^(2^20))) 2 ?_ ?_ ?_
  · rw [map_transition, map_transition, map_pow, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, map_ofNat]
  · rw [map_transition, map_pow, map_ofNat]
  · rw [← argument_eq, show argument (2 : F) 20 = 81 by decide +kernel]
    exact final_transition_mod

set_option maxRecDepth 16000 in
/-- The coefficient of each dilation is the signed maximal minor deleting that row. -/
noncomputable def aEightOperator : Fin 22 → Polynomial ℚ :=
  signedMinors (observation (Polynomial.X : Poly) 21)

private theorem last_minor {R : Type*} [CommRing R] (x : R) :
    signedMinors (observation x 21) (Fin.last 21) =
      (-1 : R)^21 * ((observation x 20).det * (transition (x^(2^20))).det) := by
  rw [signedMinors, Fin.succAbove_last, observation_prefix, Matrix.det_mul]
  rfl

set_option maxRecDepth 16000 in
private theorem operator_spec :
    aEightOperator (Fin.last 21) ≠ 0 ∧
      (∑ i : Fin 22, (aEightOperator i : PowerSeries ℚ) * dilate i.val aEightSeries) = 0 := by
  constructor
  · rw [aEightOperator, last_minor]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mul_ne_zero observation_det_ne_zero final_transition_det_ne_zero)
  · have h : (emb ∘ aEightOperator) ⬝ᵥ (fun i => dilate i.val aEightSeries) = 0 := by
      rw [scalar_relation, aEightOperator, signedMinors_mul]
      simp [dotProduct, emb]
    simpa only [dotProduct, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] using h

private theorem independent_observations (p : Fin 21 → Poly)
    (hp : (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aEightSeries) = 0) : p = 0 := by
  rw [scalar_relation] at hp
  let q := p ᵥ* observation (Polynomial.X : Poly) 20
  have hd : (2 : ℕ)^20 ≠ 0 := pow_ne_zero _ (by decide)
  have hs (r : Fin (2^20)) : sectionPoly r ∘ q = 0 :=
    independent_coordinates transition_det_ne_zero _ (section_relation hd r q coordinates hp)
  apply vecMul_eq_zero_of_det_ne_zero observation_det_ne_zero
  funext i
  exact eq_zero_of_sections hd _ (fun r => congrFun (hs r) i)

private theorem exclude_lower (k : ℕ) (hk : k < 21)
    (h : HasHomogeneousMahlerOrder aEightSeries k) : False := by
  obtain ⟨p, hnz, hp⟩ := h
  let e : Fin (k+1) ↪ Fin 21 := Fin.castLEEmb (by omega)
  let q : Fin 21 → Poly := Function.extend e p 0
  have hq : (emb ∘ q) ⬝ᵥ (fun i => dilate i.val aEightSeries) = 0 := by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      have he (i : Fin (k+1)) : (e i).val = i.val := rfl
      simpa only [Function.comp_apply, q, e.injective.extend_apply, he, emb,
        Polynomial.coeToPowerSeries.ringHom_apply, dilate, expand]
        using hp
    · intro i _ hi
      have hq_i : q i = 0 :=
        Function.extend_apply' p (0 : Fin 21 → Poly) i (by simpa using hi)
      simp [Function.comp_apply, hq_i]
  have he := congrFun (independent_observations q hq) (e (Fin.last k))
  exact hnz ((e.injective.extend_apply p 0 (Fin.last k)).symm.trans he)

/-- Order twenty-one is attained by the signed-minor operator and is least over
polynomial and rational-function coefficients. -/
theorem ding_q5_a_eight :
    IsLeast (homogeneousMahlerOrders aEightSeries) 21 ∧
    aEightOperator (Fin.last 21) ≠ 0 ∧
    (∑ i : Fin 22, (aEightOperator i : PowerSeries ℚ) * dilate i.val aEightSeries) = 0 ∧
    IsLeast (rationalOrders aEightSeries) 21 := by
  have h : IsLeast (homogeneousMahlerOrders aEightSeries) 21 := by
    refine ⟨⟨aEightOperator, operator_spec⟩, ?_⟩
    intro k hk
    by_contra! hn
    exact exclude_lower k hn hk
  refine ⟨h, operator_spec.1, operator_spec.2, ?_⟩
  exact ⟨(rational_order_iff _ _).2 h.1, fun _ hk => h.2 ((rational_order_iff _ _).1 hk)⟩

end D5.S1.Recurrence.DingOriginalIndicator.AEight
