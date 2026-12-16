/- GID: D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.LaurentSeries]
   utility: none
   digest: Ding’s original modulus-eight series has least homogeneous 2-Mahler order twenty-one. -/

import D5.S1.Recurrence.DingOriginalIndicator.Transcendence
import D5.S1.Recurrence.DingDualIndicator.AFiveMahlerOrder

/-! Ding, arXiv:2612.17056v2, (10.1) and §13, Question 5 at modulus eight. -/

open scoped BigOperators Matrix LaurentSeries
open Matrix

namespace D5.S1.Recurrence.DingOriginalIndicator.AEight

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

private def sumRow {R : Type*} [AddMonoid R] (row : List (Fin 24)) (v : Fin 24 → R) : R :=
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


private theorem map_sumRow {R S H : Type*} [AddMonoid R] [AddMonoid S]
    [FunLike H R S] [AddMonoidHomClass H R S] (f : H) (row : List (Fin 24)) (v : Fin 24 → R) :
    f (sumRow row v) = sumRow row (f ∘ v) := by
  simp only [sumRow, map_list_sum, List.map_map, Function.comp_def]

private theorem sumRow_mulVec {R : Type*} [Semiring R] {m : ℕ}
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

private def lowerTerms {m : ℕ} (rows : Array (List (Fin m × ℕ))) (i : Fin m) :
    List (Fin m × ℕ) :=
  (rows.getD i.val []).filter (fun t => decide (t.1 ≤ i))

private def lowerFactor {m : ℕ} (rows : Array (List (Fin m × ℕ))) :
    Matrix (Fin m) (Fin m) F :=
  of fun i j => ((lowerTerms rows i).map fun t => if j = t.1 then (t.2 : F) else 0).sum

private def upperFactor {m : ℕ} (rows : Array (Array ℕ)) :
    Matrix (Fin m) (Fin m) F :=
  of fun (i j : Fin m) => if i ≤ j then ((rows.getD i.val #[]).getD (j.val-i.val) 0 : F) else 0

private theorem lowerFactor_triangular {m : ℕ} (rows : Array (List (Fin m × ℕ))) :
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

private theorem upperFactor_triangular {m : ℕ} (rows : Array (Array ℕ)) :
    (upperFactor (m := m) rows).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [upperFactor, not_le_of_gt hij]

private theorem sparse_mul {m : ℕ} (ts : List (Fin m × ℕ)) (v : Fin m → F) :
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

private theorem vector_get_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) (i : Fin m) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'i.isLt = f i
  exact Vector.getElem_ofFn i.isLt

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

private def coefficientColumn : Fin 84 ≃ Fin 4 × Fin 21 :=
  (finProdFinEquiv (m := 4) (n := 21)).symm

/-! Degree-three coefficient minor. Rows are listed in pivot order. -/

private def testIndex (i : Fin 84) : ℕ :=
  (#v[0,20,26,1,40,11,2,7,22,14,17,16,19,5,23,13,10,12,24,15,21,52,27,43,41,
    47,66,48,32,38,30,36,35,44,39,33,8,50,4,34,28,46,53,55,56,3,42,67,49,54,
    9,31,37,18,51,58,25,57,45,62,59,29,63,6,80,86,87,88,68,89,76,100,77,92,82,
    70,65,94,64,74,81,69,60,90] : Vector ℕ 84).get i

private def sampleRows : Vector (Vector ℕ 21) 101 :=
  #v[#v[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    #v[0,0,0,0,0,0,0,1,3,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0],
    #v[0,0,0,0,0,0,0,3,1,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,5,0,0,0,0],
    #v[0,0,0,0,0,5,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,3,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,3,4,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,1,5,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,5,4,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,7,3,0,0,0,0,0,0,0,0],
    #v[0,3,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8],
    #v[0,0,0,0,0,0,0,5,7,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0],
    #v[0,0,0,0,0,0,0,7,5,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,5,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8],
    #v[0,0,0,0,0,0,0,0,0,0,0,3,7,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,7,4,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,5,1,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,1,6,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,5,9,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,9,4,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,11,7,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,7,10,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0],
    #v[0,0,0,3,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,11,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16],
    #v[0,0,0,0,0,0,0,0,0,5,12,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,0,0,0,0],
    #v[0,0,0,0,0,9,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,7,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,7,12,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0],
    #v[0,0,0,5,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,13,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,3,10,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,7,11,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,11,4,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,9,5,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,5,6,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,7,0,0,0,0],
    #v[0,0,0,0,0,7,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,5,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,5,14,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,9,13,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,13,4,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,15,11,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,11,18,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,17,0,0,0,0],
    #v[0,0,0,0,0,17,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,3,0,0,0,0],
    #v[0,0,0,0,0,3,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0],
    #v[0,0,0,11,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,19,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32],
    #v[0,0,0,0,0,0,0,0,0,0,0,5,17,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,17,12,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,19,7,0,0,0,0,0,0,0,0],
    #v[0,7,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16],
    #v[0,0,0,0,0,0,0,9,11,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,11,2,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0],
    #v[0,0,0,0,0,0,0,11,9,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,9,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16],
    #v[0,0,0,0,0,0,0,0,0,0,0,7,19,0,0,0,0,0,0,0,0]]

private def coefficientLower : Array (List (Fin 84 × ℕ)) :=
  #[[(0,1)],
    [(1,1)],
    [(1,69),(2,1)],
    [(3,1)],
    [(3,3),(4,1)],
    [(5,1)],
    [(5,81),(6,1)],
    [(7,1)],
    [(7,69),(8,1)],
    [(9,1)],
    [(9,69),(10,1)],
    [(11,1)],
    [(11,7),(12,1)],
    [(13,1)],
    [(13,36),(14,1)],
    [(15,1)],
    [(15,41),(16,1)],
    [(17,1)],
    [(18,1)],
    [(19,1)],
    [(20,1)],
    [(3,5),(4,1),(21,1)],
    [(20,1),(22,1)],
    [(20,2),(22,98),(23,1)],
    [(1,71),(2,4),(24,1)],
    [(5,22),(6,100),(24,34),(25,1)],
    [(17,83),(26,1)],
    [(17,22),(27,1)],
    [(13,34),(14,99),(28,1)],
    [(13,36),(14,99),(28,41),(29,1)],
    [(19,5),(30,1)],
    [(19,11),(30,3),(31,1)],
    [(9,3),(10,3),(32,1)],
    [(9,69),(10,99),(32,1),(33,1)],
    [(18,87),(34,1)],
    [(18,44),(34,100),(35,1)],
    [(9,34),(10,100),(28,41),(29,25),(33,13),(36,1)],
    [(9,36),(10,100),(32,51),(33,51),(36,53),(37,1)],
    [(7,34),(8,51),(38,1)],
    [(11,5),(12,51),(39,1)],
    [(11,3),(12,76),(40,1)],
    [(15,62),(16,52),(38,48),(39,26),(40,40),(41,1)],
    [(1,38),(2,5),(24,69),(25,2),(28,39),(29,1),(32,3),(33,1),(36,5),(37,2),(42,1)],
    [(20,2),(22,98),(23,1),(43,1)],
    [(13,1),(14,98),(28,62),(29,76),(32,46),(33,36),(36,54),(41,5),(43,17),(44,1)],
    [(17,81),(27,100),(45,1)],
    [(20,1),(22,4),(45,3),(46,1)],
    [(15,83),(16,50),(38,49),(39,56),(40,24),(41,41),(47,1)],
    [(15,22),(16,51),(38,52),(39,45),(40,77),(41,60),(48,1)],
    [(20,1),(22,5),(45,5),(46,1),(49,1)],
    [(19,3),(30,1),(31,1),(49,14),(50,1)],
    [(11,5),(12,26),(51,1)],
    [(11,11),(12,52),(52,1)],
    [(19,7),(30,2),(31,1),(53,1)],
    [(19,5),(30,1),(31,1),(53,100),(54,1)],
    [(11,7),(12,26),(39,62),(51,81),(52,20),(55,1)],
    [(7,36),(8,51),(39,51),(40,16),(41,61),(48,1),(51,40),(52,61),(55,51),(56,1)],
    [(18,1),(34,100),(35,77),(53,9),(54,72),(57,1)],
    [(19,7),(30,2),(31,2),(53,99),(54,2),(57,81),(58,1)],
    [(13,69),(14,100),(28,81),(29,26),(32,1),(33,13),(36,1),(59,1)],
    [(9,71),(10,4),(32,52),(60,1)],
    [(9,36),(10,2),(32,51),(60,5),(61,1)],
    [(18,29),(34,1),(35,25),(53,99),(54,26),(57,47),(58,46),(62,1)],
    [(18,87),(35,59),(49,53),(50,100),(53,99),(54,94),(57,47),(58,46),(62,1),(63,1)],
    [(5,41),(6,8),(24,31),(25,93),(36,40),(37,92),(59,68),(60,39),(61,75),(62,5),(64,1)],
    [(20,2),(22,98),(23,1),(41,82),(43,41),(44,53),(48,98),(51,31),(52,70),(55,78),(56,52),(59,
      67),(60,13),(64,77),(65,1)],
    [(20,4),(22,95),(23,2),(43,90),(44,53),(48,95),(51,62),(52,39),(55,55),(56,3),(59,67),(60,
      13),(62,84),(64,27),(65,31),(66,1)],
    [(11,5),(12,76),(40,69),(41,23),(43,37),(44,5),(48,96),(51,51),(52,50),(55,29),(56,53),(59,
      33),(60,26),(64,54),(65,62),(66,71),(67,1)],
    [(13,69),(14,97),(28,22),(29,51),(32,44),(33,73),(36,42),(37,100),(59,95),(68,1)],
    [(9,73),(10,4),(32,51),(60,5),(61,69),(62,95),(64,33),(65,69),(66,79),(68,67),(69,1)],
    [(15,62),(16,4),(38,5),(39,10),(40,21),(41,99),(51,84),(52,20),(55,6),(70,1)],
    [(11,7),(12,51),(40,36),(41,40),(48,100),(51,10),(52,91),(55,26),(56,51),(66,65),(67,41),
      (68,45),(69,67),(70,38),(71,1)],
    [(5,64),(6,2),(24,33),(25,99),(60,87),(72,1)],
    [(1,36),(2,51),(28,70),(29,51),(32,4),(33,52),(36,4),(59,30),(60,96),(61,93),(62,87),(64,
      78),(68,78),(69,69),(72,45),(73,1)],
    [(3,11),(4,1),(21,4),(38,11),(39,49),(40,26),(41,36),(47,2),(48,97),(51,63),(52,41),(55,12),
      (70,31),(74,1)],
    [(11,9),(12,1),(39,22),(51,61),(52,40),(55,2),(74,87),(75,1)],
    [(5,62),(6,2),(24,33),(25,99),(60,99),(72,34),(76,1)],
    [(7,3),(8,52),(39,30),(40,51),(51,91),(52,10),(55,75),(56,50),(66,12),(67,20),(68,86),(69,
      45),(70,58),(72,90),(73,73),(74,36),(75,80),(76,29),(77,1)],
    [(15,81),(16,2),(38,5),(39,29),(40,21),(41,99),(51,42),(52,60),(55,3),(70,44),(74,71),(78,1)],
    [(13,71),(14,97),(28,62),(29,52),(32,99),(33,75),(36,99),(59,99),(72,34),(73,100),(76,93),
      (77,83),(78,67),(79,1)],
    [(17,83),(26,2),(27,97),(57,59),(58,47),(62,12),(80,1)],
    [(18,59),(34,100),(35,52),(53,13),(54,45),(57,21),(58,27),(62,95),(81,1)],
    [(19,9),(30,2),(53,100),(81,40),(82,1)],
    [(19,19),(30,5),(31,2),(53,2),(82,64),(83,1)]]

private def coefficientUpper : Array (Array ℕ) :=
  #[#[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[3,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,3,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,5,4,0,0,0,0,0,0,0,0,0,0],
    #[62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,5,0,0,22,96,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,22,0,0,0,0,0,0,0,0,0,0,59,27,0,0,7,2,0,0,0,0,0,0],
    #[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,7,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,7,0,0,0,0,0,0,0,0],
    #[5,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,5,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,0,0,0,0,0],
    #[42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,60,100,0,0,0,0,1,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,60,0,0,0,0,0,0,0,0,0,0,20,80,0,0,0,0,0,0,0,0,0,0],
    #[3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,0,0,0,0,0,0,0,0,0,0,0,0],
    #[39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,0,8,0,3,8,0,0,0,0,0,0,0,
      0,0,0,96,64,0,0,0,0,0,0,0,0,0,0,0,0,0,32,96,0,0,7,3,0,0,0,0,0,0,0,0],
    #[3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,5,0,0,0,0,0,0,0,0,5,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,5,0,0,59,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,59,0,1,0,0,0,0,0,0,59,64,0,0,3,4,0,0,0,0,0,0,0,0,0,0],
    #[1,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,3,4,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,3,0,0,0,0],
    #[69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,85,77,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,5,0,0,66,80,0,0,0,0],
    #[3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,1,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[31,0,0,0,0,0,0,0,0,0,0,0,0,0,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,65,0,0,8,0,3,8,0,0,65,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[5,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,5,2,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,5,0,0,0,0],
    #[84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,98,0,3,0,0,0,0,0,0,98,19,0,0,1,4,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,0,79,98,0,0,0,0],
    #[5,0,0,0,0,0,0,0,0,5,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,5,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0],
    #[7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,0,0,0,0,0,0,0,0,0,0,0,0,0,5,7,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8],
    #[1,0,0,0,0,0,0,0,0,0,0,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,3,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0],
    #[8,0,3,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,3,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0],
    #[99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,98,5,0,0,0,0,0,0,0,0,0,0,7,12,0,0,94,91,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,90,94,0,0,9,7,0,0,0,0],
    #[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,5,0,0,94,98,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,94,0],
    #[85,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,11,8,0,0,0,0,21,15,0,0,66,86,0,0,0,0,0,0,0,0,0,0,
      0,3,11,0,0,0,0,0,0,0,0,0,0,0,0,0,21,66,0],
    #[3,11,0,0,73,81,0,0,21,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,21,0,0,0,0,
      0,0,0,0,0,0,15,12,0,0,80,2,0,0,0,0,0,0],
    #[31,0,0,43,74,0,0,94,98,0,0,1,100,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,95,0,0,0,
      0,0,0,0,0,0,0,99,0,0,0,7,33,0,0,0,0,0,0],
    #[97,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,97,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,0,1,54,0],
    #[59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,0,0,0,0,42,0],
    #[5,100,0,0,5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,0,5,16,0,6,16,0,0,96,
      91,0,0,7,4,0,0,0,0,0,0,0,0,0,0],
    #[34,0,0,8,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,97,0,8,67,0,63,67,0,0,97,93,
      0,0,25,42,0,0,0,0,0,0,0,0,0,0],
    #[93,85,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,7,0,0,76,86,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,76,0,0,8],
    #[8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,97,89,0,0,20,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,0,20,5,0,77],
    #[2,95,0,0,10,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,5,98,0,0,0,0,0,0,10,4,0,0,92,
      89,0,0,1,6,0,0,0,0,0,0],
    #[16,0,0,66,80,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66,96,5,8,0,11,8,0,0,66,87,0,0,15,
      20,0,0,100,95,0,0,0,0,0,0],
    #[4,38,0,0,0,0,0,0,0,0,0,0,0,0,0,70,98,0,0,11,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,0,11,11],
    #[57,0,0,0,0,0,0,0,0,0,0,0,0,0,52,93,0,0,16,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0,0,16,63],
    #[41,65,0,0,0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,68,36,90,0,56,90,0,0,43,81,0,0,7,45,0,
      0,16,80,0,0,0,0,0,0],
    #[42,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,32,11,74,0,6,74,0,0,96,49,0,0,33,39,0,0,
      61,2,0,0,0,0,0,0],
    #[1,52,0,97,0,49,97,0,0,1,2,0,0,0,0,0,0,52,1,0,0,0,0,0,0,0,0,0,1,1,0,0,51,52,0,0,47,49,0,0,
      0,0,0,0,0,0],
    #[5,96,0,0,0,0,0,0,0,0,0,0,94,93,0,0,1,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,49,0,0,43,46,
      0,0,0,0],
    #[98,8,0,5,8,0,0,0,0,0,0,96,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,5,0,0,25,24,0,0,19,72,0,
      0,0,0],
    #[74,0,74,74,0,0,0,4,0,0,32,50,0,0,3,99,0,0,0,0,0,0,0,0,0,53,53,0,0,45,80,0,0,61,60,0,0,90,
      12,0,0,0,16],
    #[99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,81,13,16,0,6,16,0,0,100,99,0,0,23,28,0,0,85,77,0,0,
      0,0,0,0],
    #[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[34,0,0,0,81,0,0,42,53,0,0,86,10,0,0,94,15,25,11,0,27,11,4,4,94,87,78,4,91,22,99,3,35,64,
      55,41,0,0,0,21],
    #[1,1,0,0,0,0,0,0,0,0,0,0,1,100,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    #[8,0,0,73,81,0,0,21,9,0,0,98,3,0,0,0,0,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,18,0],
    #[97,42,0,0,59,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,85,62,0,0,0,0,0,0,55,97,0,0,0,51],
    #[59,0,0,42,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,39,0,0,0,0,0,0,42,0,0,0,0,50],
    #[94,96,0,0,7,3,0,0,99,2,0,0,0,0,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,91,10,0],
    #[71,0,0,4,64,0,0,18,67,0,0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,91,37,62,16],
    #[4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,78,79,0,0,77,26,0,0,0,0],
    #[97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,54,52,0,0,48,49,0,0,0,0],
    #[100,3,0,0,96,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,96,1,8],
    #[8,0,0,85,93,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,85,91,1,24],
    #[42,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,74,99,0,0,1,41,0,0,0,16],
    #[97,0,0,0,0,0,0,0,0,0,100,100,0,0,9,3,0,0,2,2,0,0,52,53,0,0,0,77],
    #[86,98,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,86,58,11,26],
    #[36,0,0,0,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49,18,23],
    #[99,93,5,8,0,3,8,0,0,99,97,0,0,15,12,0,0,97,93,0,0,0,0,0,0],
    #[50,51,0,0,0,0,0,0,0,0,0,0,52,2,0,0,52,1,0,0,0,0,0,0],
    #[98,8,0,5,8,0,0,0,0,0,0,92,89,0,0,93,93,0,0,0,0,0,0],
    #[53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,47,41],
    #[33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,69,35,33,31],
    #[63,63,0,0,4,8,0,0,93,7,0,0,66,44,0,0,0,16,68,98],
    #[98,55,47,96,91,38,57,71,91,99,95,28,5,88,86,0,81,16,77],
    #[21,51,47,94,9,64,96,44,58,73,36,30,74,31,0,73,83,10],
    #[83,90,79,53,55,42,95,42,29,41,51,72,15,0,41,48,26],
    #[97,0,0,0,24,8,0,0,0,0,0,0,0,0,0,0],
    #[70,0,0,10,83,0,0,54,13,0,0,0,35,73,15],
    #[80,94,0,0,43,15,0,0,0,0,0,0,0,37],
    #[62,85,50,44,60,37,37,9,91,0,16,68,30],
    #[24,24,0,0,32,32,0,0,0,0,0,0],
    #[8,0,0,32,35,0,0,0,9,13,76],
    #[79,79,0,0,89,73,0,0,0,1],
    #[97,0,0,45,17,0,0,0,83],
    #[31,31,0,0,0,0,0,0],
    #[84,61,89,0,11,72,71],
    #[39,66,0,0,0,2],
    #[8,0,5,97,8],
    #[90,28,75,24],
    #[96,100,16],
    #[41,59],
    #[86]]


set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Verify the stored vectors against the digit recurrence at each sampled index.
private theorem sampleRows_eq (n : Fin 101) :
    sampleRows.get n = Vector.ofFn (fun i => (sample 7 n.val).get (keep i)) := by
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
    have h := sample_eq 7 (testIndex i - (coefficientColumn j).1.val) (by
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

private theorem coeff_poly_mul_of_degree_le_three (p : Poly) (hp : p.natDegree ≤ 3)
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


private def argument {R : Type*} [Monoid R] (x : R) : ℕ → R
  | 0 => x
  | s+1 => argument x s ^ 2

private theorem argument_eq {R : Type*} [Monoid R] (x : R) (s : ℕ) :
    argument x s = x ^ (2 ^ s) := by
  induction s with
  | zero => simp [argument]
  | succ s ih => rw [argument, ih, pow_succ (2 : ℕ), pow_mul]

private def observationRow {R : Type*} [CommRing R] (x : R) :
    (s : ℕ) → Fin (s + 1) → Vector R 21
  | 0, _ => Vector.ofFn (output x)
  | s+1, i => Fin.lastCases (Vector.ofFn (output (argument x (s+1))))
      (fun k => Vector.ofFn ((observationRow x s k).get ᵥ* transition (argument x s))) i

private irreducible_def observation {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    Matrix (Fin (s + 1)) (Fin 21) R := of fun i => (observationRow x s i).get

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

-- Transition at x = 0 modulo 101.
private def constantPerm : Equiv.Perm (Fin 21) where
  toFun := (#v[0,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1,2,18,17,19,20] : Vector (Fin 21) 21).get
  invFun := (#v[0,15,16,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,17,19,20] : Vector (Fin 21) 21).get
  left_inv := by intro i; fin_cases i <;> decide +kernel
  right_inv := by intro i; fin_cases i <;> decide +kernel

private def constantLower : Array (List (Fin 21 × ℕ)) :=
  #[[(0,1)],
    [(1,1)],
    [(1,1),(2,1)],
    [(3,1)],
    [(3,1),(4,1)],
    [(5,1)],
    [(5,1),(6,1)],
    [(7,1)],
    [(7,1),(8,1)],
    [(9,1)],
    [(9,1),(10,1)],
    [(11,1)],
    [(11,1),(12,1)],
    [(13,1)],
    [(13,1),(14,1)],
    [(15,1)],
    [(15,1),(16,1)],
    [(17,1)],
    [(18,1)],
    [(19,1)],
    [(20,1)]]

private def constantUpper : Array (Array ℕ) :=
  #[#[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0],
    #[1,0,0,0,0,0],
    #[1,0,0,0,0],
    #[1,0,0,0],
    #[1,0,0],
    #[1,0],
    #[1]]




-- Transition at x = 81 modulo 101.
private def finalPerm : Equiv.Perm (Fin 21) where
  toFun := (#v[0,1,2,5,6,7,8,9,10,11,12,13,14,15,16,4,3,18,17,19,20] : Vector (Fin 21) 21).get
  invFun := (#v[0,1,2,16,15,3,4,5,6,7,8,9,10,11,12,13,14,18,17,19,20] : Vector (Fin 21) 21).get
  left_inv := by intro i; fin_cases i <;> decide +kernel
  right_inv := by intro i; fin_cases i <;> decide +kernel

private def finalLower : Array (List (Fin 21 × ℕ)) :=
  #[[(0,1)],
    [(1,1)],
    [(2,1)],
    [(3,1)],
    [(3,1),(4,1)],
    [(5,1)],
    [(5,1),(6,1)],
    [(7,1)],
    [(7,1),(8,1)],
    [(9,1)],
    [(9,1),(10,1)],
    [(5,81),(6,81),(11,1)],
    [(6,45),(11,1),(12,1)],
    [(13,1)],
    [(13,1),(14,1)],
    [(0,81),(1,5),(15,1)],
    [(0,81),(1,5),(2,96),(16,1)],
    [(6,9),(12,81),(17,1)],
    [(4,81),(13,97),(14,97),(18,1)],
    [(8,81),(9,97),(10,97),(19,1)],
    [(15,4),(16,97),(20,1)]]

private def finalUpper : Array (Array ℕ) :=
  #[#[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[81,81,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    #[81,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,0,81,81,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0],
    #[1,80,0,0,0,0,0,0,0,0,0,0,81,0,0,0],
    #[22,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[1,0,81,81,0,0,0,0,0,0,0,0,0,0],
    #[1,20,0,0,0,0,0,0,0,0,0,0,0],
    #[1,80,0,0,0,0,0,0,0,0,81,0],
    #[22,0,0,0,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,4,0,0,0],
    #[1,0,0,0,0,97,0,0,0],
    #[1,80,0,0,0,81,0,0],
    #[22,0,0,0,0,0,0],
    #[96,0,0,0,0,0],
    #[5,0,0,0,0],
    #[22,0,0,0],
    #[22,0,0],
    #[22,0],
    #[62]]




-- The rows at every common level, evaluated at two modulo 101.
private def observationSamples : ℕ → Array (Vector F 21)
  | 0 => #[#v[0,1,0,1,0,1,2,1,0,1,2,1,0,1,2,1,0,0,0,0,1]]
  | 1 => #[#v[2,3,2,3,2,3,14,3,2,3,14,3,2,3,14,3,2,2,2,2,5],
    #v[0,1,0,1,0,1,4,1,0,1,4,1,0,1,4,1,0,0,0,0,1]]
  | 2 => #[#v[22,17,22,17,22,17,92,17,22,17,92,17,22,17,92,25,22,22,22,22,45],
    #v[4,5,4,5,4,5,84,5,4,5,84,5,4,5,84,5,4,4,4,4,9],
    #v[0,1,0,1,0,1,16,1,0,1,16,1,0,1,16,1,0,0,0,0,1]]
  | 3 => #[#v[40,8,40,8,40,8,68,8,40,8,68,8,40,16,11,52,35,40,67,40,71],
    #v[47,89,47,89,47,89,5,89,47,89,5,89,47,89,5,52,47,47,47,47,95],
    #v[16,17,16,17,16,17,25,17,16,17,25,17,16,17,25,17,16,16,16,16,33],
    #v[0,1,0,1,0,1,54,1,0,1,54,1,0,1,54,1,0,0,0,0,1]]
  | 4 => #[#v[6,76,6,76,6,3,61,76,6,76,28,27,94,14,41,44,36,33,92,6,63],
    #v[18,94,18,94,18,94,8,94,18,94,8,94,18,57,25,14,26,18,40,18,53],
    #v[81,42,81,42,81,42,40,42,81,42,40,42,81,42,40,98,81,81,81,81,62],
    #v[54,55,54,55,54,55,46,55,54,55,46,55,54,55,46,55,54,54,54,54,8],
    #v[0,1,0,1,0,1,88,1,0,1,88,1,0,1,88,1,0,0,0,0,1]]
  | 5 => #[#v[51,3,51,64,36,1,74,3,51,42,27,55,57,41,23,71,96,36,3,49,41],
    #v[77,1,77,1,77,78,83,1,77,1,44,82,10,30,72,29,36,99,3,77,89],
    #v[98,82,98,82,98,82,18,82,98,82,18,82,98,37,4,24,83,98,77,98,66],
    #v[51,0,51,0,51,0,51,0,51,0,51,0,51,0,51,5,51,51,51,51,2],
    #v[88,89,88,89,88,89,80,89,88,89,80,89,88,89,80,89,88,88,88,88,76],
    #v[0,1,0,1,0,1,68,1,0,1,68,1,0,1,68,1,0,0,0,0,1]]
  | 6 => #[#v[84,1,72,75,98,14,51,69,26,39,70,64,25,33,97,14,11,39,80,90,62],
    #v[28,45,28,60,48,98,98,45,28,59,5,1,74,16,65,70,69,55,75,71,73],
    #v[16,100,16,100,16,70,23,100,16,100,38,41,89,27,32,22,41,96,1,16,53],
    #v[85,51,85,51,85,51,74,51,85,51,74,51,85,56,68,86,86,85,21,85,72],
    #v[4,68,4,68,4,68,23,68,4,68,23,68,4,68,23,93,4,4,4,4,9],
    #v[68,69,68,69,68,69,65,69,68,69,65,69,68,69,65,69,68,68,68,68,36],
    #v[0,1,0,1,0,1,79,1,0,1,79,1,0,1,79,1,0,0,0,0,1]]
  | 7 => #[#v[15,50,7,65,1,76,94,8,9,39,55,29,54,20,89,22,21,10,95,51,61],
    #v[76,27,58,95,100,24,89,64,59,90,61,81,31,3,76,83,38,85,27,37,93],
    #v[90,37,90,93,32,27,53,37,90,51,4,59,10,38,83,61,62,75,23,85,44],
    #v[22,24,22,24,22,15,76,24,22,24,23,23,10,60,34,67,16,59,38,22,35],
    #v[36,91,36,91,36,91,44,91,36,91,44,91,36,15,80,76,8,36,92,36,17],
    #v[84,33,84,33,84,33,98,33,84,33,98,33,84,33,98,52,84,84,84,84,68],
    #v[79,80,79,80,79,80,15,80,79,80,15,80,79,80,15,80,79,79,79,79,58],
    #v[0,1,0,1,0,1,80,1,0,1,80,1,0,1,80,1,0,0,0,0,1]]
  | 8 => #[#v[43,26,16,69,86,1,69,94,95,72,58,8,13,63,28,89,39,41,16,25,24],
    #v[21,32,32,12,21,60,70,50,92,40,33,79,14,21,50,51,24,70,69,8,25],
    #v[91,55,92,80,94,36,52,55,37,8,92,20,4,61,18,11,75,83,17,50,14],
    #v[66,47,66,91,49,99,97,47,66,34,45,94,44,71,42,18,95,82,33,36,80],
    #v[96,34,96,34,96,14,24,34,96,34,41,95,67,92,53,73,83,51,90,96,10],
    #v[51,30,51,30,51,30,50,30,51,30,50,30,51,49,33,2,70,51,56,51,40],
    #v[73,95,73,95,73,95,53,95,73,95,53,95,73,95,53,52,73,73,73,73,46],
    #v[80,81,80,81,80,81,47,81,80,81,47,81,80,81,47,81,80,80,80,80,60],
    #v[0,1,0,1,0,1,37,1,0,1,37,1,0,1,37,1,0,0,0,0,1]]
  | 9 => #[#v[21,6,24,70,71,96,55,29,74,59,74,91,14,64,59,21,96,40,30,95,83],
    #v[30,5,66,29,34,10,93,73,26,58,100,71,78,73,94,80,48,71,17,15,57],
    #v[65,88,79,88,93,26,5,100,23,17,70,79,41,4,67,59,4,88,33,29,40],
    #v[95,61,89,95,0,13,55,79,64,83,74,12,51,39,48,43,97,73,21,92,41],
    #v[58,75,58,38,93,100,48,75,58,6,28,44,50,68,61,96,62,52,66,30,43],
    #v[18,80,18,80,18,76,4,80,18,80,54,82,85,71,31,46,16,23,89,18,71],
    #v[27,47,27,47,27,47,33,47,27,47,33,47,27,4,19,52,58,27,52,27,16],
    #v[78,27,78,27,78,27,75,27,78,27,75,27,78,27,75,58,78,78,78,78,56],
    #v[37,38,37,38,37,38,44,38,37,38,44,38,37,38,44,38,37,37,37,37,75],
    #v[0,1,0,1,0,1,56,1,0,1,56,1,0,1,56,1,0,0,0,0,1]]
  | 10 => #[#v[39,73,34,50,73,51,82,32,41,76,87,22,22,39,88,32,26,41,27,16,87],
    #v[23,40,71,2,29,46,7,57,31,64,96,66,36,82,89,31,26,6,68,77,78],
    #v[0,59,52,31,85,44,46,87,78,62,9,71,97,4,15,84,97,53,81,83,76],
    #v[62,77,17,68,2,4,93,56,75,65,38,87,12,60,49,22,62,50,35,85,88],
    #v[21,89,67,47,31,2,29,34,92,26,82,28,20,1,39,16,42,40,12,42,11],
    #v[52,33,52,80,80,34,93,33,52,1,36,1,66,76,18,34,55,22,61,78,44],
    #v[30,80,30,80,30,96,90,80,30,80,26,23,2,15,43,61,14,55,26,30,91],
    #v[100,1,100,1,100,1,4,1,100,1,4,1,100,32,99,9,83,100,18,100,66],
    #v[96,82,96,82,96,82,1,82,96,82,1,82,96,82,1,33,96,96,96,96,92],
    #v[56,57,56,57,56,57,38,57,56,57,38,57,56,57,38,57,56,56,56,56,12],
    #v[0,1,0,1,0,1,5,1,0,1,5,1,0,1,5,1,0,0,0,0,1]]
  | 11 => #[#v[48,84,2,32,85,66,99,62,66,20,48,26,21,10,60,37,65,89,28,34,48],
    #v[77,29,79,53,37,94,15,59,77,18,2,70,25,85,74,97,57,3,89,82,50],
    #v[75,7,34,90,8,84,44,71,20,74,90,19,16,98,50,87,28,98,49,14,28],
    #v[8,51,68,97,40,27,11,2,59,20,94,8,22,3,2,29,53,84,66,75,59],
    #v[7,18,3,31,27,30,95,7,90,77,60,40,99,68,66,9,21,36,27,80,20],
    #v[44,22,0,26,1,61,11,37,22,72,3,94,20,57,36,2,70,82,63,9,80],
    #v[75,5,75,85,62,84,62,5,75,21,16,58,72,50,46,60,81,71,26,54,92],
    #v[100,5,100,5,100,59,17,5,100,5,23,30,88,97,97,27,26,18,55,100,19],
    #v[77,83,77,83,77,83,31,83,77,83,31,83,77,34,67,32,51,77,34,77,2],
    #v[15,95,15,95,15,95,67,95,15,95,67,95,15,95,67,72,15,15,15,15,31],
    #v[5,6,5,6,5,6,54,6,5,6,54,6,5,6,54,6,5,5,5,5,11],
    #v[0,1,0,1,0,1,25,1,0,1,25,1,0,1,25,1,0,0,0,0,1]]
  | 12 => #[#v[44,96,13,64,1,75,84,68,90,42,72,70,53,35,24,74,91,97,13,98,24],
    #v[4,7,10,8,90,39,34,20,32,40,84,58,77,80,30,45,16,55,15,33,25],
    #v[0,71,23,27,70,16,97,63,36,67,75,47,63,94,56,34,27,1,44,81,14],
    #v[100,99,86,38,91,35,65,13,50,25,17,5,36,50,12,79,28,76,13,17,80],
    #v[43,3,47,24,86,80,6,36,40,44,6,33,34,73,25,16,99,28,79,20,10],
    #v[12,72,46,72,41,70,10,75,26,96,54,93,96,82,35,2,81,23,64,31,40],
    #v[13,70,42,45,19,17,92,37,53,49,81,96,90,19,48,57,52,6,61,72,46],
    #v[99,28,99,76,63,5,88,28,99,41,71,93,58,13,44,75,70,54,30,20,60],
    #v[37,13,37,13,37,0,51,13,37,13,82,0,8,37,71,8,26,95,31,37,1],
    #v[38,61,38,61,38,61,86,61,38,61,86,61,38,38,69,77,83,38,69,38,66],
    #v[78,60,78,60,78,60,6,60,78,60,6,60,78,60,6,84,78,78,78,78,56],
    #v[25,26,25,26,25,26,14,26,25,26,14,26,25,26,14,26,25,25,25,25,51],
    #v[0,1,0,1,0,1,19,1,0,1,19,1,0,1,19,1,0,0,0,0,1]]
  | 13 => #[#v[67,71,52,58,8,15,40,13,15,12,1,59,69,75,93,60,65,86,0,11,27],
    #v[48,29,9,73,69,57,85,23,4,87,88,9,12,95,47,88,81,94,2,73,66],
    #v[25,32,38,12,15,67,23,41,99,70,67,49,84,62,7,57,87,6,49,50,41],
    #v[26,91,71,100,95,3,47,42,37,11,58,62,57,65,70,89,91,99,89,89,90],
    #v[12,66,26,86,33,49,100,50,83,95,29,98,11,19,82,38,35,8,92,81,87],
    #v[38,67,61,80,43,43,34,49,37,94,69,16,39,100,89,70,99,64,85,87,45],
    #v[17,81,26,8,4,47,87,29,35,6,14,67,96,28,39,77,7,54,57,71,77],
    #v[13,65,52,93,3,71,44,11,47,21,85,57,8,38,52,55,27,19,82,61,17],
    #v[78,95,78,51,38,46,33,95,78,53,20,7,54,34,70,69,56,72,34,88,39],
    #v[0,46,0,46,0,13,70,46,0,46,42,6,67,6,44,40,80,31,48,0,49],
    #v[74,66,74,66,74,66,64,66,74,66,64,66,74,90,50,91,31,74,25,74,63],
    #v[85,40,85,40,85,40,82,40,85,40,82,40,85,40,82,10,85,85,85,85,70],
    #v[19,20,19,20,19,20,68,20,19,20,68,20,19,20,68,20,19,19,19,19,39],
    #v[0,1,0,1,0,1,58,1,0,1,58,1,0,1,58,1,0,0,0,0,1]]
  | 14 => #[#v[57,43,72,55,79,35,5,13,33,16,85,67,93,86,75,73,2,8,64,62,28],
    #v[2,6,51,41,83,83,65,74,80,17,24,41,62,41,78,28,100,53,99,79,46],
    #v[76,65,35,90,68,100,53,36,38,52,15,69,21,91,10,24,93,89,76,88,50],
    #v[24,19,98,50,32,11,90,69,69,50,23,34,81,51,38,29,39,25,35,22,26],
    #v[46,8,16,48,59,23,16,23,81,64,78,0,65,87,85,88,22,29,0,40,79],
    #v[1,70,94,77,9,28,29,62,65,53,53,88,70,37,99,11,45,23,69,45,13],
    #v[6,64,49,33,88,72,58,20,92,6,97,67,12,83,35,28,48,32,78,31,20],
    #v[26,28,22,14,35,40,14,5,88,71,39,90,61,59,25,93,28,12,28,94,70],
    #v[89,44,73,79,68,24,12,73,74,4,8,3,22,66,36,11,17,69,50,91,18],
    #v[42,88,42,83,50,91,34,88,42,14,1,50,0,66,5,60,14,90,22,93,77],
    #v[13,29,13,29,13,7,74,29,13,29,3,39,86,11,66,57,92,65,80,13,99],
    #v[63,21,63,21,63,21,7,21,63,21,7,21,63,92,1,44,4,63,40,63,9],
    #v[59,88,59,88,59,88,60,88,59,88,60,88,59,88,60,79,59,59,59,59,18],
    #v[58,59,58,59,58,59,69,59,58,59,69,59,58,59,69,59,58,58,58,58,16],
    #v[0,1,0,1,0,1,31,1,0,1,31,1,0,1,31,1,0,0,0,0,1]]
  | 15 => #[#v[70,53,8,40,51,86,18,0,88,50,19,60,39,49,53,74,31,76,10,73,47],
    #v[8,7,32,47,92,11,36,41,49,24,25,18,16,75,60,69,63,25,82,40,70],
    #v[25,52,37,52,85,67,8,67,16,86,35,0,43,86,76,34,70,47,80,50,19],
    #v[41,65,23,0,57,2,29,73,99,49,19,89,12,5,11,14,96,71,12,52,22],
    #v[30,52,96,39,6,74,69,41,5,29,83,71,85,15,64,49,41,93,5,35,28],
    #v[41,34,43,57,35,62,46,5,34,84,92,35,16,15,35,62,93,67,42,95,11],
    #v[20,85,56,29,40,59,50,2,48,63,4,17,29,86,75,26,63,15,65,56,48],
    #v[30,8,70,54,83,3,88,9,24,29,20,84,85,48,35,99,71,83,26,28,67],
    #v[0,97,59,36,30,72,90,12,1,48,64,1,71,65,31,69,25,62,28,58,23],
    #v[24,33,40,24,97,55,5,15,56,80,51,71,81,67,47,93,5,12,61,27,3],
    #v[2,32,2,81,69,80,81,32,2,14,83,77,21,63,99,81,52,69,38,50,76],
    #v[41,28,41,28,41,7,94,28,41,28,83,93,29,93,33,60,39,18,36,41,62],
    #v[71,47,71,47,71,47,91,47,71,47,91,47,71,38,26,99,11,71,95,71,23],
    #v[49,27,49,27,49,27,39,27,49,27,39,27,49,27,39,7,49,49,49,49,99],
    #v[31,32,31,32,31,32,79,32,31,32,79,32,31,32,79,32,31,31,31,31,63],
    #v[0,1,0,1,0,1,52,1,0,1,52,1,0,1,52,1,0,0,0,0,1]]
  | 16 => #[#v[55,19,92,3,31,10,11,69,78,73,80,1,68,32,27,81,28,41,82,70,87],
    #v[65,99,100,47,23,51,82,49,85,70,13,34,82,98,6,43,36,15,21,91,78],
    #v[79,13,67,75,28,10,97,20,9,71,34,61,95,53,100,67,15,53,1,64,76],
    #v[76,3,88,31,85,28,5,68,97,23,39,16,29,12,97,20,56,68,34,52,88],
    #v[47,22,26,42,57,18,8,11,85,48,79,79,21,100,62,89,37,74,26,67,11],
    #v[78,42,100,7,96,11,31,75,83,76,69,50,98,46,9,43,9,50,47,20,44],
    #v[73,45,100,8,22,78,89,67,88,90,73,60,21,26,45,11,27,39,98,24,91],
    #v[84,48,99,91,61,4,48,49,62,61,0,83,74,23,34,27,19,25,35,29,66],
    #v[99,60,62,61,82,60,97,11,50,43,32,96,73,0,47,39,43,98,1,65,92],
    #v[54,19,55,60,23,20,74,30,41,70,35,13,88,29,95,27,95,16,58,53,12],
    #v[25,97,19,60,33,78,85,97,57,18,97,61,55,51,53,47,15,89,16,96,1],
    #v[94,10,94,0,20,57,52,10,94,63,84,25,87,59,80,61,33,89,15,22,46],
    #v[46,37,46,37,46,74,47,37,46,37,3,64,17,29,68,1,55,70,34,46,92],
    #v[62,66,62,66,62,66,59,66,62,66,59,66,62,46,42,73,46,62,32,62,93],
    #v[75,10,75,10,75,10,47,10,75,10,47,10,75,10,47,6,75,75,75,75,50],
    #v[52,53,52,53,52,53,45,53,52,53,45,53,52,53,45,53,52,52,52,52,4],
    #v[0,1,0,1,0,1,78,1,0,1,78,1,0,1,78,1,0,0,0,0,1]]
  | 17 => #[#v[81,1,3,21,78,17,72,52,86,6,0,59,60,81,55,29,10,34,59,99,24],
    #v[71,15,92,32,40,1,35,83,41,21,72,3,28,17,63,21,23,70,16,49,25],
    #v[33,6,6,6,90,22,18,4,77,38,86,52,77,54,20,49,36,41,86,11,14],
    #v[34,47,12,33,57,91,58,62,55,21,8,8,22,38,90,87,84,77,37,27,80],
    #v[93,98,64,26,23,18,1,26,53,6,45,61,70,15,62,98,76,40,4,90,10],
    #v[32,46,62,42,93,9,57,44,13,16,44,55,39,1,40,39,98,49,66,50,40],
    #v[90,5,20,66,0,62,82,62,26,31,88,71,13,62,39,72,27,68,74,80,46],
    #v[22,58,13,52,79,87,15,61,40,67,11,57,37,55,73,43,96,7,78,54,60],
    #v[42,76,3,56,65,61,92,75,52,89,42,47,24,15,82,26,67,12,30,16,1],
    #v[64,50,38,94,9,10,100,4,28,6,51,23,74,66,78,0,82,41,38,53,66],
    #v[7,84,92,62,58,92,55,14,10,5,79,3,89,86,31,93,97,9,77,54,56],
    #v[38,93,52,8,25,60,19,46,83,77,99,38,38,96,27,56,46,47,48,72,51],
    #v[56,40,56,20,53,22,23,40,56,38,21,97,94,71,16,88,51,44,95,1,1],
    #v[47,24,47,24,47,80,47,24,47,24,17,88,13,15,76,9,44,17,52,47,57],
    #v[39,57,39,57,39,57,94,57,39,57,94,57,39,53,80,46,36,39,30,39,73],
    #v[61,98,61,98,61,98,90,98,61,98,90,98,61,98,90,13,61,61,61,61,22],
    #v[78,79,78,79,78,79,55,79,78,79,55,79,78,79,55,79,78,78,78,78,56],
    #v[0,1,0,1,0,1,24,1,0,1,24,1,0,1,24,1,0,0,0,0,1]]
  | 18 => #[#v[33,22,73,89,80,62,96,6,53,61,2,35,57,43,42,75,74,38,61,26,65],
    #v[82,28,83,36,99,27,99,93,36,30,44,80,43,68,29,0,86,63,15,86,13],
    #v[14,38,75,40,93,64,29,23,47,31,27,74,64,7,38,45,39,10,61,77,80],
    #v[73,6,59,48,88,19,100,29,50,29,6,27,69,32,17,60,13,17,40,40,82],
    #v[57,78,73,19,52,35,29,51,84,73,23,77,57,0,78,99,1,82,75,2,86],
    #v[40,27,59,66,21,81,61,60,32,74,72,41,8,50,8,58,12,20,4,84,41],
    #v[58,85,95,43,98,61,30,18,89,20,51,0,98,72,2,18,13,65,20,76,32],
    #v[35,8,66,1,82,7,80,78,95,86,53,27,26,5,58,97,39,78,10,88,11],
    #v[17,26,42,52,77,83,0,30,22,86,57,97,95,42,11,2,27,48,22,3,49],
    #v[11,91,0,9,74,0,70,57,10,39,58,43,81,19,78,56,6,99,90,58,2],
    #v[59,15,40,46,69,68,23,84,62,10,42,16,61,75,25,5,22,47,24,40,17],
    #v[22,43,71,79,36,9,88,75,9,5,93,22,68,27,6,56,64,13,71,78,75],
    #v[91,23,34,45,69,83,87,59,45,93,17,87,74,61,81,19,80,76,47,40,49],
    #v[34,41,34,26,51,27,56,41,34,71,59,91,11,54,41,25,1,39,77,47,66],
    #v[20,50,20,50,20,55,75,50,20,50,35,32,93,36,74,30,74,11,88,20,42],
    #v[39,87,39,87,39,87,55,87,39,87,55,87,39,2,49,81,84,39,19,39,68],
    #v[8,33,8,33,8,33,28,33,8,33,28,33,8,33,28,87,8,8,8,8,17],
    #v[24,25,24,25,24,25,82,25,24,25,82,25,24,25,82,25,24,24,24,24,49],
    #v[0,1,0,1,0,1,71,1,0,1,71,1,0,1,71,1,0,0,0,0,1]]
  | 19 => #[#v[13,14,58,57,67,82,89,63,30,80,10,85,30,6,92,64,42,8,12,94,3],
    #v[72,2,1,25,27,8,83,74,90,31,65,97,84,84,82,24,97,84,8,32,41],
    #v[64,3,36,93,32,62,15,58,40,16,37,45,26,83,17,36,99,82,15,78,27],
    #v[33,57,57,18,95,28,91,35,18,34,91,49,29,8,67,29,23,94,49,89,10],
    #v[48,54,67,64,94,34,32,96,64,65,72,78,50,60,35,96,18,65,11,22,77],
    #v[56,85,67,41,67,6,13,45,77,51,84,58,90,64,21,68,41,72,41,28,5],
    #v[70,15,51,91,100,68,24,71,94,3,11,74,8,19,43,28,44,42,44,65,31],
    #v[70,45,84,87,63,23,86,38,39,99,31,63,61,27,91,47,39,72,38,13,58],
    #v[86,56,57,83,75,4,72,42,68,36,51,53,58,64,69,12,87,78,87,0,38],
    #v[46,80,71,70,29,2,65,97,35,65,78,97,4,62,15,31,41,100,57,75,84],
    #v[43,69,35,91,27,17,33,52,54,80,37,100,12,7,37,50,35,88,45,53,7],
    #v[6,37,50,97,1,82,46,98,76,41,43,33,98,52,37,86,43,76,49,4,19],
    #v[4,30,76,69,29,92,81,9,29,98,7,41,85,33,32,1,79,58,35,58,38],
    #v[47,59,23,83,98,71,87,29,63,93,58,95,54,24,72,14,74,49,67,17,45],
    #v[41,85,41,29,48,0,35,85,41,39,44,9,60,70,34,22,73,8,22,7,47],
    #v[97,41,97,41,97,66,12,41,97,41,31,51,85,80,72,5,19,77,38,97,28],
    #v[91,61,91,61,91,61,47,61,91,61,47,61,91,14,83,36,3,91,87,91,7],
    #v[69,6,69,6,69,6,15,6,69,6,15,6,69,6,15,94,69,69,69,69,38],
    #v[71,72,71,72,71,72,29,72,71,72,29,72,71,72,29,72,71,71,71,71,42],
    #v[0,1,0,1,0,1,92,1,0,1,92,1,0,1,92,1,0,0,0,0,1]]
  | 20 => #[#v[8,99,25,70,17,39,47,90,73,1,15,98,85,75,66,45,31,84,64,69,50],
    #v[8,34,0,91,34,14,40,96,80,3,82,65,10,49,100,38,36,47,5,19,10],
    #v[50,98,85,77,85,58,89,53,42,28,29,100,84,82,4,99,96,42,79,45,46],
    #v[26,4,79,18,53,82,17,24,98,75,86,75,30,2,70,24,68,77,30,94,32],
    #v[40,76,15,66,53,24,8,36,76,48,95,95,37,10,52,34,81,86,49,82,4],
    #v[94,50,12,19,72,51,27,34,34,93,69,85,56,55,65,6,22,54,0,9,16],
    #v[68,56,11,92,50,95,23,14,32,55,85,62,51,66,83,90,75,74,0,34,79],
    #v[33,48,13,8,44,36,7,29,15,41,73,17,52,81,18,11,67,52,5,8,24],
    #v[78,58,68,76,77,39,45,87,51,90,28,32,94,63,3,74,18,6,96,11,61],
    #v[64,86,84,67,74,79,7,42,9,21,32,77,7,54,89,1,22,81,58,75,87],
    #v[92,2,0,50,49,43,38,16,65,99,42,44,36,33,58,41,73,0,30,55,83],
    #v[33,68,26,27,69,9,78,84,7,65,51,89,0,98,24,17,81,99,26,37,81],
    #v[31,30,85,72,64,44,61,4,91,52,7,65,20,60,67,67,37,97,45,35,61],
    #v[34,54,67,57,50,78,49,50,6,19,2,96,75,55,91,81,22,47,65,90,43],
    #v[55,19,25,35,64,1,27,83,82,21,86,3,38,95,23,6,22,100,62,93,9],
    #v[67,72,67,78,26,24,97,72,67,70,11,51,33,36,91,88,47,8,63,85,29],
    #v[36,7,36,7,36,26,75,7,36,7,98,97,7,96,55,89,28,32,43,36,83],
    #v[0,21,0,21,0,21,85,21,0,21,85,21,0,8,68,36,30,0,16,0,61],
    #v[97,0,97,0,97,0,97,0,97,0,97,0,97,0,97,68,97,97,97,97,94],
    #v[92,93,92,93,92,93,50,93,92,93,50,93,92,93,50,93,92,92,92,92,84],
    #v[0,1,0,1,0,1,81,1,0,1,81,1,0,1,81,1,0,0,0,0,1]]
  | _ => #[]

private def observationLower : Array (List (Fin 21 × ℕ)) :=
  #[[(0,1)],
    [(0,1),(1,1)],
    [(0,82),(1,69),(2,1)],
    [(0,79),(1,55),(2,27),(3,1)],
    [(0,5),(1,8),(2,88),(3,74),(4,1)],
    [(0,37),(1,82),(2,95),(4,80),(5,1)],
    [(0,59),(1,89),(2,73),(3,4),(4,35),(5,58),(6,1)],
    [(0,42),(1,71),(2,55),(3,83),(4,52),(5,59),(6,82),(7,1)],
    [(0,35),(1,26),(2,44),(3,89),(4,22),(5,96),(6,72),(7,100),(8,1)],
    [(0,8),(1,87),(2,92),(3,61),(4,62),(5,38),(6,35),(7,88),(8,29),(9,1)],
    [(0,62),(1,54),(2,85),(3,81),(4,26),(5,50),(6,32),(7,60),(8,52),(9,23),(10,1)],
    [(0,42),(1,94),(2,98),(3,43),(4,45),(5,95),(6,71),(7,28),(8,71),(9,18),(10,31),(11,1)],
    [(0,67),(1,27),(2,48),(3,35),(4,48),(5,60),(6,80),(7,30),(8,18),(9,46),(10,60),(11,16),(12,1)],
    [(0,80),(1,34),(2,79),(3,73),(4,27),(5,38),(6,95),(7,66),(8,43),(9,88),(10,57),(11,2),(12,
      28),(13,1)],
    [(0,70),(1,97),(2,56),(3,87),(4,46),(5,23),(6,89),(7,3),(8,94),(9,34),(10,79),(11,42),(12,
      96),(13,67),(14,1)],
    [(0,21),(1,20),(2,68),(3,75),(4,21),(5,89),(6,45),(7,64),(8,64),(9,77),(10,37),(11,81),(12,
      99),(13,44),(14,24),(15,1)],
    [(0,55),(1,79),(2,63),(3,63),(4,47),(5,61),(6,35),(7,45),(8,88),(9,5),(10,43),(11,57),(12,
      18),(13,1),(14,93),(15,86),(16,1)],
    [(1,9),(2,18),(3,91),(4,25),(5,100),(6,39),(7,10),(8,76),(9,49),(10,61),(11,33),(12,96),(13,
      90),(14,65),(15,5),(16,6),(17,1)],
    [(0,50),(1,14),(2,61),(3,45),(4,78),(5,87),(6,74),(7,2),(8,30),(9,28),(10,84),(11,65),(12,
      62),(13,65),(14,85),(15,77),(16,9),(17,60),(18,1)],
    [(0,62),(1,93),(2,33),(3,75),(4,77),(5,29),(6,29),(7,56),(8,65),(9,78),(10,84),(11,94),(12,
      38),(13,33),(14,12),(15,77),(16,90),(17,16),(18,1),(19,1)],
    [(1,87),(2,73),(3,38),(4,6),(5,24),(6,74),(7,63),(8,95),(9,36),(10,51),(11,16),(12,19),(13,
      11),(14,95),(15,4),(16,54),(17,39),(18,29),(19,65),(20,1)]]

private def observationUpper : Array (Array ℕ) :=
  #[#[8,99,25,70,17,39,47,90,73,1,15,98,85,75,66,45,31,84,64,69,50],
    #[36,76,21,17,76,94,6,7,2,67,68,26,75,34,94,5,64,42,51,61],
    #[63,59,43,100,51,36,37,10,34,98,6,69,23,23,37,50,13,59,19],
    #[22,48,19,59,96,17,20,55,87,5,7,41,71,82,85,90,42,92],
    #[71,24,65,73,90,91,98,58,21,20,48,61,56,79,73,18,78],
    #[45,28,82,83,45,19,62,3,44,21,31,65,20,41,66,67],
    #[14,7,24,81,42,47,41,41,37,40,51,91,81,65,95],
    #[99,45,81,2,52,67,28,60,46,52,28,58,30,19],
    #[15,52,23,95,78,98,6,55,96,99,96,67,2],
    #[86,2,82,46,34,47,81,86,77,73,46,35],
    #[24,69,91,76,74,42,47,77,18,90,11],
    #[53,98,90,29,23,86,9,50,5,80],
    #[71,79,21,11,58,21,100,4,96],
    #[18,15,36,29,62,22,58,35],
    #[48,2,81,70,7,24,3],
    #[35,32,74,83,22,89],
    #[20,71,54,86,19],
    #[10,100,38,52],
    #[49,71,99],
    #[58,10],
    #[21]]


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

private theorem storedRow_eq (s : ℕ) (hs : s < 21) (i : Fin (s+1)) :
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

private def storedObservation : Matrix (Fin 21) (Fin 21) F :=
  of fun i j => (storedRow 20 i.val).get j

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Check the sparse factorization of the first twenty-one observation rows.
private theorem observation_mod : (observation (2 : F) 20).det ≠ 0 := by
  have h : observation (2 : F) 20 = storedObservation := by
    rw [observation_def]
    funext i j
    exact congrArg (fun r : Vector F 21 => r.get j) (storedRow_eq 20 (by decide) i)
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
