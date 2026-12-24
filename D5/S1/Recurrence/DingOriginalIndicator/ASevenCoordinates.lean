/- GID: D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: The sixteen modulus-seven series coordinates are independent over the polynomial ring. -/

import D5.S1.Recurrence.DingOriginalIndicator.ASevenDigitModel
import D5.S1.Recurrence.DingDualIndicator.AFiveCoordinates
import D5.S1.Recurrence.DingDualIndicator.AFourMahlerOrder

/-! The digit recurrence gives a degree-one system. The coefficient test and
binary sections exclude every nonzero polynomial relation. -/

open scoped BigOperators Matrix
open Matrix

namespace D5.S1.Recurrence.DingOriginalIndicator.ASeven

open DingDualIndicator
open AFour (det_ne_zero_of_evaluation rational_det_of_modular)
open AFive (coeff_shifted section_degree_one)

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ
private abbrev F := ZMod 101

/-- The pencil of digit matrices evaluated at the given argument. -/
def transition {R : Type*} [CommRing R] (x : R) : Matrix (Fin 16) (Fin 16) R :=
  of fun i j => (evenDigit i j : R) + x * (oddDigit i j : R)

theorem map_transition {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    (transition x).map f = transition (f x) := by
  ext i j
  simp [transition]

/-- The formal series whose coefficients are the source-derived digit vectors. -/
def coordinates (i : Fin 16) : Series :=
  PowerSeries.mk fun n => (digitVector n i : ℚ)

/-- The ordinary generating series of the original modulus-seven sequence. -/
def aSevenSeries : PowerSeries ℚ := indicatorSeries (sourceSolution 7).val

theorem series_output : aSevenSeries = output ⬝ᵥ coordinates := by
  ext n
  simp only [aSevenSeries, indicatorSeries, PowerSeries.coeff_mk, dotProduct, map_sum]
  have hf (i : Fin 16) : (output i : Series) = PowerSeries.C (output i : ℚ) := by
    fin_cases i <;> simp [output]
  simpa only [hf, PowerSeries.coeff_C_mul, coordinates, PowerSeries.coeff_mk, dotProduct]
    using digitVector_read n

private theorem coeff_transition (i j : Fin 16) (f : Series) (n : ℕ) :
    PowerSeries.coeff n (transition (PowerSeries.X : Series) i j * twice f) =
      if n % 2 = 0 then (evenDigit i j : ℚ) * PowerSeries.coeff (n/2) f
      else (oddDigit i j : ℚ) * PowerSeries.coeff (n/2) f := by
  change PowerSeries.coeff n (((evenDigit i j : Series) +
    PowerSeries.X * (oddDigit i j : Series)) * twice f) = _
  rw [add_mul, map_add, mul_assoc, mul_left_comm PowerSeries.X]
  simp only [PowerSeries.coeff_natCast_mul, coeff_shifted, twice, expand,
    PowerSeries.coeff_expand]
  by_cases h : n % 2 = 0
  · simp [h, show 2 ∣ n by omega]
  · simp [show ¬ 2 ∣ n by omega, show n % 2 = 1 by omega]

theorem coordinates_recurrence :
    coordinates = transition (PowerSeries.X : Series) *ᵥ (twice ∘ coordinates) := by
  funext i
  ext n
  simp only [mulVec, dotProduct, map_sum, Function.comp_apply, coeff_transition,
    coordinates, PowerSeries.coeff_mk]
  by_cases h : n % 2 = 0
  · have hn : 2 * (n/2) = n := by omega
    have hd := congrArg (Nat.cast : ℕ → ℚ) (congrFun (digitVector_even (n/2)) i)
    simpa only [h, hn, if_true, if_false, mulVec, dotProduct, Nat.cast_sum, Nat.cast_mul]
      using hd
  · have hn : 2 * (n/2)+1 = n := by omega
    have hd := congrArg (Nat.cast : ℕ → ℚ) (congrFun (digitVector_odd (n/2)) i)
    simpa only [h, hn, if_true, if_false, mulVec, dotProduct, Nat.cast_sum, Nat.cast_mul]
      using hd

private theorem transition_degree (i j : Fin 16) :
    (transition (Polynomial.X : Poly) i j).natDegree ≤ 1 := by
  change ((evenDigit i j : Poly) + Polynomial.X * (oddDigit i j : Poly)).natDegree ≤ 1
  apply Polynomial.natDegree_add_le_of_degree_le
  · rw [Polynomial.natDegree_natCast]
    decide
  · simpa only [Nat.add_zero] using Polynomial.natDegree_mul_le_of_le
      (Polynomial.natDegree_X (R := ℚ)).le (Polynomial.natDegree_natCast (oddDigit i j)).le

/-! The coefficient test has columns for the coordinates followed by their shifts by one. -/

private def sample : ℕ → ℕ → Vector ℕ 16
  | 0, _ => Vector.ofFn (digitVector 0)
  | t+1, n =>
    let prev := sample t (n/2)
    Vector.ofFn ((if n % 2 = 0 then evenDigit else oddDigit) *ᵥ prev.get)

private theorem sample_eq (t n : ℕ) (hn : n < 2^t) : (sample t n).get = digitVector n := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    funext i
    change (Vector.ofFn (digitVector 0))[i.val]'i.isLt = _
    exact Vector.getElem_ofFn i.isLt
  | succ t ih =>
    have hm : n/2 < 2^t := by rw [pow_succ] at hn; omega
    have hstep : (sample (t+1) n).get =
        (if n % 2 = 0 then evenDigit else oddDigit) *ᵥ (sample t (n/2)).get := by
      funext i
      change (Vector.ofFn _)[i.val]'i.isLt = _
      exact Vector.getElem_ofFn i.isLt
    rw [hstep, ih _ hm]
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h, ← digitVector_even, show 2*(n/2) = n by omega]
    · rw [ite_eq_right h, ← digitVector_odd, show 2*(n/2)+1 = n by omega]

private def testIndex : Fin 32 → ℕ :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,23,24,
    26,27,32,36,37,39,44,48]

private def coefficientColumn : Fin 32 ≃ Fin 2 × Fin 16 :=
  (finProdFinEquiv (m := 2) (n := 16)).symm

private def coefficientTest : Matrix (Fin 32) (Fin 32) ℕ :=
  of fun i j =>
    let (shift, coord) := coefficientColumn j
    if shift.val ≤ testIndex i then (sample 6 (testIndex i - shift.val)).get coord else 0

private theorem coefficientTest_entry (i j : Fin 32) :
    (coefficientTest i j : ℚ) =
      if (coefficientColumn j).1.val ≤ testIndex i then
        PowerSeries.coeff (testIndex i - (coefficientColumn j).1.val)
          (coordinates (coefficientColumn j).2)
      else 0 := by
  have hi : testIndex i < 2^6 := by fin_cases i <;> decide
  simp only [coefficientTest, Matrix.of_apply]
  split_ifs with h
  · rw [coordinates, PowerSeries.coeff_mk, sample_eq 6 _ (lt_of_le_of_lt (Nat.sub_le ..) hi)]
  · simp

private def sampleRows : Vector (Vector ℕ 16) 49 :=
  #v[#v[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,1,3,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,3,2,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,2,3,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,3,1,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,1,4,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,4,3,0],
     #v[0,0,0,0,0,0,0,0,0,3,5,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,2,5,0],
     #v[0,0,0,0,0,5,3,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,3,4,0],
     #v[0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,1,5,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,5,4,0,0,0],
     #v[0,4,7,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7],
     #v[0,0,0,0,0,0,0,0,0,0,0,3,8,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,8,5,0,0,0],
     #v[0,5,7,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7],
     #v[0,2,7,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7],
     #v[0,0,0,0,0,0,0,5,8,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,8,3,0,0,0,0,0,0,0],
     #v[0,3,7,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7],
     #v[0,0,0,0,0,0,0,4,5,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,5,1,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,1,6,0],
     #v[0,0,0,0,0,6,5,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,5,9,0],
     #v[0,0,0,0,0,9,4,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,4,11,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,11,7,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,3,11,0],
     #v[0,0,0,0,0,11,8,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,8,13,0],
     #v[0,0,0,0,0,13,5,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,5,12,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,12,7,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14],
     #v[0,0,0,2,9,0,0,0,0,0,0,0,0,0,0,0]]

set_option maxHeartbeats 5000000 in
-- Check the stored vectors against the digit recursion one index at a time.
private theorem sampleRows_eq (n : Fin 49) : sampleRows.get n = sample 6 n.val := by
  fin_cases n <;> decide +kernel

private def storedTest : Matrix (Fin 32) (Fin 32) F :=
  of fun i j =>
    let (shift, coord) := coefficientColumn j
    if shift.val ≤ testIndex i then
      (sampleRows.get ⟨testIndex i - shift.val, by
        have hi : testIndex i < 49 := by fin_cases i <;> decide
        exact lt_of_le_of_lt (Nat.sub_le ..) hi⟩).get coord
    else 0

private theorem storedTest_eq :
    storedTest = coefficientTest.map (Nat.castRingHom F) := by
  funext i j
  simp only [storedTest, coefficientTest, of_apply, Matrix.map_apply]
  split
  · rw [sampleRows_eq]
    rfl
  · exact (map_zero (Nat.castRingHom F)).symm

private def pivotOrder : Equiv.Perm (Fin 32) :=
  Equiv.swap (1 : Fin 32) 18 *
  Equiv.swap (2 : Fin 32) 21 *
  Equiv.swap (3 : Fin 32) 18 *
  Equiv.swap (4 : Fin 32) 27 *
  Equiv.swap (5 : Fin 32) 13 *
  Equiv.swap (6 : Fin 32) 15 *
  Equiv.swap (7 : Fin 32) 13 *
  Equiv.swap (8 : Fin 32) 24 *
  Equiv.swap (9 : Fin 32) 10 *
  Equiv.swap (10 : Fin 32) 18 *
  Equiv.swap (11 : Fin 32) 13 *
  Equiv.swap (12 : Fin 32) 15 *
  Equiv.swap (15 : Fin 32) 19 *
  Equiv.swap (16 : Fin 32) 30 *
  Equiv.swap (17 : Fin 32) 22 *
  Equiv.swap (18 : Fin 32) 29 *
  Equiv.swap (19 : Fin 32) 21 *
  Equiv.swap (20 : Fin 32) 28 *
  Equiv.swap (22 : Fin 32) 24 *
  Equiv.swap (23 : Fin 32) 24 *
  Equiv.swap (24 : Fin 32) 25 *
  Equiv.swap (25 : Fin 32) 26 *
  Equiv.swap (26 : Fin 32) 27

private def lowerRows : Vector (Vector F 32) 32 :=
  #v[#v[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,77,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,21,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,69,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,68,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,68,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,41,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,5,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,93,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,81,100,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,28,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,61,52,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,34,100,0,0,0,0,0,0,0,0,0,0,47,1,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,69,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,70,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,1,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,81,2,0,0,0,0,0,0,35,0,32,68,1,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,34,51,0,0,0,0,0,0,0,0,0,0,0,0,0,0,84,67,2,1,0,0,0,0,0],
     #v[0,51,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,1,3,0,0,0,0,0,0,0,0,0,0,3,0,0,0,5,1,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,21,51,0,0,0,0,0,0,34,0,0,0,100,100,1,0,1,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,34,2,0,0,0,0,0,0,0,0,87,100,2,0,1,0,42,2,82,1,0],
     #v[0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,99,0,0,0,0,54,100,0,0,0,0,3,1,80,1,1]]

private def upperRows : Vector (Vector F 32) 32 :=
  #v[#v[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,4,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,4,0,0,0],
     #v[0,0,74,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,0,0,0,0],
     #v[0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,97,0,0,0,0,9,4,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,5,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5,0],
     #v[0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0],
     #v[0,0,0,0,0,0,0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,72,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,96,0,0,0,0,0,0,7],
     #v[0,0,0,0,0,0,0,0,0,3,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,3,0],
     #v[0,0,0,0,0,0,0,0,0,0,65,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,31,99,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,0,0,0,3,2,0,0,66,99,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,0,0,0,0,0,0,0,0,0,0,3,5,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,5,3,0,0,79,98,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,4,7,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,0,0,0,0,4,1,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,87,0,0,0,0,0,0,0,0,0,0,0,0,7],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,100,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,75,90,97,4,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,46,0,0,52,53,0,0,5,2,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,0,0,81,34,3,1,64,4,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,98,99,0,0,100,2,0,0,0],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,0,0,50,1,0,0,54],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,69,66,70,27,31,65],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,36,29,47,39,36],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,99,0,0,7],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,73],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,94],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,69],
     #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7]]

private def lowerFactor : Matrix (Fin 32) (Fin 32) F :=
  of fun i j => if j ≤ i then (lowerRows.get i).get j else 0

private def upperFactor : Matrix (Fin 32) (Fin 32) F :=
  of fun i j => if i ≤ j then (upperRows.get i).get j else 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Check the product against each permuted coefficient row modulo 101.
private theorem factorization :
    lowerFactor * upperFactor = storedTest.submatrix pivotOrder id := by
  have h (i : Fin 32) : ((List.finRange 32).all fun j =>
      decide ((lowerFactor * upperFactor) i j = storedTest (pivotOrder i) j)) = true := by
    fin_cases i <;> decide +kernel
  funext i j
  exact of_decide_eq_true (List.all_eq_true.mp (h i) j (by simp))

set_option maxRecDepth 4000 in
private theorem coefficientTest_det : (coefficientTest.map (Nat.castRingHom F)).det = 79 := by
  have hL : lowerFactor.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [lowerFactor, not_le.mpr hij]
  have hU : upperFactor.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [upperFactor, not_le.mpr hij]
  have h := congrArg Matrix.det factorization
  rw [det_mul, det_of_isLowerTriangular _ hL, det_of_isUpperTriangular hU, det_permute,
    storedTest_eq] at h
  have lowerDiag : (∏ i : Fin 32, lowerFactor i i) = 1 := by decide +kernel
  have upperDiag : (∏ i : Fin 32, upperFactor i i) = 22 := by decide +kernel
  have hsign : Equiv.Perm.sign pivotOrder = -1 := by
    simp [pivotOrder, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
  rw [lowerDiag, upperDiag, hsign] at h
  change (1 : F) * 22 = (-1 : F) * (coefficientTest.map (Nat.castRingHom F)).det at h
  rw [one_mul, neg_one_mul] at h
  rw [← neg_eq_iff_eq_neg.mpr h]
  decide +kernel

set_option maxRecDepth 2000 in
/-- A coordinate relation whose coefficients have degree at most one must vanish. -/
theorem bounded_relation_zero (p : Fin 16 → Poly)
    (hdegree : ∀ i, (p i).natDegree ≤ 1) (hp : (emb ∘ p) ⬝ᵥ coordinates = 0) : p = 0 := by
  let A := coefficientTest.map (Nat.castRingHom ℚ)
  let v : Fin 32 → ℚ := fun j => (p (coefficientColumn j).2).coeff (coefficientColumn j).1.val
  have hA : A.det ≠ 0 := rational_det_of_modular _
    (coefficientTest_det.trans_ne (by decide : (79 : F) ≠ 0))
  have hAv : A *ᵥ v = 0 := by
    funext i
    have h := congrArg (PowerSeries.coeff (testIndex i)) hp
    simp only [dotProduct, Function.comp_apply, map_zero, map_sum,
      ATwo.coeff_poly_mul_of_degree_le_one _ (hdegree _)] at h
    change (∑ j : Fin 32, (coefficientTest i j : ℚ) * v j) = 0
    simp only [v, coefficientTest_entry, mul_comm (ite _ _ _) (_ : ℚ)]
    rw [← coefficientColumn.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simpa using h
  have hv : v = 0 :=
    vecMul_eq_zero_of_det_ne_zero (by simpa using hA : Aᵀ.det ≠ 0)
      (by simpa only [vecMul_transpose] using hAv)
  funext i
  apply Polynomial.ext
  intro n
  by_cases hn : n < 2
  · have he := congrFun hv (coefficientColumn.symm (⟨n, hn⟩, i))
    simpa [v] using he
  · rw [Pi.zero_apply, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegree i) (by omega))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
set_option cbv.maxSteps 8000000 in
-- Evaluate the sixteen by sixteen transition matrix modulo 101.
private theorem transition_det_ne_zero : (transition (Polynomial.X : Poly)).det ≠ 0 := by
  have hdet : (transition (2 : F)).det = 87 := by
    rw [det_small]
    cbv
  refine det_ne_zero_of_evaluation _ (transition (2 : ℤ)) (transition (2 : F)) 2 ?_ ?_ ?_
  · rw [map_transition, map_transition, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_ofNat]
  · rw [map_transition, map_ofNat]
  · exact hdet.trans_ne (by decide : (87 : F) ≠ 0)

set_option maxHeartbeats 1000000 in
-- Elaborate the matrix and series ring maps at their concrete coefficient types.
/-- A polynomial row annihilating the coordinate vector vanishes in every entry. -/
theorem independent_coordinates (p : Fin 16 → Poly) (hp : (emb ∘ p) ⬝ᵥ coordinates = 0) :
    p = 0 := by
  suffices h : ∀ D : ℕ, ∀ r : Fin 16 → Poly, (∀ i, (r i).natDegree ≤ D) →
      (emb ∘ r) ⬝ᵥ coordinates = 0 → r = 0 by
    exact h (∑ i, (p i).natDegree) p (fun i =>
      Finset.single_le_sum (f := fun j : Fin 16 => (p j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hp
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro r hr hrV
    by_cases hD : D ≤ 1
    · exact bounded_relation_zero r (fun i => (hr i).trans hD) hrV
    let q := r ᵥ* transition (Polynomial.X : Poly)
    have hq (i : Fin 16) : (q i).natDegree ≤ D+1 := by
      change (∑ j : Fin 16, r j * transition (Polynomial.X : Poly) j i).natDegree ≤ D+1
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
      ih ((D+1)/2) (by omega) _ (fun i => section_degree_one k _ _ (hq i))
        (section_relation (by decide) k q coordinates hqV)
    apply vecMul_eq_zero_of_det_ne_zero transition_det_ne_zero
    change q = 0
    funext i
    exact eq_zero_of_sections (by decide) _ (fun k => congrFun (hs k) i)

end D5.S1.Recurrence.DingOriginalIndicator.ASeven
