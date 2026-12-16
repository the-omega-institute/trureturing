/- GID: D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/AFiveCoordinates
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: The twelve modulus-five series coordinates are polynomially independent. -/

import D5.S1.Recurrence.DingDualIndicator.AFiveDigitModel
import D5.S1.Recurrence.DingDualIndicator.ATwoMahlerOrder

/-! The original recurrence yields a degree-one system. A finite coefficient
determinant and binary sections establish independence at every degree. -/

open scoped BigOperators Matrix
open Matrix

namespace D5.S1.Recurrence.DingDualIndicator.AFive

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ

/-- The transition evaluated at the indicated argument. -/
def transition {R : Type*} [CommRing R] (x : R) : Matrix (Fin 12) (Fin 12) R :=
  of fun i j => (evenDigit i j : R) + x * (oddDigit i j : R)

theorem map_transition {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    (transition x).map f = transition (f x) := by
  ext i j
  simp [transition]

/-- Twelve series obtained from the source-derived digit coordinates. -/
noncomputable def coordinates (i : Fin 12) : Series :=
  PowerSeries.mk fun n => (digitVector n i : ℚ)

/-- Ordinary generating series of the original sequence. -/
noncomputable def aFiveSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (aFive n : ℚ)

theorem series_output : aFiveSeries = output ⬝ᵥ coordinates := by
  ext n
  rw [PowerSeries.coeff_mk, dotProduct, map_sum]
  simpa [output, Fin.sum_univ_succ, coordinates] using digitVector_read n

private theorem coeff_shifted (f : Series) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * twice f) =
      if n % 2 = 1 then PowerSeries.coeff (n/2) f else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, twice, expand, PowerSeries.coeff_expand]
    by_cases hn : 2 ∣ n
    · rw [if_pos hn, if_pos (by omega)]
      congr 1
      omega
    · rw [if_neg hn, if_neg (by omega)]

private theorem coeff_transition (i j : Fin 12) (f : Series) (n : ℕ) :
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
  · simp [h, show ¬ 2 ∣ n by omega, show n % 2 = 1 by omega]

theorem coordinates_recurrence :
    coordinates = transition (PowerSeries.X : Series) *ᵥ (twice ∘ coordinates) := by
  funext i
  ext n
  simp only [mulVec, dotProduct, map_sum, Function.comp_apply, coeff_transition,
    coordinates, PowerSeries.coeff_mk]
  by_cases h : n % 2 = 0
  · have hn : 2 * (n/2) = n := by omega
    have hd := congrArg (Nat.cast : ℕ → ℚ) (congrFun (digitVector_even (n/2)) i)
    simpa [h, hn, mulVec, dotProduct] using hd
  · have hn : 2 * (n/2)+1 = n := by omega
    have hd := congrArg (Nat.cast : ℕ → ℚ) (congrFun (digitVector_odd (n/2)) i)
    simpa [h, hn, mulVec, dotProduct] using hd

private theorem transition_degree (i j : Fin 12) :
    (transition (Polynomial.X : Poly) i j).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · apply Polynomial.natDegree_mul_le_of_le <;> simp

theorem transition_det_at_zero : (transition (0 : ℤ)).det = 1 := by
  rw [det_small]
  cbv

private theorem transition_det_ne_zero : (transition (Polynomial.X : Poly)).det ≠ 0 := by
  intro h
  have e := congrArg (Polynomial.evalRingHom (0 : ℚ)) h
  rw [map_zero, RingHom.map_det, map_transition, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, ← (Int.castRingHom ℚ).map_zero, ← map_transition,
    ← RingHom.map_det, transition_det_at_zero, map_one] at e
  exact one_ne_zero e

private def testIndex : Fin 24 → ℕ :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,21,23,24,25,32]

private def coefficientColumn : Fin 24 ≃ Fin 2 × Fin 12 := finProdFinEquiv.symm

private def coefficientTest : Matrix (Fin 24) (Fin 24) ℤ :=
  of fun i j =>
    let (shift, coord) := coefficientColumn j
    if shift.val ≤ testIndex i then (digitVector (testIndex i - shift.val) coord : ℤ) else 0

private def coefficientRows : Matrix (Fin 24) (Fin 24) ℤ :=
  !![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0;
     0,0,0,0,0,0,0,1,3,0,0,0,0,0,0,0,0,0,0,2,1,0,0,0;
     0,0,0,0,0,0,0,0,0,3,2,0,0,0,0,0,0,0,0,1,3,0,0,0;
     0,0,0,0,0,0,0,0,0,2,3,0,0,0,0,0,0,0,0,0,0,3,2,0;
     0,0,0,0,0,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0;
     0,0,0,0,0,0,0,0,0,1,4,0,0,0,0,0,0,3,1,0,0,0,0,0;
     0,0,0,0,0,4,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,0;
     0,3,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,3,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,0,0,5,0,3,5,0,0,0,0,0,0,0,0,0;
     0,2,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5;
     0,0,0,0,0,0,0,0,0,0,0,5,0,2,5,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5;
     0,0,0,0,0,0,0,0,0,4,1,0,0,0,0,0,0,0,0,3,4,0,0,0;
     0,1,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,1,0;
     0,0,0,0,0,0,0,4,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5;
     0,0,0,3,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,3,0;
     0,8,5,0,0,0,0,0,0,0,0,0,0,0,0,3,8,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,5;
     0,0,0,2,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10;
     0,7,5,0,0,0,0,0,0,0,0,0,0,0,0,2,7,0,0,0,0,0,0,0;
     0,0,0,1,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5]

set_option maxHeartbeats 2000000 in
-- Check each finite entry against the sequence defined by the original recurrence.
private theorem coefficientRows_eq : coefficientRows = coefficientTest := by
  decide +kernel

set_option cbv.maxSteps 8000000 in
set_option maxHeartbeats 6000000 in
-- The checked integer matrix is evaluated by the division-free Bird recurrence.
private theorem coefficientTest_det : coefficientTest.det = 976562500 := by
  rw [← coefficientRows_eq, det_small]
  cbv

private theorem bounded_relation_zero (p : Fin 12 → Poly)
    (hdegree : ∀ i, (p i).natDegree ≤ 1) (hp : (emb ∘ p) ⬝ᵥ coordinates = 0) : p = 0 := by
  let A := coefficientTest.map (Int.castRingHom ℚ)
  let v : Fin 24 → ℚ := fun j => (p (coefficientColumn j).2).coeff (coefficientColumn j).1.val
  have hA : A.det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix coefficientTest).det ≠ _
    rw [← RingHom.map_det, coefficientTest_det]
    norm_num
  have hAv : A *ᵥ v = 0 := by
    funext i
    have h := congrArg (PowerSeries.coeff (testIndex i)) hp
    simp only [dotProduct, Function.comp_apply, map_zero, map_sum,
      ATwo.coeff_poly_mul_of_degree_le_one _ (hdegree _)] at h
    change (∑ j : Fin 24, (coefficientTest i j : ℚ) * v j) = 0
    rw [← coefficientColumn.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simpa [v, coefficientTest, coordinates, mul_comm] using h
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

private theorem section_degree_one (r : Fin 2) (p : Poly) (D : ℕ)
    (hp : p.natDegree ≤ D + 1) : (sectionPoly r p).natDegree ≤ (D + 1)/2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_sectionPoly]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  omega

/-- A polynomial row annihilating the coordinate vector vanishes in every entry. -/
theorem independent_coordinates (p : Fin 12 → Poly) (hp : (emb ∘ p) ⬝ᵥ coordinates = 0) :
    p = 0 := by
  suffices h : ∀ D : ℕ, ∀ r : Fin 12 → Poly, (∀ i, (r i).natDegree ≤ D) →
      (emb ∘ r) ⬝ᵥ coordinates = 0 → r = 0 by
    exact h (∑ i, (p i).natDegree) p (fun i =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hp
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro r hr hrV
    by_cases hD : D ≤ 1
    · exact bounded_relation_zero r (fun i => (hr i).trans hD) hrV
    let q := r ᵥ* transition (Polynomial.X : Poly)
    have hq (i : Fin 12) : (q i).natDegree ≤ D+1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact Polynomial.natDegree_mul_le_of_le (hr j) (transition_degree j i)
    have hqV : (emb ∘ q) ⬝ᵥ (twice ∘ coordinates) = 0 := by
      have hmap : emb ∘ q = (emb ∘ r) ᵥ* transition (PowerSeries.X : Series) := by
        funext i
        change emb ((r ᵥ* _) i) = _
        rw [RingHom.map_vecMul, map_transition]
        rfl
      rwa [hmap, ← dotProduct_mulVec, ← coordinates_recurrence]
    have hs (k : Fin 2) : sectionPoly k ∘ q = 0 :=
      ih ((D+1)/2) (by omega) _ (fun i => section_degree_one k _ _ (hq i))
        (section_relation (by decide) k q coordinates hqV)
    apply vecMul_eq_zero_of_det_ne_zero transition_det_ne_zero
    funext i
    exact eq_zero_of_sections (by decide) _ (fun k => congrFun (hs k) i)

end D5.S1.Recurrence.DingDualIndicator.AFive
