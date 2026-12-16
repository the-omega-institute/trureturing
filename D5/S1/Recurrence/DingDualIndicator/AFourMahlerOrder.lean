/- GID: D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/AFourMahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: Ding’s original modulus-four indicator series has least homogeneous 2-Mahler order eleven. -/

import D5.S1.Recurrence.DingDualIndicator.AFourDigitModel

/-!
The modulus-four minimal-equation clause of Ding, arXiv:2612.17056v2,
§13, Question 5. The source digit model comes from §10, (10.1).
-/

open scoped BigOperators Matrix
open Matrix

namespace D5.S1.Recurrence.DingDualIndicator.AFour

open D5.S1.Recurrence.DingDualIndicator

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ

private def transition {R : Type*} [CommRing R] (x : R) : Matrix (Fin 12) (Fin 12) R :=
  of fun i j => (evenDigit i j : R) + x * (oddDigit i j : R)

private def keep : Fin 11 → Fin 12 := (9 : Fin 12).succAbove

private def reduced {R : Type*} [CommRing R] (x : R) : Matrix (Fin 11) (Fin 11) R :=
  of fun i j => transition x (keep i) (keep j) +
    transition x (keep i) 9 * if j = 6 then x^2 else 0

private def output {R : Type*} [CommRing R] (x : R) : Fin 11 → R :=
  fun j => fullOutput (keep j) + if j = 6 then x else 0

private noncomputable def V (i : Fin 12) : Series :=
  PowerSeries.mk fun n => (digitVector n i : ℚ)

private noncomputable def U (i : Fin 11) : Series := V (keep i)

/-- The ordinary generating series of the original modulus-four sequence. -/
noncomputable def aFourSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (aFour n : ℚ)

private theorem coeff_transition (i j : Fin 12) (f : Series) (n : ℕ) :
    PowerSeries.coeff n (transition (PowerSeries.X : Series) i j * f) =
      (evenDigit i j : ℚ) * PowerSeries.coeff n f +
        (oddDigit i j : ℚ) * PowerSeries.coeff n (PowerSeries.X * f) := by
  change PowerSeries.coeff n (((evenDigit i j : Series) +
    PowerSeries.X * (oddDigit i j : Series)) * f) = _
  rw [add_mul, mul_assoc, mul_left_comm PowerSeries.X]
  simp

private theorem V_recurrence :
    V = transition (PowerSeries.X : Series) *ᵥ (twice ∘ V) := by
  funext i
  ext n
  simp only [mulVec, dotProduct, map_sum, coeff_transition, Function.comp_apply]
  rcases (show n = 2 * (n/2) ∨ n = 2 * (n/2) + 1 by omega) with he | ho
  · generalize n / 2 = m at he
    subst n
    have hvanish (j : Fin 12) : PowerSeries.coeff (2*m) (PowerSeries.X * twice (V j)) = 0 := by
      cases m with
      | zero => simp
      | succ m =>
        rw [show 2*(m+1) = (2*m+1)+1 by omega, PowerSeries.coeff_succ_X_mul]
        exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    simp only [hvanish, mul_zero, add_zero]
    simp only [expand, twice, PowerSeries.coeff_expand_mul, V, PowerSeries.coeff_mk]
    simpa [mulVec, dotProduct] using congrArg (Nat.cast : ℕ → ℚ) (congrFun (digitVector_even m) i)
  · generalize n / 2 = m at ho
    subst n
    have hvanish (j : Fin 12) : PowerSeries.coeff (2*m+1) (twice (V j)) = 0 :=
      PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    simp only [hvanish, mul_zero, zero_add, PowerSeries.coeff_succ_X_mul]
    simp only [expand, twice, PowerSeries.coeff_expand_mul, V, PowerSeries.coeff_mk]
    simpa [mulVec, dotProduct] using congrArg (Nat.cast : ℕ → ℚ) (congrFun (digitVector_odd m) i)

set_option maxHeartbeats 2000000 in
-- Simplification of the two sparse digit rows exposes the invariant.
private theorem coordinate_relation : V 9 = PowerSeries.X * V 6 := by
  let X : Series := PowerSeries.X
  have e9 : evenDigit 9 = ![0,0,0,0,0,0,0,0,0,1,0,0] := by decide +kernel
  have o9 : oddDigit 9 = ![0,0,0,1,1,0,0,0,0,0,0,0] := by decide +kernel
  have e6 : evenDigit 6 = ![0,0,0,1,1,0,0,0,0,0,0,0] := by decide +kernel
  have o6 : oddDigit 6 = ![0,0,0,0,0,0,1,0,0,0,0,0] := by decide +kernel
  have h9 : V 9 = twice (V 9) + X * (twice (V 3) + twice (V 4)) := by
    have h := congrFun V_recurrence 9
    change V 9 = ∑ j, ((evenDigit 9 j : Series) + X * (oddDigit 9 j : Series)) *
      twice (V j) at h
    rw [e9, o9] at h
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Nat.cast_zero, Nat.cast_one, mul_one, mul_zero, zero_mul,
      one_mul, add_zero, zero_add] at h
    refine h.trans ?_
    change X * twice (V 3) + (X * twice (V 4) + twice (V 9)) = _
    rw [mul_add, add_comm (twice (V 9)), add_assoc]
  have h6 : V 6 = twice (V 3) + twice (V 4) + X * twice (V 6) := by
    have h := congrFun V_recurrence 6
    change V 6 = ∑ j, ((evenDigit 6 j : Series) + X * (oddDigit 6 j : Series)) *
      twice (V j) at h
    rw [e6, o6] at h
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Nat.cast_zero, Nat.cast_one, mul_one, mul_zero, zero_mul,
      one_mul, add_zero, zero_add] at h
    refine h.trans ?_
    change twice (V 3) + (twice (V 4) + X * twice (V 6)) = _
    rw [add_assoc]
  apply sub_eq_zero.mp
  change V 9 - X * V 6 = 0
  apply eq_zero_of_expand_eq_self
  · rw [map_sub, map_mul, show twice X = X^2 from PowerSeries.expand_X ..]
    conv_lhs => rw [h9, h6]
    ring
  · have h := PowerSeries.coeff_zero_eq_constantCoeff_apply (R := ℚ) (V 9 - X * V 6)
    rw [h]
    rw [map_sub, map_mul, show PowerSeries.constantCoeff X = 0 from PowerSeries.constantCoeff_X,
      zero_mul, sub_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [V, PowerSeries.coeff_mk]
    exact_mod_cast (by decide +kernel : digitVector 0 9 = 0)

private theorem U_recurrence : U = reduced (PowerSeries.X : Series) *ᵥ (twice ∘ U) := by
  have h9 : twice (V 9) = PowerSeries.X^2 * twice (V 6) := by
    rw [coordinate_relation, map_mul, show twice PowerSeries.X = PowerSeries.X^2 from
      PowerSeries.expand_X ..]
  funext i
  have h := congrFun V_recurrence (keep i)
  simp only [mulVec, dotProduct, Function.comp_apply] at h ⊢
  rw [Fin.sum_univ_succAbove _ (9 : Fin 12), h9] at h
  change V (keep i) = _
  rw [h]
  simp only [reduced, of_apply, add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_assoc]
  rfl

private theorem series_output : aFourSeries = output (PowerSeries.X : Series) ⬝ᵥ U := by
  have hfull : aFourSeries = fullOutput ⬝ᵥ V := by
    ext n
    have h := digitVector_read n
    have hc (i : Fin 12) : PowerSeries.coeff n (fullOutput i * V i) =
        fullOutput i * (digitVector n i : ℚ) := by
      fin_cases i <;> simp [fullOutput, V]
    simpa only [aFourSeries, PowerSeries.coeff_mk, dotProduct, map_sum, hc] using h
  rw [hfull]
  simp only [dotProduct]
  rw [Fin.sum_univ_succAbove _ (9 : Fin 12), coordinate_relation]
  simp only [output, add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change 1 * (PowerSeries.X * V 6) = PowerSeries.X * V 6
  rw [one_mul]

private theorem map_transition {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : (transition x).map f = transition (f x) := by
  ext i j
  simp [transition]

private theorem map_reduced {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : (reduced x).map f = reduced (f x) := by
  funext i j
  have h (a b : Fin 12) : f (transition x a b) = transition (f x) a b :=
    congrFun (congrFun (map_transition f x) a) b
  simp only [map_apply, reduced, of_apply, map_add, map_mul, h]
  split <;> simp

private theorem map_output {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : f ∘ output x = output (f x) := by
  have h (j : Fin 12) : f (fullOutput j) = fullOutput j := by
    fin_cases j <;> simp [fullOutput]
  funext j
  simp only [Function.comp_apply, output, map_add, h]
  split <;> simp

private theorem transition_degree (i j : Fin 12) :
    (transition (Polynomial.X : Poly) i j).natDegree ≤ 1 := by
  change ((evenDigit i j : Poly) + Polynomial.X * (oddDigit i j : Poly)).natDegree ≤ 1
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact Polynomial.natDegree_mul_le_of_le
      (show Polynomial.X.natDegree ≤ 1 by simp)
      (show (oddDigit i j : Poly).natDegree ≤ 0 by simp)

private theorem reduced_degree (i j : Fin 11) :
    (reduced (Polynomial.X : Poly) i j).natDegree ≤ 3 := by
  change (transition (Polynomial.X : Poly) (keep i) (keep j) +
    transition Polynomial.X (keep i) 9 * (if j = 6 then Polynomial.X^2 else 0)).natDegree ≤ 3
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact (transition_degree _ _).trans (by decide)
  · have hj : (if j = 6 then (Polynomial.X : Poly)^2 else 0).natDegree ≤ 2 := by
      split <;> simp
    exact Polynomial.natDegree_mul_le_of_le (transition_degree _ _) hj

private theorem relation_after_transition (p : Fin 11 → Poly) (h : (emb ∘ p) ⬝ᵥ U = 0) :
    (emb ∘ (p ᵥ* reduced (Polynomial.X : Poly))) ⬝ᵥ (twice ∘ U) = 0 := by
  have hp : emb ∘ (p ᵥ* reduced (Polynomial.X : Poly)) =
      (emb ∘ p) ᵥ* reduced (PowerSeries.X : Series) := by
    funext i
    change emb ((p ᵥ* _) i) = _
    rw [RingHom.map_vecMul, map_reduced]
    simp [emb]
  rw [hp, ← dotProduct_mulVec, ← U_recurrence]
  exact h

/-! ## Observations and the attaining operator -/

private def observation {R : Type*} [CommRing R] (x : R) :
    (s : ℕ) → Matrix (Fin (s+1)) (Fin 11) R
  | 0 => of fun _ => output x
  | s+1 => of <| Fin.snoc (fun i => observation x s i ᵥ* reduced (x^(2^s)))
      (output (x^(2^(s+1))))

private theorem map_observation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) :
    (observation x s).map f = observation (f x) s := by
  induction s with
  | zero =>
    funext i j
    exact congrFun (map_output f x) j
  | succ s ih =>
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Matrix.map_apply, observation, Matrix.of_apply, Fin.snoc_last]
      rw [← map_pow]
      exact congrFun (map_output f (x^(2^(s+1)))) j
    · simp only [Matrix.map_apply, observation, Matrix.of_apply, Fin.snoc_castSucc]
      rw [RingHom.map_vecMul, map_reduced, map_pow]
      exact congrArg (fun A : Matrix (Fin (s+1)) (Fin 11) S => (A k ᵥ* _) j) ih

private theorem observation_prefix {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    (observation x (s+1)).submatrix Fin.castSucc id =
      observation x s * reduced (x^(2^s)) := by
  funext i j
  simp [Matrix.submatrix_apply, observation, vecMul, Matrix.mul_apply, dotProduct]

private theorem dilate_U (s : ℕ) : dilate s ∘ U =
    reduced ((PowerSeries.X : Series)^(2^s)) *ᵥ (dilate (s+1) ∘ U) := by
  funext i
  change (dilate s).toRingHom (U i) = _
  conv_lhs => rw [U_recurrence]
  rw [RingHom.map_mulVec, map_reduced]
  change (reduced (dilate s PowerSeries.X) *ᵥ _) i = _
  rw [dilate_X]
  have h : (dilate s).toRingHom ∘ (twice ∘ U) = dilate (s+1) ∘ U :=
    funext fun j => (dilate_succ s (U j)).symm
  rw [h]

private theorem dilate_output (s : ℕ) : dilate s aFourSeries =
    output ((PowerSeries.X : Series)^(2^s)) ⬝ᵥ (dilate s ∘ U) := by
  conv_lhs => rw [series_output]
  change (dilate s).toRingHom (_ ⬝ᵥ _) = _
  rw [RingHom.map_dotProduct, map_output]
  change output (dilate s PowerSeries.X) ⬝ᵥ _ = _
  rw [dilate_X]
  rfl

private theorem observation_series (s : ℕ) (i : Fin (s+1)) :
    dilate i.val aFourSeries =
      observation (PowerSeries.X : Series) s i ⬝ᵥ (dilate s ∘ U) := by
  induction s with
  | zero =>
    have hi : i.val = 0 := Nat.lt_succ_iff.mp i.isLt |> Nat.eq_zero_of_le_zero
    rw [hi]
    change dilate 0 aFourSeries = output PowerSeries.X ⬝ᵥ (dilate 0 ∘ U)
    simpa only [pow_zero, pow_one] using dilate_output 0
  | succ s ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have hrow : observation (PowerSeries.X : Series) (s+1) (Fin.last (s+1)) =
          output (PowerSeries.X^(2^(s+1))) := by
        funext j
        simp only [observation, Matrix.of_apply, Fin.snoc_last]
      rw [hrow, Fin.val_last]
      exact dilate_output (s+1)
    · have hrow : observation (PowerSeries.X : Series) (s+1) k.castSucc =
          observation (PowerSeries.X : Series) s k ᵥ* reduced (PowerSeries.X^(2^s)) := by
        funext j
        simp only [observation, Matrix.of_apply, Fin.snoc_castSucc]
      rw [Fin.val_castSucc, ih k, hrow]
      conv_lhs => rw [dilate_U s]
      rw [dotProduct_mulVec]

private theorem map_observation_series (s : ℕ) :
    (observation (Polynomial.X : Poly) s).map emb =
      observation (PowerSeries.X : Series) s := by
  rw [map_observation, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

private theorem scalar_relation (s : ℕ) (p : Fin (s+1) → Poly) :
    (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aFourSeries) =
      (emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s)) ⬝ᵥ (dilate s ∘ U) := by
  have hp : emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s) =
      (emb ∘ p) ᵥ* observation (PowerSeries.X : Series) s := by
    funext i
    change emb ((p ᵥ* _) i) = _
    rw [RingHom.map_vecMul, map_observation_series]
  rw [hp, ← dotProduct_mulVec]
  congr 1
  exact funext (observation_series s)

-- Keep concrete-level matrices folded during determinant and cofactor elaboration.
private irreducible_def commonObservation {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    Matrix (Fin (s+1)) (Fin 11) R := observation x s

private theorem commonObservation_prefix {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    (commonObservation x (s+1)).submatrix Fin.castSucc id =
      commonObservation x s * reduced (x^(2^s)) := by
  simp only [commonObservation_def, observation_prefix]

private theorem map_commonObservation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) :
    (commonObservation x s).map f = commonObservation (f x) s := by
  simp only [commonObservation_def, map_observation]

private theorem scalar_relation_common (s : ℕ) (p : Fin (s+1) → Poly) :
    (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aFourSeries) =
      (emb ∘ (p ᵥ* commonObservation (Polynomial.X : Poly) s)) ⬝ᵥ (dilate s ∘ U) := by
  rw [commonObservation_def]
  exact scalar_relation s p

/-! ## The cofactor operator -/

noncomputable def signedMinors {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) R) (i : Fin (n+1)) : R := (-1)^i.val * (A.submatrix i.succAbove id).det

theorem signedMinors_mul {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) R) :
    signedMinors A ᵥ* A = 0 := by
  let pad : Matrix (Fin (n+1)) (Fin (n+1)) R := of fun i => Fin.cons 0 (A i)
  have hminor : signedMinors A = pad.adjugate 0 := by
    funext i
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hsub : pad.submatrix i.succAbove (0 : Fin (n+1)).succAbove =
        A.submatrix i.succAbove id := by
      funext i j
      simp only [pad, Matrix.submatrix_apply, Fin.succAbove_zero, of_apply, Fin.cons_succ, id_eq]
    simp only [signedMinors, hsub, Fin.val_zero, add_zero]
  have hdet : pad.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero 0 (by intro i; rfl)
  have h := Matrix.adjugate_mul pad
  rw [hdet, zero_smul] at h
  rw [hminor]
  funext j
  exact congrFun (congrFun h 0) j.succ

set_option maxRecDepth 16000 in
/-- Order-eleven operator obtained by signed maximal minors of the twelve observation rows. -/
noncomputable def aFourOperator : Fin (11+1) → Polynomial ℚ :=
  @signedMinors Poly inferInstance 11 (commonObservation (Polynomial.X : Poly) 11)

set_option maxRecDepth 16000 in
private theorem operator_mul_observation :
    aFourOperator ᵥ* commonObservation (Polynomial.X : Poly) 11 = 0 :=
  @signedMinors_mul Poly inferInstance 11 (commonObservation (Polynomial.X : Poly) 11)

set_option maxRecDepth 4000 in
private theorem observation_last_minor {R : Type*} [CommRing R] (x : R) :
    ((commonObservation x 11).submatrix (Fin.last 11).succAbove id).det =
      (commonObservation x 10).det * (reduced (x^(2^10))).det := by
  have hp := commonObservation_prefix x 10
  rw [Fin.succAbove_last, hp, det_mul]

set_option maxRecDepth 4000 in
private theorem signedMinors_last {R : Type*} [CommRing R] (x : R) :
    signedMinors (commonObservation x 11) (Fin.last 11) =
      -((commonObservation x 10).det * (reduced (x^(2^10))).det) := by
  unfold signedMinors
  have hsign : (-1 : R) ^ (Fin.last 11).val = -1 := Odd.neg_one_pow ⟨5, rfl⟩
  rw [hsign, neg_one_mul, observation_last_minor]

private theorem signedMinors_last_ne_zero {R : Type*} [CommRing R] [IsDomain R] (x : R)
    (hO : (commonObservation x 10).det ≠ 0)
    (hB : (reduced (x^(2^10))).det ≠ 0) :
    signedMinors (commonObservation x 11) (Fin.last 11) ≠ 0 := by
  rw [signedMinors_last]
  exact neg_ne_zero.mpr (mul_ne_zero hO hB)

/-! ## Coefficient test for the eleven retained coordinates -/

private def digitSampleArray : ℕ → ℕ → Array ℕ
  | 0, _ => Array.ofFn (digitVector 0)
  | t+1, n =>
    let prev := digitSampleArray t (n/2)
    Array.ofFn ((if n % 2 = 0 then evenDigit else oddDigit) *ᵥ
      fun i => prev.getD (i : Fin 12).val 0)

private def digitSample (t n : ℕ) (i : Fin 12) : ℕ :=
  (digitSampleArray t n).getD i.val 0

private theorem digitSample_succ (t n : ℕ) :
    digitSample (t+1) n = (if n % 2 = 0 then evenDigit else oddDigit) *ᵥ digitSample t (n/2) := by
  funext i
  simp [digitSample, digitSampleArray, Array.getD]
  rfl

private theorem digitSample_eq (t n : ℕ) (hn : n < 2 ^ t) :
    digitSample t n = digitVector n := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    funext i
    simp [digitSample, digitSampleArray, Array.getD]
  | succ t ih =>
    have hm : n/2 < 2^t := by rw [pow_succ] at hn; omega
    rw [digitSample_succ, ih _ hm]
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h, ← digitVector_even, show 2*(n/2) = n by omega]
    · rw [ite_eq_right h, ← digitVector_odd, show 2*(n/2)+1 = n by omega]

private def testIndex : Fin 44 → ℕ :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,
    26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,44,45,46,52]

private def coefficientColumn : Fin 44 ≃ Fin 4 × Fin 11 :=
  (finProdFinEquiv (m := 4) (n := 11)).symm

private def coefficientTest : Matrix (Fin 44) (Fin 44) ℕ :=
  of fun i j =>
    if (coefficientColumn j).1.val ≤ testIndex i then
      digitSample 6 (testIndex i - (coefficientColumn j).1.val) (keep (coefficientColumn j).2)
    else 0

private theorem testIndex_lt (i : Fin 44) : testIndex i < 2 ^ 6 := by
  fin_cases i <;> decide

private theorem coefficientTest_entry (i j : Fin 44) :
    (coefficientTest i j : ℚ) =
      if (coefficientColumn j).1.val ≤ testIndex i then
        PowerSeries.coeff (testIndex i - (coefficientColumn j).1.val) (U (coefficientColumn j).2)
      else 0 := by
  unfold coefficientTest
  dsimp only [Matrix.of_apply]
  split_ifs with h
  · rw [U, V, PowerSeries.coeff_mk, digitSample_eq 6 _ (lt_of_le_of_lt
      (Nat.sub_le ..) (testIndex_lt i))]
  · simp

private abbrev F := ZMod 101

/-- The row swaps and the two triangular factors for the coefficient matrix modulo 101. -/
private def pivotOrder : Equiv.Perm (Fin 44) :=
  Equiv.swap (1 : Fin 44) 8 *
  Equiv.swap (2 : Fin 44) 14 *
  Equiv.swap (3 : Fin 44) 8 *
  Equiv.swap (4 : Fin 44) 16 *
  Equiv.swap (6 : Fin 44) 11 *
  Equiv.swap (8 : Fin 44) 10 *
  Equiv.swap (9 : Fin 44) 10 *
  Equiv.swap (11 : Fin 44) 27 *
  Equiv.swap (12 : Fin 44) 15 *
  Equiv.swap (13 : Fin 44) 19 *
  Equiv.swap (15 : Fin 44) 17 *
  Equiv.swap (16 : Fin 44) 32 *
  Equiv.swap (18 : Fin 44) 20 *
  Equiv.swap (19 : Fin 44) 25 *
  Equiv.swap (20 : Fin 44) 22 *
  Equiv.swap (21 : Fin 44) 25 *
  Equiv.swap (22 : Fin 44) 28 *
  Equiv.swap (23 : Fin 44) 30 *
  Equiv.swap (24 : Fin 44) 31 *
  Equiv.swap (25 : Fin 44) 27 *
  Equiv.swap (26 : Fin 44) 28 *
  Equiv.swap (27 : Fin 44) 33 *
  Equiv.swap (28 : Fin 44) 32 *
  Equiv.swap (30 : Fin 44) 33 *
  Equiv.swap (31 : Fin 44) 33 *
  Equiv.swap (32 : Fin 44) 34 *
  Equiv.swap (33 : Fin 44) 34 *
  Equiv.swap (34 : Fin 44) 36 *
  Equiv.swap (35 : Fin 44) 37 *
  Equiv.swap (36 : Fin 44) 38 *
  Equiv.swap (37 : Fin 44) 39 *
  Equiv.swap (38 : Fin 44) 40 *
  Equiv.swap (39 : Fin 44) 41 *
  Equiv.swap (40 : Fin 44) 42 *
  Equiv.swap (41 : Fin 44) 43

private def lowerRows : Array (Array F) :=
  #[
    #[1],
    #[0, 1],
    #[0, 3, 1],
    #[0, 0, 0, 1],
    #[0, 0, 0, 1, 1],
    #[0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 69, 1],
    #[0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 1, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 100, 1],
    #[0, 0, 0, 0, 0, 34, 100, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 3, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 5, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58, 1],
    #[0, 0, 0, 0, 0, 0, 0, 69, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 69, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 1],
    #[0, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 15, 2, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 100, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 34, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57, 30, 0, 4, 0, 31, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 51, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99, 1],
    #[0, 0, 0, 5, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 96, 1, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 34, 68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99, 2, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 1, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 1],
    #[0, 0, 0, 0, 0, 36, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 30, 4, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 100, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 46, 52, 0, 0, 0, 100, 0, 0, 18, 2, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 99, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, 52, 0, 0, 0, 99, 0, 0, 18, 69, 0, 89, 1],
    #[0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 0, 44, 3, 0, 0, 0, 48, 0, 0, 36, 4, 0, 85, 1, 1],
    #[0, 11, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 58, 1, 0, 0, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50, 0, 88, 2, 91, 1],
    #[0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 67, 0, 2, 0, 66, 51, 0, 0, 0, 0, 0, 0, 6, 68, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 69, 0, 11, 67, 31, 34, 66, 54, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 36, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 5, 2, 0, 0, 0, 0, 0, 0, 52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49, 0, 0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, 0, 0, 34, 47, 44, 31, 82, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 52, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 91, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1]]

private def upperRows : Array (Array F) :=
  #[
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0],
    #[93, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 97, 0, 0, 0, 0, 0, 0, 97, 97, 0, 0, 0, 0],
    #[1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[4, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 0],
    #[3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0],
    #[66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 4, 0, 1, 4, 0, 0, 32, 64, 0, 0, 0, 0],
    #[3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0],
    #[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98, 4, 0, 1, 4, 0, 0, 98, 99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 99, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[4, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0],
    #[99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0],
    #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    #[93, 0, 0, 0, 0, 0, 0, 0, 4, 0, 5, 4, 0, 0, 0, 0, 97, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 0, 0, 97, 0],
    #[1, 1, 0, 0, 1, 100, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 99, 4, 0, 1, 4, 0, 0, 99, 97, 0, 0, 0, 0],
    #[4, 0, 0, 93, 97, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 2, 0, 0, 0, 96, 2, 0, 0, 0, 0],
    #[97, 97, 0, 0, 0, 0, 0, 0, 0, 96, 96, 0, 0, 0, 0, 0, 8, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    #[93, 0, 0, 0, 0, 0, 0, 0, 96, 96, 0, 0, 3, 5, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    #[94, 98, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 94, 4, 0, 5, 4, 0, 0, 94, 97, 0, 0, 0, 0],
    #[73, 0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 71, 0, 13, 71, 0, 0, 0, 28, 0, 0, 0, 0],
    #[100, 70, 0, 69, 70, 0, 0, 100, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63, 65, 0, 8],
    #[35, 0, 35, 35, 0, 0, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 32, 0, 8],
    #[99, 0, 0, 0, 0, 0, 0, 0, 0, 6, 97, 0, 0, 97, 0, 0, 6, 12, 0, 0, 0, 0],
    #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
    #[62, 0, 0, 0, 39, 0, 0, 89, 86, 0, 43, 86, 39, 39, 89, 81, 82, 74, 0, 69],
    #[50, 50, 0, 0, 50, 51, 0, 0, 50, 0, 0, 0, 0, 0, 0, 0, 0, 1, 99],
    #[4, 0, 0, 93, 97, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 96, 0],
    #[97, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 84, 0, 40],
    #[4, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 98, 100, 0, 0],
    #[97, 0, 0, 0, 99, 0, 0, 0, 0, 0, 0, 0, 0, 2, 97],
    #[98, 0, 8, 54, 0, 0, 0, 0, 0, 0, 0, 0, 40, 11],
    #[1, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0, 0],
    #[89, 0, 89, 89, 0, 0, 97, 97, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 98, 2],
    #[1, 0, 1, 98, 8, 2, 87, 95, 0, 24],
    #[93, 14, 59, 69, 92, 6, 17, 0, 37],
    #[52, 44, 75, 45, 27, 67, 0, 11],
    #[81, 7, 88, 76, 53, 0, 53],
    #[70, 68, 0, 0, 0, 0],
    #[40, 0, 0, 0, 0],
    #[3, 1, 0, 0],
    #[93, 0, 76],
    #[1, 0],
    #[89]]

private def lowerFactor : Matrix (Fin 44) (Fin 44) F :=
  of fun i j => if j ≤ i then (lowerRows.getD i.val #[]).getD j.val 0 else 0

private def upperFactor : Matrix (Fin 44) (Fin 44) F :=
  of fun i j => if i ≤ j then (upperRows.getD i.val #[]).getD (j.val-i.val) 0 else 0

private def modularTest : Matrix (Fin 44) (Fin 44) F :=
  coefficientTest.map (Nat.castRingHom F)

-- All values needed by the coefficient test, in index order.
private def samples : Array (Array ℕ) :=
  #[
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0],
    #[0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0],
    #[0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0],
    #[0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    #[0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0],
    #[0, 0, 0, 0, 0, 5, 2, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 0],
    #[0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 0, 0],
    #[0, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    #[0, 0, 0, 1, 5, 0, 0, 0, 0, 0, 0, 0],
    #[0, 5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],
    #[0, 3, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],
    #[0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0],
    #[0, 0, 0, 0, 0, 7, 2, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 0],
    #[0, 0, 0, 0, 0, 0, 0, 7, 5, 0, 0, 0],
    #[0, 5, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],
    #[0, 0, 0, 3, 7, 0, 0, 0, 0, 0, 0, 0],
    #[0, 7, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],
    #[0, 0, 0, 0, 0, 1, 6, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 5, 0],
    #[0, 0, 0, 5, 9, 0, 0, 0, 0, 0, 0, 0],
    #[0, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],
    #[0, 0, 0, 3, 11, 0, 0, 0, 0, 0, 0, 0],
    #[0, 11, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],
    #[0, 5, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],
    #[0, 0, 0, 0, 0, 0, 0, 7, 9, 0, 0, 0],
    #[0, 0, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 9, 0],
    #[0, 0, 0, 0, 0, 0, 0, 9, 7, 0, 0, 0],
    #[0, 7, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],
    #[0, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
-- Each stored row is checked by executing the digit recurrence on its index.
private theorem samples_eq (n : Fin 53) :
    samples.getD n.val #[] = digitSampleArray 6 n.val := by
  fin_cases n <;> decide +kernel

private def tabulatedTest : Matrix (Fin 44) (Fin 44) F :=
  of fun i j =>
    if (coefficientColumn j).1.val ≤ testIndex i then
      ((samples.getD (testIndex i - (coefficientColumn j).1.val) #[]).getD
        (keep (coefficientColumn j).2).val 0 : F)
    else 0

private theorem tabulatedTest_eq : tabulatedTest = modularTest := by
  have hbound (i : Fin 44) : testIndex i < 53 := by
    fin_cases i <;> decide
  funext i j
  simp only [tabulatedTest, modularTest, coefficientTest, of_apply, map_apply]
  split
  · have ht := samples_eq (⟨testIndex i - (coefficientColumn j).1.val,
      lt_of_le_of_lt (Nat.sub_le ..) (hbound i)⟩ : Fin 53)
    dsimp only [Fin.val_mk] at ht
    rw [ht]
    rfl
  · exact (map_zero (Nat.castRingHom F)).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
-- Check each row of the triangular factorization.
private theorem factorization : lowerFactor * upperFactor = modularTest.submatrix pivotOrder id := by
  have h (i : Fin 44) : ((List.finRange 44).all fun j =>
      decide ((lowerFactor * upperFactor) i j = tabulatedTest (pivotOrder i) j)) = true := by
    fin_cases i <;> decide +kernel
  rw [← tabulatedTest_eq]
  funext i j
  exact of_decide_eq_true (List.all_eq_true.mp (h i) j (by simp))

private theorem lower_triangular : lowerFactor.IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  simp [lowerFactor, not_le.mpr hij]

private theorem upper_triangular : upperFactor.IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [upperFactor, not_le.mpr hij]

set_option maxRecDepth 4000 in
private theorem coefficientTest_det : modularTest.det = 84 := by
  have h := congrArg Matrix.det factorization
  rw [det_mul, det_of_isLowerTriangular _ lower_triangular,
    det_of_isUpperTriangular upper_triangular, det_permute] at h
  have hL : (∏ i : Fin 44, lowerFactor i i) = 1 := by cbv
  have hU : (∏ i : Fin 44, upperFactor i i) = 17 := by cbv
  rw [hL, hU] at h
  have hs : Equiv.Perm.sign pivotOrder = -1 := by
    simp [pivotOrder, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
  rw [hs] at h
  change (1 : F) * 17 = (-1 : F) * modularTest.det at h
  rw [one_mul, neg_one_mul] at h
  rw [← neg_eq_iff_eq_neg.mpr h]
  decide +kernel

private theorem rational_det_of_modular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (h : (A.map (Nat.castRingHom F)).det ≠ 0) :
    (A.map (Nat.castRingHom ℚ)).det ≠ 0 := by
  let Z := A.map (Nat.castRingHom ℤ)
  have hc {R : Type} [CommRing R] :
      Z.map (Int.castRingHom R) = A.map (Nat.castRingHom R) := by
    ext i j
    exact Int.cast_natCast (A i j)
  intro he
  have hQ : (Int.castRingHom ℚ) Z.det = 0 :=
    (RingHom.map_det (Int.castRingHom ℚ) Z).trans ((congrArg Matrix.det (hc (R := ℚ))).trans he)
  have hZ : Z.det = 0 := Int.cast_eq_zero.mp hQ
  apply h
  calc
    _ = (Z.map (Int.castRingHom F)).det := congrArg Matrix.det (hc (R := F)).symm
    _ = (Int.castRingHom F) Z.det := (RingHom.map_det (Int.castRingHom F) Z).symm
    _ = 0 := by rw [hZ, map_zero]

private theorem coefficientTest_rat_det :
    (coefficientTest.map (Nat.castRingHom ℚ)).det ≠ 0 := by
  apply rational_det_of_modular
  change modularTest.det ≠ 0
  exact coefficientTest_det.trans_ne (by decide : (84 : F) ≠ 0)

set_option maxRecDepth 2000 in
private theorem bounded_relation_zero (p : Fin 11 → Poly)
    (hdegree : ∀ i, (p i).natDegree ≤ 3) (hp : (emb ∘ p) ⬝ᵥ U = 0) : p = 0 := by
  let A := coefficientTest.map (Nat.castRingHom ℚ)
  let v : Fin 44 → ℚ := fun j => (p (coefficientColumn j).2).coeff (coefficientColumn j).1.val
  have hA : A.det ≠ 0 := coefficientTest_rat_det
  have hAv : A *ᵥ v = 0 := by
    funext i
    have h := congrArg (PowerSeries.coeff (testIndex i)) hp
    have hexpand (j : Fin 11) : emb (p j) =
        ∑ e : Fin 4, PowerSeries.C ((p j).coeff e.val) * PowerSeries.X ^ e.val := by
      have he := (p j).as_sum_range_C_mul_X_pow' (n := 4) (by have := hdegree j; omega)
      rw [← Fin.sum_univ_eq_sum_range] at he
      conv_lhs => rw [he]
      simp [emb]
    simp only [dotProduct, Function.comp_apply, map_zero, map_sum, hexpand, Finset.sum_mul,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
    change (∑ j : Fin 44, (coefficientTest i j : ℚ) * v j) = 0
    simp only [v, coefficientTest_entry, mul_comm (ite _ _ _) (_ : ℚ)]
    rw [← coefficientColumn.symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact h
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

/-! ## Exact observation evaluations -/

private def observationRows (x : F) : (s : ℕ) → Array (Array F)
  | 0 => Array.ofFn (n := 1) fun _ => Array.ofFn (output x)
  | s+1 =>
    let prev := observationRows x s
    let step := reduced (x^(2^s))
    Array.ofFn (Fin.snoc (fun i : Fin (s+1) => Array.ofFn <|
      (fun j : Fin 11 => (prev.getD i.val #[]).getD j.val 0) ᵥ* step)
      (Array.ofFn (output (x^(2^(s+1))))))

private def observationFromRows (x : F) (s : ℕ) : Matrix (Fin (s+1)) (Fin 11) F :=
  of fun i j => ((observationRows x s).getD i.val #[]).getD j.val 0

private theorem observationFromRows_eq (x : F) (s : ℕ) :
    observationFromRows x s = observation x s := by
  induction s with
  | zero =>
    funext i j
    simp [observationFromRows, observationRows, observation, Array.getD]
  | succ s ih =>
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [observationFromRows, observationRows, observation, Array.getD]
    · have h (c : Fin (s+1)) : (fun k : Fin 11 =>
          ((observationRows x s).getD c.val #[]).getD k.val 0) = observation x s c :=
        congrFun ih c
      simp [observationFromRows, observationRows, observation, Array.getD, ← h]

set_option cbv.maxSteps 2000000 in
set_option maxHeartbeats 2500000 in
private theorem reduced_at_zero : (reduced (0 : F)).det = 1 := by
  rw [det_small]
  cbv

set_option cbv.maxSteps 3000000 in
set_option maxHeartbeats 2500000 in
private theorem reduced_at_dilation : (reduced ((2 : F)^(2^10))).det = 62 := by
  have hpow : (2 : F)^(2^10) = 5 := by decide +kernel
  rw [hpow, det_small]
  cbv

private def finalObservationRows : Array (Array F) :=
  #[
    #[13, 32, 38, 35, 64, 9, 47, 32, 88, 34, 87],
    #[1, 15, 22, 53, 16, 84, 94, 89, 90, 37, 78],
    #[65, 84, 92, 3, 88, 37, 94, 7, 97, 70, 76],
    #[79, 17, 73, 30, 47, 0, 79, 33, 24, 100, 88],
    #[31, 24, 25, 85, 19, 13, 86, 19, 13, 20, 11],
    #[78, 1, 18, 48, 94, 77, 96, 34, 55, 31, 44],
    #[30, 80, 30, 23, 2, 31, 6, 61, 14, 51, 91],
    #[100, 1, 100, 1, 100, 32, 99, 9, 83, 18, 66],
    #[96, 82, 96, 82, 96, 82, 1, 33, 96, 96, 92],
    #[56, 57, 56, 57, 56, 57, 38, 57, 56, 56, 12],
    #[0, 1, 0, 1, 0, 1, 5, 1, 0, 0, 1]]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
-- Verify the recorded evaluation by computing the eleven levels of the observation.
private theorem finalObservationRows_eq : observationRows (2 : F) 10 = finalObservationRows := by
  decide +kernel

set_option cbv.maxSteps 3000000 in
set_option maxHeartbeats 2000000 in
-- Apply the division-free determinant to the checked evaluation.
private theorem observation_at_two : (commonObservation (2 : F) 10).det = 83 := by
  rw [commonObservation_def, ← observationFromRows_eq]
  unfold observationFromRows
  rw [finalObservationRows_eq, det_small]
  cbv

theorem det_ne_zero_of_evaluation {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)) (Z : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin n) (ZMod 101)) (x : ℚ)
    (hQ : A.map (Polynomial.evalRingHom x) = Z.map (Int.castRingHom ℚ))
    (hF : Z.map (Int.castRingHom (ZMod 101)) = B) (hB : B.det ≠ 0) : A.det ≠ 0 := by
  have hz : Z.det ≠ 0 := by
    intro h
    have he : (Int.castRingHom F) Z.det = 0 := by rw [h, map_zero]
    rw [RingHom.map_det] at he
    exact hB ((congrArg Matrix.det hF).symm.trans he)
  intro h
  have he : Polynomial.evalRingHom x A.det = 0 := by rw [h, map_zero]
  rw [RingHom.map_det] at he
  apply hz
  have hcast : (Int.castRingHom ℚ) Z.det = 0 := by
    rw [RingHom.map_det]
    exact (congrArg Matrix.det hQ).symm.trans he
  exact Int.cast_eq_zero.mp hcast

private theorem reduced_det_ne_zero : (reduced (Polynomial.X : Poly)).det ≠ 0 := by
  refine det_ne_zero_of_evaluation _ (reduced (0 : ℤ)) (reduced (0 : F)) 0 ?_ ?_ ?_
  · rw [map_reduced, map_reduced, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero]
  · rw [map_reduced, map_zero]
  · rw [reduced_at_zero]
    decide

set_option maxRecDepth 3000 in
private theorem observation_det_ne_zero : (commonObservation (Polynomial.X : Poly) 10).det ≠ 0 := by
  refine det_ne_zero_of_evaluation _ (commonObservation (2 : ℤ) 10) (commonObservation (2 : F) 10) 2 ?_ ?_ ?_
  · rw [map_commonObservation, map_commonObservation, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      map_ofNat]
  · rw [map_commonObservation, map_ofNat]
  · rw [observation_at_two]
    decide

private theorem reduced_dilation_det_ne_zero (s : ℕ)
    (h : (reduced ((2 : F)^(2^s))).det ≠ 0) : (reduced ((Polynomial.X : Poly)^(2^s))).det ≠ 0 := by
  refine det_ne_zero_of_evaluation _ (reduced ((2 : ℤ)^(2^s))) (reduced ((2 : F)^(2^s))) 2 ?_ ?_ h
  · rw [map_reduced, map_reduced, map_pow, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, map_ofNat]
  · rw [map_reduced, map_pow, map_ofNat]

private theorem last_residue : -(commonObservation (2 : F) 10).det *
    (reduced ((2 : F)^(2^10))).det = 5 := by
  rw [observation_at_two, reduced_at_dilation]
  decide +kernel

/-! ## Arbitrary degrees and all lower orders -/

private theorem independent_U (p : Fin 11 → Poly)
    (hp : (emb ∘ p) ⬝ᵥ U = 0) : p = 0 := by
  suffices hb : ∀ (D : ℕ) (r : Fin 11 → Poly), (∀ i, (r i).natDegree ≤ D) →
      (emb ∘ r) ⬝ᵥ U = 0 → r = 0 by
    exact hb (∑ i : Fin 11, (p i).natDegree) p
      (fun i => Finset.single_le_sum (f := fun j : Fin 11 => (p j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hp
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro r hr hrU
    by_cases hD : D ≤ 3
    · exact bounded_relation_zero r (fun i => (hr i).trans hD) hrU
    let q := r ᵥ* reduced (Polynomial.X : Poly)
    have hq (i : Fin 11) : (q i).natDegree ≤ D+3 := by
      change (∑ j : Fin 11, r j * reduced (Polynomial.X : Poly) j i).natDegree ≤ D+3
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact Polynomial.natDegree_mul_le_of_le (hr j) (reduced_degree j i)
    have hs (k : Fin 2) : sectionPoly k ∘ q = 0 := by
      apply ih ((D+3)/2) (by omega)
      · intro i
        exact section_degree k _ _ (hq i)
      · exact section_relation (by decide) k q U (relation_after_transition r hrU)
    apply vecMul_eq_zero_of_det_ne_zero reduced_det_ne_zero
    change q = 0
    funext i
    exact eq_zero_of_sections (by decide) _ (fun k => congrFun (hs k) i)

private theorem independent_dilated_U (s : ℕ)
    (p : Fin 11 → Poly) (hp : (emb ∘ p) ⬝ᵥ (dilate s ∘ U) = 0) : p = 0 := by
  let hd : 2^s ≠ 0 := pow_ne_zero _ (by decide)
  have hs (r : Fin (2^s)) : sectionPoly r ∘ p = 0 :=
    independent_U _ (section_relation hd r p U hp)
  funext i
  exact eq_zero_of_sections hd _ (fun r => congrFun (hs r) i)

private theorem independent_observations
    (hObs : (commonObservation (Polynomial.X : Poly) 10).det ≠ 0) (p : Fin 11 → Poly)
    (h : (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aFourSeries) = 0) : p = 0 := by
  apply vecMul_eq_zero_of_det_ne_zero hObs
  exact independent_dilated_U 10 _ ((scalar_relation_common 10 p).symm.trans h)

private theorem no_order_lt_eleven
    (hObs : (commonObservation (Polynomial.X : Poly) 10).det ≠ 0) (k : ℕ) (hk : k < 11)
    (h : HasHomogeneousMahlerOrder aFourSeries k) : False := by
  obtain ⟨p, hlast, hp⟩ := h
  let q : Fin 11 → Poly := fun i => if hi : i.val < k+1 then p ⟨i.val, hi⟩ else 0
  have hq : (emb ∘ q) ⬝ᵥ (fun i => dilate i.val aFourSeries) = 0 := by
    let e : Fin (k+1) ↪ Fin 11 := Fin.castLEEmb (by omega)
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      have hle (i : Fin (k+1)) : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      simpa [q, e, emb, dilate, expand, hle] using hp
    · intro i _ hi
      have hlt : ¬ i.val < k+1 := by
        intro h
        apply hi
        exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [q, show ¬ i.val ≤ k by omega, emb]
  have hzero := congrFun (independent_observations hObs q hq) (⟨k, hk⟩ : Fin 11)
  apply hlast
  simpa [q, Fin.last] using hzero

private theorem operator_relation :
    (emb ∘ aFourOperator) ⬝ᵥ (fun i => dilate i.val aFourSeries) = 0 := by
  rw [scalar_relation_common, operator_mul_observation]
  simp [dotProduct, emb]

set_option maxRecDepth 16000 in
private theorem operator_spec :
    aFourOperator (Fin.last 11) ≠ 0 ∧
    (∑ i : Fin 12, (aFourOperator i : PowerSeries ℚ) * dilate i.val aFourSeries) = 0 := by
  refine ⟨?_, ?_⟩
  · refine @signedMinors_last_ne_zero Poly inferInstance inferInstance Polynomial.X
      observation_det_ne_zero (reduced_dilation_det_ne_zero 10 ?_)
    intro h
    have he := last_residue
    rw [h, mul_zero] at he
    exact (by decide : (0 : F) ≠ 5) he
  · simpa only [dotProduct, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply]
      using operator_relation

set_option maxRecDepth 16000 in
/-- The named operator attains the least homogeneous order over all rational polynomials. -/
theorem ding_q5_a_four :
    IsLeast (homogeneousMahlerOrders aFourSeries) 11 ∧
    aFourOperator (Fin.last 11) ≠ 0 ∧
    (∑ i : Fin 12, (aFourOperator i : PowerSeries ℚ) * dilate i.val aFourSeries) = 0 := by
  refine ⟨⟨⟨aFourOperator, operator_spec⟩, ?_⟩, operator_spec⟩
  intro k hk
  by_contra! h
  exact no_order_lt_eleven observation_det_ne_zero k h hk

end D5.S1.Recurrence.DingDualIndicator.AFour
