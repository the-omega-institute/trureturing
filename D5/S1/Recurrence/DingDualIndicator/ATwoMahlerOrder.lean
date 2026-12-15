/- GID: D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: Ding’s original modulus-two indicator series has least homogeneous 2-Mahler order six. -/

import D5.S1.Recurrence.DingDualIndicator.MahlerOrder
import Batteries.Tactic.OpenPrivate

/-!
The original modulus-two indicator recurrence of Ding, arXiv:2612.17056v2,
§10, (10.1), and the minimal-equation clause of §13, Question 5.
-/

open scoped BigOperators Matrix
open Matrix

namespace D5.S1.Recurrence.DingDualIndicator.ATwo

open private sectionPoly coeff_sectionPoly section_relation eq_zero_of_sections
  vecMul_eq_zero_of_det_ne_zero from D5.S1.Recurrence.DingDualIndicator.MahlerOrder

/-- Ding's original indicator sequence at modulus two. -/
def aTwo : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 =>
    let a := aTwo ((n+2)/2)
    if (n+2) % 2 = 0 then a
    else a + aTwo ((n+2)/2 + a % 2)
termination_by n => n
decreasing_by all_goals omega

private theorem aTwo_even (n : ℕ) : aTwo (2*n) = aTwo n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1) = 2*n+2 by omega, aTwo.eq_3]
    rw [ite_eq_left (by omega), show (2*n+2)/2 = n+1 by omega]

private theorem aTwo_odd (n : ℕ) (hn : 0 < n) :
    aTwo (2*n+1) = aTwo n + aTwo (n + aTwo n % 2) := by
  rw [show 2*n+1 = (2*n-1)+2 by omega, aTwo.eq_3]
  rw [ite_eq_right (by omega), show (2*n-1+2)/2 = n by omega]

private def evenDigit : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,0,0,1,0;
     0,0,0,0,1,1; 0,0,1,0,0,0; 0,0,1,1,0,0]

private def oddDigit : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0,0,0,0,0,0; 0,2,0,0,1,1; 0,0,1,1,0,0;
     0,0,0,1,0,0; 1,0,0,0,0,0; 1,0,0,0,0,0]

private def initial : Fin 6 → ℤ := ![1,0,0,0,0,0]

private def rationalDigit (D : Matrix (Fin 6) (Fin 6) ℤ) : Matrix (Fin 6) (Fin 6) ℚ :=
  D.map (Int.castRingHom ℚ)

/-- Positive-index states store the even first entry or the two odd-first pairs. -/
private def pairState (a b : ℕ) : Fin 6 → ℚ :=
  if a % 2 = 0 then ![0,a,0,0,0,0]
  else if b % 2 = 0 then ![0,0,a,b,0,0]
  else ![0,0,0,0,a,b]

private def digitVector (n : ℕ) : Fin 6 → ℚ :=
  if n = 0 then (fun i => (initial i : ℚ)) else pairState (aTwo n) (aTwo (n+1))

private theorem digitVector_zero : digitVector 0 = fun i => (initial i : ℚ) := by
  simp [digitVector]

private theorem pairState_even (a b : ℕ) :
    pairState a (if a % 2 = 0 then a+a else a+b) =
      rationalDigit evenDigit *ᵥ pairState a b := by
  by_cases ha : a % 2 = 0
  · simp only [ha, ite_true, pairState]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, rationalDigit, evenDigit]
  · by_cases hb : b % 2 = 0
    all_goals
      have hab : (a+b) % 2 = 0 ↔ ¬ b % 2 = 0 := by omega
      simp only [ha, hb, hab, ite_true, ite_false, not_true_eq_false, not_false_eq_true, pairState]
      funext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, rationalDigit, evenDigit]

private theorem pairState_odd (a b : ℕ) :
    pairState (if a % 2 = 0 then a+a else a+b) b =
      rationalDigit oddDigit *ᵥ pairState a b := by
  by_cases ha : a % 2 = 0
  · have haa : (a+a) % 2 = 0 := by omega
    simp only [ha, haa, ite_true, pairState]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, rationalDigit, oddDigit, two_mul]
  · by_cases hb : b % 2 = 0
    all_goals
      have hab : (a+b) % 2 = 0 ↔ ¬ b % 2 = 0 := by omega
      simp only [ha, hb, hab, ite_true, ite_false, not_true_eq_false, not_false_eq_true, pairState]
      funext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, rationalDigit, oddDigit]

private theorem aTwo_odd_branch (n : ℕ) (hn : 0 < n) :
    aTwo (2*n+1) =
      if aTwo n % 2 = 0 then aTwo n + aTwo n else aTwo n + aTwo (n+1) := by
  rw [aTwo_odd n hn]
  split
  · rename_i h
    rw [h, Nat.add_zero]
  · rename_i h
    rw [show aTwo n % 2 = 1 by omega]

private theorem digitVector_even (n : ℕ) :
    digitVector (2*n) = rationalDigit evenDigit *ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    funext i
    fin_cases i <;> norm_num [digitVector, rationalDigit, initial, evenDigit, mulVec,
      dotProduct, Fin.sum_univ_succ]
  · rw [digitVector, ite_eq_right (by omega), aTwo_even, aTwo_odd_branch n (by omega),
      digitVector, ite_eq_right hn]
    exact pairState_even _ _

private theorem digitVector_odd (n : ℕ) :
    digitVector (2*n+1) = rationalDigit oddDigit *ᵥ digitVector n := by
  by_cases hn : n = 0
  · subst n
    funext i
    fin_cases i <;> norm_num [digitVector, aTwo.eq_2, aTwo_even 1, pairState, rationalDigit,
      initial, oddDigit, mulVec, dotProduct, Fin.sum_univ_succ]
  · rw [digitVector, ite_eq_right (by omega), show 2*n+1+1 = 2*(n+1) by omega,
      aTwo_even, aTwo_odd_branch n (by omega), digitVector, ite_eq_right hn]
    exact pairState_odd _ _

private def transition {R : Type*} [CommRing R] (x : R) : Matrix (Fin 6) (Fin 6) R :=
  of fun i j => (evenDigit i j : R) + x * (oddDigit i j : R)

private def output {R : Type*} [CommRing R] : Fin 6 → R := ![0,1,1,0,1,0]

private theorem transition_eq {R : Type*} [CommRing R] (x : R) :
    transition x =
      !![1,0,0,0,0,0; 0,1+2*x,0,0,x,x; 0,0,x,x,1,0;
         0,0,0,x,1,1; x,0,1,0,0,0; x,0,1,1,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transition, evenDigit, oddDigit, mul_comm]

set_option maxHeartbeats 1000000 in
-- Laplace expansion simplifies the zero entries in the six-by-six matrix.
private theorem det_transition {R : Type*} [CommRing R] (x : R) :
    (transition x).det = 1+2*x := by
  rw [transition_eq]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ
private abbrev emb : Poly →+* Series := Polynomial.coeToPowerSeries.ringHom
private noncomputable abbrev expand (d : ℕ) (hd : d ≠ 0) := PowerSeries.expand (R := ℚ) d hd
private noncomputable abbrev twice := expand 2 (by decide)

private noncomputable def W (i : Fin 6) : Series :=
  PowerSeries.mk fun n => digitVector n i

/-- The ordinary generating series of the original modulus-two sequence. -/
noncomputable def aTwoSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (aTwo n : ℚ)

private theorem coeff_transition (i j : Fin 6) (f : Series) (n : ℕ) :
    PowerSeries.coeff n (transition (PowerSeries.X : Series) i j * f) =
      (evenDigit i j : ℚ) * PowerSeries.coeff n f +
        (oddDigit i j : ℚ) * PowerSeries.coeff n (PowerSeries.X * f) := by
  change PowerSeries.coeff n (((evenDigit i j : Series) +
    PowerSeries.X * (oddDigit i j : Series)) * f) = _
  rw [add_mul, mul_assoc, mul_left_comm PowerSeries.X]
  have cast (z : ℤ) : (z : Series) = PowerSeries.C (z : ℚ) := by
    simp only [map_intCast]
  rw [cast, cast]
  simp

private theorem W_recurrence :
    W = transition (PowerSeries.X : Series) *ᵥ (twice ∘ W) := by
  funext i
  ext n
  simp only [mulVec, dotProduct, map_sum, coeff_transition, W, PowerSeries.coeff_mk,
    Function.comp_apply]
  rcases (show n = 2 * (n/2) ∨ n = 2 * (n/2) + 1 by omega) with he | ho
  · generalize n / 2 = m at he
    subst n
    have hvanish (j : Fin 6) :
        PowerSeries.coeff (2*m)
            (PowerSeries.X * twice (PowerSeries.mk fun n => digitVector n j)) = 0 := by
      cases m with
      | zero => simp
      | succ m =>
        rw [show 2*(m+1) = (2*m+1)+1 by omega, PowerSeries.coeff_succ_X_mul]
        exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    simp only [hvanish, mul_zero, add_zero, expand, twice, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_mk]
    exact congrFun (digitVector_even m) i
  · generalize n / 2 = m at ho
    subst n
    have hvanish (j : Fin 6) :
        PowerSeries.coeff (2*m+1) (twice (PowerSeries.mk fun n => digitVector n j)) = 0 :=
      PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
    simp only [hvanish, mul_zero, zero_add, PowerSeries.coeff_succ_X_mul,
      expand, twice, PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk]
    exact congrFun (digitVector_odd m) i

private theorem series_output : aTwoSeries = output ⬝ᵥ W := by
  ext n
  simp only [aTwoSeries, W, PowerSeries.coeff_mk, dotProduct, output, Fin.sum_univ_succ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, one_mul,
    Fin.sum_univ_zero, add_zero, zero_add, map_add, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n
    norm_num [aTwo.eq_1, digitVector, initial]
  · simp only [digitVector, hn, ite_false, pairState]
    split
    · simp
    · split <;> simp

/-! ## Polynomial relations and observations -/

private theorem section_degree (r : Fin 2) (p : Poly) (D : ℕ)
    (hp : p.natDegree ≤ D + 1) :
    (sectionPoly r p).natDegree ≤ (D + 1)/2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_sectionPoly]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  omega

private theorem transition_degree (i j : Fin 6) :
    (transition (Polynomial.X : Poly) i j).natDegree ≤ 1 := by
  change ((evenDigit i j : Poly) + Polynomial.X * (oddDigit i j : Poly)).natDegree ≤ 1
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact Polynomial.natDegree_mul_le_of_le
      (show Polynomial.X.natDegree ≤ 1 by simp)
      (show (oddDigit i j : Poly).natDegree ≤ 0 by simp)

private theorem transition_det_ne_zero (s : ℕ) :
    (transition ((Polynomial.X : Poly)^(2^s))).det ≠ 0 := by
  rw [det_transition]
  intro h
  have he := congrArg (Polynomial.eval (1 : ℚ)) h
  norm_num at he

private theorem map_transition {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : (transition x).map f = transition (f x) := by
  ext i j
  simp [transition]

private theorem relation_after_transition (p : Fin 6 → Poly) (h : (emb ∘ p) ⬝ᵥ W = 0) :
    (emb ∘ (p ᵥ* transition (Polynomial.X : Poly))) ⬝ᵥ (twice ∘ W) = 0 := by
  have hp : emb ∘ (p ᵥ* transition (Polynomial.X : Poly)) =
      (emb ∘ p) ᵥ* transition (PowerSeries.X : Series) := by
    funext i
    change emb ((p ᵥ* _) i) = _
    rw [RingHom.map_vecMul, map_transition]
    simp [emb]
  rw [hp, ← dotProduct_mulVec, ← W_recurrence]
  exact h

/-! ## Observations at a common level of substitution -/

private def observation {R : Type*} [CommRing R] (x : R) :
    (s : ℕ) → Matrix (Fin (s + 1)) (Fin 6) R
  | 0 => of fun _ => output
  | s+1 => of <| Fin.snoc (fun i => observation x s i ᵥ* transition (x^(2^s)))
      (output)

private theorem map_output {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : f ∘ output = output := by
  funext i
  fin_cases i <;> simp [output]

private theorem map_observation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) :
    (observation x s).map f = observation (f x) s := by
  induction s with
  | zero =>
    funext i j
    exact congrFun (map_output f) j
  | succ s ih =>
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Matrix.map_apply, observation, Matrix.of_apply, Fin.snoc_last]
      exact congrFun (map_output f) j
    · simp only [Matrix.map_apply, observation, Matrix.of_apply, Fin.snoc_castSucc]
      rw [RingHom.map_vecMul, map_transition, map_pow]
      exact congrArg (fun A : Matrix (Fin (s + 1)) (Fin 6) S => (A k ᵥ* _) j) ih

private theorem observation_prefix {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    (observation x (s + 1)).submatrix Fin.castSucc id =
      observation x s * transition (x^(2^s)) := by
  funext i j
  simp [Matrix.submatrix_apply, observation, vecMul, Matrix.mul_apply, dotProduct]

private noncomputable abbrev dilate (s : ℕ) : Series →ₐ[ℚ] Series :=
  expand (2^s) (pow_ne_zero _ (by decide))

private theorem dilate_succ (s : ℕ) (f : Series) : dilate (s+1) f = dilate s (twice f) := by
  simpa only [dilate, twice, expand, pow_succ] using
    PowerSeries.expand_mul (2^s) (pow_ne_zero _ (by decide)) 2 (by decide) f

private theorem dilate_X (s : ℕ) : dilate s PowerSeries.X = PowerSeries.X ^ (2^s) :=
  PowerSeries.expand_X ..

private theorem dilate_W (s : ℕ) : dilate s ∘ W =
    transition ((PowerSeries.X : Series)^(2^s)) *ᵥ (dilate (s+1) ∘ W) := by
  funext i
  change (dilate s).toRingHom (W i) = _
  conv_lhs => rw [W_recurrence]
  rw [RingHom.map_mulVec, map_transition]
  change (transition (dilate s PowerSeries.X) *ᵥ _) i = _
  rw [dilate_X]
  have h : (dilate s).toRingHom ∘ (twice ∘ W) = dilate (s+1) ∘ W :=
    funext fun j => (dilate_succ s (W j)).symm
  rw [h]

private theorem dilate_output (s : ℕ) : dilate s aTwoSeries =
    output ⬝ᵥ (dilate s ∘ W) := by
  rw [series_output]
  change (dilate s).toRingHom (_ ⬝ᵥ _) = _
  rw [RingHom.map_dotProduct, map_output]
  rfl

private theorem observation_series (s : ℕ) (i : Fin (s + 1)) :
    dilate i.val aTwoSeries =
      observation (PowerSeries.X : Series) s i ⬝ᵥ (dilate s ∘ W) := by
  induction s with
  | zero =>
    have hi : i.val = 0 := Nat.lt_succ_iff.mp i.isLt |> Nat.eq_zero_of_le_zero
    rw [hi]
    change dilate 0 aTwoSeries = output ⬝ᵥ (dilate 0 ∘ W)
    exact dilate_output 0
  | succ s ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have hrow : observation (PowerSeries.X : Series) (s+1) (Fin.last (s + 1)) =
          output := by
        funext j
        simp only [observation, Matrix.of_apply, Fin.snoc_last]
      rw [hrow, Fin.val_last]
      exact dilate_output (s+1)
    · have hrow : observation (PowerSeries.X : Series) (s+1) k.castSucc =
          observation (PowerSeries.X : Series) s k ᵥ* transition (PowerSeries.X^(2^s)) := by
        funext j
        simp only [observation, Matrix.of_apply, Fin.snoc_castSucc]
      rw [Fin.val_castSucc, ih k, hrow]
      conv_lhs => rw [dilate_W s]
      rw [dotProduct_mulVec]

private theorem map_observation_series (s : ℕ) :
    (observation (Polynomial.X : Poly) s).map emb =
      observation (PowerSeries.X : Series) s := by
  rw [map_observation, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

private theorem scalar_relation (s : ℕ) (p : Fin (s + 1) → Poly) :
    (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aTwoSeries) =
      (emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s)) ⬝ᵥ (dilate s ∘ W) := by
  have hp : emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s) =
      (emb ∘ p) ᵥ* observation (PowerSeries.X : Series) s := by
    funext i
    change emb ((p ᵥ* _) i) = _
    rw [RingHom.map_vecMul, map_observation_series]
  rw [hp, ← dotProduct_mulVec]
  congr 1
  exact funext (observation_series s)

/-! ## The cofactor operator -/

private noncomputable def paddedObservation : Matrix (Fin 7) (Fin 7) Poly :=
  of fun i => Fin.cons 0 (observation (Polynomial.X : Poly) 6 i)

/-- Order-six operator from the signed maximal minors of the seven observation rows. -/
noncomputable def aTwoOperator (i : Fin 7) : Polynomial ℚ :=
  paddedObservation.adjugate 0 i

private theorem operator_mul_observation :
    aTwoOperator ᵥ* observation (Polynomial.X : Poly) 6 = 0 := by
  have hdet : paddedObservation.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero 0 (by intro i; rfl)
  have h := Matrix.adjugate_mul paddedObservation
  rw [hdet, zero_smul] at h
  funext j
  exact congrFun (congrFun h 0) j.succ

private theorem operator_last_formula :
    aTwoOperator (Fin.last 6) =
      (observation (Polynomial.X : Poly) 5).det *
        (transition ((Polynomial.X : Poly)^(2^5))).det := by
  rw [aTwoOperator, Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsub : paddedObservation.submatrix (Fin.last 6).succAbove (0 : Fin 7).succAbove =
      observation (Polynomial.X : Poly) 5 * transition ((Polynomial.X : Poly)^(2^5)) := by
    rw [← observation_prefix]
    funext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero,
      paddedObservation, of_apply, Fin.cons_succ, id_eq]
  rw [hsub, det_mul]
  norm_num

/-! ## The degree-one coefficient test -/

private def digitSampleArray : ℕ → ℕ → Array ℤ
  | 0, _ => Array.ofFn initial
  | t+1, n =>
    let prev := digitSampleArray t (n/2)
    Array.ofFn ((if n % 2 = 0 then evenDigit else oddDigit) *ᵥ
      fun i => prev.getD (i : Fin 6).val 0)

private def digitSample (t n : ℕ) (i : Fin 6) : ℤ :=
  (digitSampleArray t n).getD i.val 0

private theorem digitSample_succ (t n : ℕ) :
    digitSample (t+1) n = (if n % 2 = 0 then evenDigit else oddDigit) *ᵥ digitSample t (n/2) := by
  funext i
  simp [digitSample, digitSampleArray, Array.getD]
  rfl

private theorem digitSample_eq (t n : ℕ) (hn : n < 2 ^ t) :
    (fun i => (digitSample t n i : ℚ)) = digitVector n := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    funext i
    simpa [digitSample, digitSampleArray, Array.getD] using (congrFun digitVector_zero i).symm
  | succ t ih =>
    have hm : n/2 < 2^t := by rw [pow_succ] at hn; omega
    rw [digitSample_succ]
    funext i
    change (Int.castRingHom ℚ) (((if n % 2 = 0 then evenDigit else oddDigit) *ᵥ
      digitSample t (n/2)) i) = digitVector n i
    rw [RingHom.map_mulVec]
    have hcast : (Int.castRingHom ℚ) ∘ digitSample t (n/2) = digitVector (n/2) := ih _ hm
    rw [hcast]
    by_cases h : n % 2 = 0
    · rw [ite_eq_left h]
      change (rationalDigit evenDigit *ᵥ digitVector (n/2)) i = _
      rw [← digitVector_even, show 2*(n/2) = n by omega]
    · rw [ite_eq_right h]
      change (rationalDigit oddDigit *ᵥ digitVector (n/2)) i = _
      rw [← digitVector_odd, show 2*(n/2)+1 = n by omega]

private def testIndex : Fin 12 → ℕ :=
  ![0,1,2,3,4,5,7,8,9,10,11,14]

private def coefficientColumn : Fin 12 ≃ Fin 2 × Fin 6 := (finProdFinEquiv (m := 2) (n := 6)).symm

private def coefficientTest : Matrix (Fin 12) (Fin 12) ℤ :=
  of fun i j =>
    if (coefficientColumn j).1.val ≤ testIndex i then
      digitSample 4 (testIndex i - (coefficientColumn j).1.val) ((coefficientColumn j).2)
    else 0

private theorem testIndex_lt (i : Fin 12) : testIndex i < 2^4 := by
  fin_cases i <;> decide

private theorem coefficientTest_entry (i j : Fin 12) :
    (coefficientTest i j : ℚ) =
      if (coefficientColumn j).1.val ≤ testIndex i then
        PowerSeries.coeff (testIndex i - (coefficientColumn j).1.val) (W ((coefficientColumn j).2))
      else 0 := by
  unfold coefficientTest
  dsimp only [Matrix.of_apply]
  split_ifs with h
  · rw [W, PowerSeries.coeff_mk]
    exact congrFun (digitSample_eq 4 _ (lt_of_le_of_lt (Nat.sub_le ..) (testIndex_lt i))) _
  · simp

private theorem coeff_poly_mul_of_degree_le_one (p : Poly) (hp : p.natDegree ≤ 1)
    (f : Series) (n : ℕ) :
    PowerSeries.coeff n (emb p * f) =
      ∑ j : Fin 2, p.coeff j.val * if j.val ≤ n then PowerSeries.coeff (n-j.val) f else 0 := by
  have hx : emb p = ∑ j : Fin 2, PowerSeries.C (p.coeff j.val) * PowerSeries.X ^ j.val := by
    have h := p.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
    rw [← Fin.sum_univ_eq_sum_range] at h
    conv_lhs => rw [h]
    simp [emb]
  rw [hx, Finset.sum_mul, map_sum]
  simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']

private theorem bounded_relation_zero (hdet : coefficientTest.det = 512) (p : Fin 6 → Poly)
    (hdegree : ∀ i, (p i).natDegree ≤ 1) (hp : (emb ∘ p) ⬝ᵥ W = 0) : p = 0 := by
  let A := coefficientTest.map (Int.castRingHom ℚ)
  let v : Fin 12 → ℚ := fun j => (p (coefficientColumn j).2).coeff (coefficientColumn j).1.val
  have hA : A.det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix coefficientTest).det ≠ _
    rw [← RingHom.map_det, hdet]
    norm_num
  have hAv : A *ᵥ v = 0 := by
    funext i
    have h := congrArg (PowerSeries.coeff (testIndex i)) hp
    simp only [dotProduct, Function.comp_apply, map_zero, map_sum,
      coeff_poly_mul_of_degree_le_one _ (hdegree _)] at h
    change (∑ j : Fin 12, (coefficientTest i j : ℚ) * v j) = 0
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
  by_cases hn : n < 2
  · have he := congrFun hv (coefficientColumn.symm (⟨n, hn⟩, i))
    simpa [v] using he
  · rw [Pi.zero_apply, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegree i) (by omega))

/-! ## Descent and minimality -/

private theorem independent_W (hdet : coefficientTest.det = 512) (p : Fin 6 → Poly)
    (hp : (emb ∘ p) ⬝ᵥ W = 0) : p = 0 := by
  suffices hb : ∀ (D : ℕ) (r : Fin 6 → Poly), (∀ i, (r i).natDegree ≤ D) →
      (emb ∘ r) ⬝ᵥ W = 0 → r = 0 by
    exact hb (∑ i : Fin 6, (p i).natDegree) p
      (fun i => Finset.single_le_sum (f := fun j : Fin 6 => (p j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hp
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro r hr hrW
    by_cases hD : D ≤ 1
    · exact bounded_relation_zero hdet r (fun i => (hr i).trans hD) hrW
    let q := r ᵥ* transition (Polynomial.X : Poly)
    have hq (i : Fin 6) : (q i).natDegree ≤ D+1 := by
      change (∑ j : Fin 6, r j * transition (Polynomial.X : Poly) j i).natDegree ≤ D+1
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact Polynomial.natDegree_mul_le_of_le (hr j) (transition_degree j i)
    have hs (k : Fin 2) : sectionPoly k ∘ q = 0 := by
      apply ih ((D+1)/2) (by omega)
      · intro i
        exact section_degree k _ _ (hq i)
      · exact section_relation (by decide) k q W (relation_after_transition r hrW)
    apply vecMul_eq_zero_of_det_ne_zero (by simpa using transition_det_ne_zero 0)
    change q = 0
    funext i
    exact eq_zero_of_sections (by decide) _ (fun k => congrFun (hs k) i)

private theorem independent_dilated_W (hdet : coefficientTest.det = 512) (s : ℕ)
    (p : Fin 6 → Poly) (hp : (emb ∘ p) ⬝ᵥ (dilate s ∘ W) = 0) : p = 0 := by
  let hd : 2^s ≠ 0 := pow_ne_zero _ (by decide)
  have hs (r : Fin (2^s)) : sectionPoly r ∘ p = 0 :=
    independent_W hdet _ (section_relation hd r p W hp)
  funext i
  exact eq_zero_of_sections hd _ (fun r => congrFun (hs r) i)

private theorem independent_observations (hdet : coefficientTest.det = 512)
    (hObs : (observation (Polynomial.X : Poly) 5).det ≠ 0) (p : Fin 6 → Poly)
    (h : (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aTwoSeries) = 0) : p = 0 := by
  apply vecMul_eq_zero_of_det_ne_zero hObs
  exact independent_dilated_W hdet 5 _ ((scalar_relation 5 p).symm.trans h)

private theorem no_order_lt_six (hdet : coefficientTest.det = 512)
    (hObs : (observation (Polynomial.X : Poly) 5).det ≠ 0) (k : ℕ) (hk : k < 6)
    (h : HasHomogeneousMahlerOrder aTwoSeries k) : False := by
  obtain ⟨p, hlast, hp⟩ := h
  let q : Fin 6 → Poly := fun i => if hi : i.val < k+1 then p ⟨i.val, hi⟩ else 0
  have hq : (emb ∘ q) ⬝ᵥ (fun i => dilate i.val aTwoSeries) = 0 := by
    let e : Fin (k+1) ↪ Fin 6 := Fin.castLEEmb (by omega)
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
  have hzero := congrFun (independent_observations hdet hObs q hq) (⟨k, hk⟩ : Fin 6)
  apply hlast
  simpa [q, Fin.last] using hzero

private theorem operator_relation :
    (emb ∘ aTwoOperator) ⬝ᵥ (fun i => dilate i.val aTwoSeries) = 0 := by
  rw [scalar_relation, operator_mul_observation]
  simp [dotProduct, emb]


/-! ## Finite determinant checks -/

open private det_small from D5.S1.Recurrence.DingDualIndicator.MahlerOrder

/-- Row permutation for integer triangularization of the degree-one test. -/
private def pivotOrder : Equiv.Perm (Fin 12) :=
  Equiv.swap (1 : Fin 12) 3 * Equiv.swap (3 : Fin 12) 5 * Equiv.swap (6 : Fin 12) 9

private def elimination : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -3, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, -2, 1, 0, 0, 0, 0, 0;
    0, 0, -5, 1, 0, 0, 0, 2, 0, 0, 0, 0;
    0, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 8, 5, -1, 0, 0, 0, -2, -8, 4, 0, 0;
    0, 0, 1, -2, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 3, 3, 0, 0, 0, -2, 0, -4, -2, 4]

private def triangularTest : Matrix (Fin 12) (Fin 12) ℤ :=
  elimination * coefficientTest.submatrix pivotOrder id

private theorem lower_elimination : elimination.IsLowerTriangular := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- The kernel checks the entries below the diagonal of the transformed test.
private theorem upper_test : triangularTest.IsUpperTriangular := by
  have h : ((List.finRange 12).all fun i => (List.finRange 12).all fun j =>
      decide (j < i → triangularTest i j = 0)) = true := by
    decide +kernel
  intro i j hij
  have hrow := List.all_eq_true.mp h i (by simp)
  exact (of_decide_eq_true (List.all_eq_true.mp hrow j (by simp))) hij

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- The diagonal entries are computed from the digit samples and row multipliers.
private theorem triangularTest_diagonal : (∏ i : Fin 12, triangularTest i i) = -16384 := by
  decide +kernel

private theorem coefficientTest_det : coefficientTest.det = 512 := by
  have hElimination : (∏ i : Fin 12, elimination i i) = 32 := by cbv
  have hsign : Equiv.Perm.sign pivotOrder = -1 := by
    simp [pivotOrder, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']
  have h := det_of_isUpperTriangular upper_test
  rw [triangularTest_diagonal, triangularTest, det_mul, det_permute, hsign,
    det_of_isLowerTriangular elimination lower_elimination, hElimination] at h
  norm_num at h
  linarith

set_option cbv.maxSteps 200000 in
private theorem observation_integer_det : (observation (1 : ℤ) 5).det = 2 := by
  rw [det_small]
  cbv


private theorem observation_at_one :
    Polynomial.eval 1 (observation (Polynomial.X : Poly) 5).det = 2 := by
  change (Polynomial.evalRingHom (1 : ℚ)) _ = _
  rw [RingHom.map_det]
  change ((observation (Polynomial.X : Poly) 5).map (Polynomial.evalRingHom (1 : ℚ))).det = _
  rw [map_observation, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  rw [← show (Int.castRingHom ℚ) (1 : ℤ) = 1 from map_one _,
    ← map_observation]
  change ((Int.castRingHom ℚ).mapMatrix (observation (1 : ℤ) 5)).det = _
  rw [← RingHom.map_det, observation_integer_det]
  norm_num

private theorem observation_det_ne_zero : (observation (Polynomial.X : Poly) 5).det ≠ 0 := by
  intro h
  have he := observation_at_one
  rw [h, Polynomial.eval_zero] at he
  norm_num at he

private theorem operator_last_at_one :
    (aTwoOperator (Fin.last 6)).eval 1 = 6 := by
  rw [operator_last_formula, Polynomial.eval_mul, observation_at_one, det_transition]
  norm_num

set_option maxRecDepth 2000 in
private theorem order_six : HasHomogeneousMahlerOrder aTwoSeries 6 := by
  refine ⟨aTwoOperator, ?_, ?_⟩
  · intro h
    have he := operator_last_at_one
    rw [h, Polynomial.eval_zero] at he
    norm_num at he
  · simpa only [dotProduct, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply]
      using operator_relation

/-- Six is attained and every smaller homogeneous order is excluded. -/
theorem ding_q5_a_two : IsLeast (homogeneousMahlerOrders aTwoSeries) 6 := by
  refine ⟨order_six, ?_⟩
  intro k hk
  by_contra! h
  exact no_order_lt_six coefficientTest_det observation_det_ne_zero k h hk

end D5.S1.Recurrence.DingDualIndicator.ATwo
