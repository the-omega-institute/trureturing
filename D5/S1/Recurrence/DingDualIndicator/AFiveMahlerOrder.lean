/- GID: D5/S1/Recurrence/DingDualIndicator/AFiveMahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/AFiveMahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.LaurentSeries]
   utility: none
   digest: Ding’s original modulus-five series has least homogeneous 2-Mahler order twelve. -/

import D5.S1.Recurrence.DingDualIndicator.AFiveCoordinates
import D5.S1.Recurrence.DingDualIndicator.AFourMahlerOrder
import Mathlib.RingTheory.LaurentSeries

/-! Ding, arXiv:2612.17056v2, §13, Question 5 at modulus five. -/

open scoped BigOperators Matrix LaurentSeries
open Matrix

/-! Finite observation matrices for the digit-transition pencils. -/

namespace D5.S1.Recurrence.DingDualIndicator.MahlerObservation

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
variable (pencil : R → Matrix (Fin n) (Fin n) R) (output : R → Fin n → R)

/-- Materialize each row before using it in the next matrix multiplication. -/
def dilatedRows (x : R) : (s : ℕ) → Vector (Vector R n) (s + 1)
  | 0 => Vector.ofFn fun _ => Vector.ofFn (output x)
  | s + 1 =>
    let prev := dilatedRows x s
    let step := pencil (x ^ (2 ^ s))
    Vector.ofFn (Fin.snoc (fun i => Vector.ofFn ((prev.get i).get ᵥ* step))
      (Vector.ofFn (output (x ^ (2 ^ (s + 1))))))

/-- Observation rows at common dilation \(2^s\), ordered by increasing dilation. -/
def dilatedMatrix (x : R) (s : ℕ) : Matrix (Fin (s + 1)) (Fin n) R :=
  of fun i j => ((dilatedRows pencil output x s).get i).get j

private theorem get_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) (i : Fin m) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'i.isLt = f i
  rw [Vector.getElem_ofFn]

theorem dilated_last (x : R) (s : ℕ) :
    dilatedMatrix pencil output x s (Fin.last s) = output (x ^ (2 ^ s)) := by
  cases s <;> funext j <;>
    simp only [dilatedMatrix, dilatedRows, of_apply, get_ofFn, Fin.snoc_last, pow_zero, pow_one]

theorem dilated_prefix (x : R) (s : ℕ) :
    (dilatedMatrix pencil output x (s + 1)).submatrix Fin.castSucc id =
      dilatedMatrix pencil output x s * pencil (x ^ (2 ^ s)) := by
  funext i j
  simp only [dilatedMatrix, dilatedRows, Matrix.submatrix_apply, id_eq, of_apply, get_ofFn,
    Fin.snoc_castSucc, Matrix.mul_apply, vecMul, dotProduct]

theorem map_dilatedMatrix (f : R →+* S) (pencil' : S → Matrix (Fin n) (Fin n) S)
    (output' : S → Fin n → S) (pencil_map : ∀ y, (pencil y).map f = pencil' (f y))
    (output_map : ∀ y, f ∘ output y = output' (f y)) (x : R) (s : ℕ) :
    (dilatedMatrix pencil output x s).map f = dilatedMatrix pencil' output' (f x) s := by
  induction s with
  | zero =>
    funext i j
    have e : i = Fin.last 0 := (Fin.eq_zero i).trans (Fin.eq_zero (Fin.last 0)).symm
    simp only [e, Matrix.map_apply, dilated_last, pow_zero, pow_one]
    exact congrFun (output_map x) j
  | succ s ih =>
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Matrix.map_apply, dilated_last]
      rw [← map_pow]
      exact congrFun (output_map (x ^ (2 ^ (s + 1)))) j
    · have h₁ := congrFun (congrFun (dilated_prefix pencil output x s) k) j
      have h₂ := congrFun (congrFun (dilated_prefix pencil' output' (f x) s) k) j
      change dilatedMatrix pencil output x (s + 1) k.castSucc j = _ at h₁
      change dilatedMatrix pencil' output' (f x) (s + 1) k.castSucc j = _ at h₂
      rw [Matrix.map_apply, h₁, h₂, RingHom.map_matrix_mul, ih, pencil_map, map_pow]

/-- Materialized observation rows for a constant output. -/
def observationRows (output : Fin n → R) (x : R) (s : ℕ) :
    Vector (Vector R n) (s + 1) :=
  dilatedRows pencil (fun _ => output) x s

/-- Observation matrix for a constant output. -/
def observationMatrix (output : Fin n → R) (x : R) (s : ℕ) :
    Matrix (Fin (s + 1)) (Fin n) R :=
  dilatedMatrix pencil (fun _ => output) x s

theorem observation_last (output : Fin n → R) (x : R) (s : ℕ) :
    observationMatrix pencil output x s (Fin.last s) = output :=
  dilated_last pencil (fun _ => output) x s

theorem observation_prefix (output : Fin n → R) (x : R) (s : ℕ) :
    (observationMatrix pencil output x (s + 1)).submatrix Fin.castSucc id =
      observationMatrix pencil output x s * pencil (x ^ (2 ^ s)) :=
  dilated_prefix pencil (fun _ => output) x s

theorem map_observation (output : Fin n → R) (f : R →+* S) (pencil' : S → Matrix (Fin n) (Fin n) S)
    (output' : Fin n → S) (pencil_map : ∀ y, (pencil y).map f = pencil' (f y))
    (output_map : f ∘ output = output') (x : R) (s : ℕ) :
    (observationMatrix pencil output x s).map f =
      observationMatrix pencil' output' (f x) s :=
  map_dilatedMatrix pencil (fun _ => output) f pencil' (fun _ => output')
    pencil_map (fun _ => output_map) x s

end D5.S1.Recurrence.DingDualIndicator.MahlerObservation

namespace D5.S1.Recurrence.DingDualIndicator.AFive

open AFour (signedMinors signedMinors_mul det_ne_zero_of_evaluation)

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ
private abbrev F := ZMod 101

private def observationRows {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    Vector (Vector R 12) (s + 1) :=
  MahlerObservation.observationRows transition output x s

/-- Observation rows at common dilation \(2^s\), ordered by increasing dilation. -/
irreducible_def observation {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    Matrix (Fin (s + 1)) (Fin 12) R :=
  of fun i j => ((observationRows x s).get i).get j

private theorem observation_last {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    observation x s (Fin.last s) = output := by
  rw [observation_def]
  exact MahlerObservation.observation_last transition output x s

private theorem observation_prefix {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    (observation x (s + 1)).submatrix Fin.castSucc id =
      observation x s * transition (x^(2^s)) := by
  rw [observation_def x (s + 1), observation_def x s]
  exact MahlerObservation.observation_prefix transition output x s

private theorem output_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f ∘ (output : Fin 12 → R) = output := by
  funext i
  fin_cases i <;> simp [output]

private theorem map_observation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) : (observation x s).map f = observation (f x) s := by
  rw [observation_def x s, observation_def (f x) s]
  exact MahlerObservation.map_observation transition output f transition output
    (map_transition f) (output_map f) x s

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
    dilate s aFiveSeries = output ⬝ᵥ (dilate s ∘ coordinates) := by
  change (dilate s).toRingHom aFiveSeries = _
  rw [series_output, RingHom.map_dotProduct, output_map]
  rfl

private theorem observation_series (s : ℕ) (i : Fin (s + 1)) :
    dilate i.val aFiveSeries =
      observation (PowerSeries.X : Series) s i ⬝ᵥ (dilate s ∘ coordinates) := by
  induction s with
  | zero =>
    have e : i = Fin.last 0 := by
      apply Fin.ext
      have hi := i.isLt
      simp at hi ⊢
    rw [e, observation_last]
    exact read_dilate 0
  | succ s ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [observation_last]
      exact read_dilate (s + 1)
    · rw [show k.castSucc.val = k.val from rfl, ih k, dilate_coordinates s,
        dotProduct_mulVec]
      congr 1
      exact (congrFun (observation_prefix (PowerSeries.X : Series) s) k).symm

private theorem scalar_relation (s : ℕ) (p : Fin (s + 1) → Poly) :
    (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aFiveSeries) =
      (emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s)) ⬝ᵥ (dilate s ∘ coordinates) := by
  rw [show (fun i : Fin (s + 1) => dilate i.val aFiveSeries) =
    observation (PowerSeries.X : Series) s *ᵥ (dilate s ∘ coordinates) from
      funext (observation_series s), dotProduct_mulVec]
  congr 1
  funext i
  symm
  change emb ((p ᵥ* observation (Polynomial.X : Poly) s) i) = _
  rw [RingHom.map_vecMul, map_observation]
  simp [emb]

private def observationAtTwoRows : Vector (Vector F 12) 12 :=
  #v[#v[14,18,18,63,56,100,57,70,31,44,51,48],
     #v[54,39,59,48,76,10,12,61,23,52,45,50],
     #v[66,54,80,83,54,37,8,93,80,75,1,28],
     #v[80,87,64,95,59,90,15,84,86,100,77,59],
     #v[90,2,76,71,79,39,51,48,73,40,29,20],
     #v[55,1,9,93,76,76,39,23,93,10,71,80],
     #v[4,11,15,45,95,36,4,44,12,60,81,92],
     #v[100,5,100,97,72,76,55,91,71,27,26,19],
     #v[77,83,77,83,77,40,34,34,77,32,51,2],
     #v[15,95,15,95,15,95,15,95,15,72,15,31],
     #v[5,6,5,6,5,6,5,6,5,6,5,11],
     #v[0,1,0,1,0,1,0,1,0,1,0,1]]

/-- The coefficient of each dilation is the signed maximal minor deleting that row. -/
noncomputable def aFiveOperator : Fin 13 → Polynomial ℚ :=
  signedMinors (observation (Polynomial.X : Poly) 12)

private theorem last_minor {R : Type*} [CommRing R] (x : R) :
    signedMinors (observation x 12) (Fin.last 12) =
      (observation x 11).det * (transition (x^(2^11))).det := by
  rw [signedMinors, Fin.succAbove_last, observation_prefix, Matrix.det_mul]
  rw [Fin.val_last, (show Even (12 : ℕ) by decide).neg_one_pow, one_mul]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
set_option cbv.maxSteps 4000000 in
private theorem observation_and_transition_det_ne_zero :
    (observation (Polynomial.X : Poly) 11).det ≠ 0 ∧
      (transition ((Polynomial.X : Poly)^(2^11))).det ≠ 0 := by
  have observationDet : (observation (2 : F) 11).det = 53 := by
    -- Check all eleven matrix multiplications before evaluating the determinant.
    have rowsEq : observationRows (2 : F) 11 = observationAtTwoRows := by decide +kernel
    rw [observation_def, rowsEq, det_small]
    cbv
  constructor
  · refine det_ne_zero_of_evaluation _ (observation (2 : ℤ) 11) (observation (2 : F) 11) 2 ?_ ?_ ?_
    · rw [map_observation, map_observation, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_ofNat]
    · rw [map_observation, map_ofNat]
    · rw [observationDet]
      decide
  · have transitionDet : (transition ((2 : F)^(2^11))).det = 26 := by
      rw [show (2 : F)^(2^11) = 25 by decide +kernel, det_small]
      cbv
    have lastMinor : signedMinors (observation (2 : F) 12) (Fin.last 12) = 65 := by
      rw [last_minor, observationDet, transitionDet]
      decide +kernel
    refine det_ne_zero_of_evaluation _ (transition ((2 : ℤ)^(2^11)))
      (transition ((2 : F)^(2^11))) 2 ?_ ?_ ?_
    · rw [map_transition, map_transition, map_pow, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, map_ofNat]
    · rw [map_transition, map_pow, map_ofNat]
    · intro h
      rw [last_minor, h, mul_zero] at lastMinor
      exact (by decide : (0 : F) ≠ 65) lastMinor

set_option maxRecDepth 16000 in
private theorem operator_spec :
    aFiveOperator (Fin.last 12) ≠ 0 ∧
      (∑ i : Fin 13, (aFiveOperator i : PowerSeries ℚ) * dilate i.val aFiveSeries) = 0 := by
  constructor
  · rw [aFiveOperator, last_minor]
    exact mul_ne_zero observation_and_transition_det_ne_zero.1
      observation_and_transition_det_ne_zero.2
  · have h : (emb ∘ aFiveOperator) ⬝ᵥ (fun i => dilate i.val aFiveSeries) = 0 := by
      rw [scalar_relation, aFiveOperator, signedMinors_mul]
      simp [dotProduct, emb]
    simpa only [dotProduct, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] using h

private theorem independent_observations (p : Fin 12 → Poly)
    (hp : (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aFiveSeries) = 0) : p = 0 := by
  rw [scalar_relation] at hp
  let q := p ᵥ* observation (Polynomial.X : Poly) 11
  have hs (r : Fin (2^11)) : sectionPoly r ∘ q = 0 :=
    independent_coordinates _ (section_relation (by decide) r q coordinates hp)
  apply vecMul_eq_zero_of_det_ne_zero observation_and_transition_det_ne_zero.1
  funext i
  exact eq_zero_of_sections (by decide) _ (fun r => congrFun (hs r) i)

private theorem exclude_lower (k : ℕ) (hk : k < 12)
    (h : HasHomogeneousMahlerOrder aFiveSeries k) : False := by
  obtain ⟨p, hnz, hp⟩ := h
  let e : Fin (k+1) ↪ Fin 12 := Fin.castLEEmb (by omega)
  let q : Fin 12 → Poly := Function.extend e p 0
  have hq : (emb ∘ q) ⬝ᵥ (fun i => dilate i.val aFiveSeries) = 0 := by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      have he (i : Fin (k+1)) : (e i).val = i.val := rfl
      simpa only [Function.comp_apply, q, e.injective.extend_apply, he, emb,
        Polynomial.coeToPowerSeries.ringHom_apply, dilate, expand]
        using hp
    · intro i _ hi
      have hq_i : q i = 0 :=
        Function.extend_apply' p (0 : Fin 12 → Poly) i (by simpa using hi)
      simp [Function.comp_apply, hq_i]
  have he := congrFun (independent_observations q hq) (e (Fin.last k))
  exact hnz ((e.injective.extend_apply p 0 (Fin.last k)).symm.trans he)

private noncomputable abbrev seriesL : Series →+* ℚ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℚ

private noncomputable def toL : RatFunc ℚ →+* ℚ⸨X⸩ :=
  IsFractionRing.lift (g := seriesL.comp emb)
    ((HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)).comp
      (Polynomial.coe_injective ℚ))

private theorem toL_polynomial (p : Poly) :
    toL (algebraMap Poly (RatFunc ℚ) p) = seriesL (emb p) := by
  exact IsLocalization.lift_eq _ p

/-- Orders with rational-function coefficients acting in the Laurent series field at zero. -/
def rationalOrders (f : PowerSeries ℚ) : Set ℕ :=
  {k | ∃ p : Fin (k+1) → RatFunc ℚ, p (Fin.last k) ≠ 0 ∧
    (∑ i, toL (p i) * seriesL (dilate i.val f)) = 0}

theorem rational_order_iff (f : Series) (k : ℕ) :
    k ∈ rationalOrders f ↔ HasHomogeneousMahlerOrder f k := by
  change (∃ p : Fin (k+1) → RatFunc ℚ, p (Fin.last k) ≠ 0 ∧
      (∑ i, toL (p i) * seriesL (dilate i.val f)) = 0) ↔ _
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors Poly) p
    choose b hb using hd
    have he (i : Fin (k+1)) :
        algebraMap Poly (RatFunc ℚ) (b i) = algebraMap Poly (RatFunc ℚ) d.val * p i := by
      simpa only [Algebra.smul_def] using hb i
    have hden : algebraMap Poly (RatFunc ℚ) d.val ≠ 0 :=
      fun hz => nonZeroDivisors.ne_zero d.property
        ((IsFractionRing.injective Poly (RatFunc ℚ)) (by simp [hz]))
    refine ⟨b, ?_, ?_⟩
    · intro hz
      have ht := he (Fin.last k)
      rw [hz, map_zero] at ht
      exact mul_ne_zero hden hp ht.symm
    · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)
      change seriesL (∑ i : Fin (k+1), emb (b i) * dilate i.val f) = seriesL 0
      simp only [map_zero, map_sum, map_mul, ← toL_polynomial, he, mul_assoc,
        ← Finset.mul_sum, h, mul_zero]
  · rintro ⟨p, hp, h⟩
    refine ⟨fun i => algebraMap Poly (RatFunc ℚ) (p i), ?_, ?_⟩
    · exact fun hz => hp ((IsFractionRing.injective Poly (RatFunc ℚ)) (by simpa using hz))
    · have h' := congrArg seriesL h
      simpa only [map_zero, map_sum, map_mul, toL_polynomial, emb,
        Polynomial.coeToPowerSeries.ringHom_apply, dilate, expand] using h'

/-- The signed-minor operator attains order twelve, which is least over both coefficient rings. -/
theorem ding_q5_a_five :
    IsLeast (homogeneousMahlerOrders aFiveSeries) 12 ∧
    aFiveOperator (Fin.last 12) ≠ 0 ∧
    (∑ i : Fin 13, (aFiveOperator i : PowerSeries ℚ) * dilate i.val aFiveSeries) = 0 ∧
    IsLeast (rationalOrders aFiveSeries) 12 := by
  have h : IsLeast (homogeneousMahlerOrders aFiveSeries) 12 := by
    refine ⟨⟨aFiveOperator, operator_spec⟩, ?_⟩
    intro k hk
    by_contra! hn
    exact exclude_lower k hn hk
  refine ⟨h, operator_spec.1, operator_spec.2, ?_⟩
  exact ⟨(rational_order_iff _ _).2 h.1, fun _ hk => h.2 ((rational_order_iff _ _).1 hk)⟩

end D5.S1.Recurrence.DingDualIndicator.AFive
