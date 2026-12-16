/- GID: D5/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingOriginalIndicator/ASevenMahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.LaurentSeries]
   utility: none
   digest: Ding’s original modulus-seven series has least homogeneous 2-Mahler order sixteen. -/

import D5.S1.Recurrence.DingOriginalIndicator.ASevenCoordinates
import D5.S1.Recurrence.DingDualIndicator.AFiveMahlerOrder

/-! Ding, arXiv:2612.17056v2, §13, Question 5 at modulus seven. -/

open scoped BigOperators Matrix LaurentSeries
open Matrix

namespace D5.S1.Recurrence.DingOriginalIndicator.ASeven

open DingDualIndicator
open AFive (rationalOrders rational_order_iff)
open AFour (signedMinors signedMinors_mul det_ne_zero_of_evaluation)

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ
private abbrev F := ZMod 101

-- Store each entry at a level before computing the next level.
private def observationRows {R : Type*} [CommRing R] (x : R) :
    (s : ℕ) → Vector (Vector R 16) (s + 1)
  | 0 => Vector.ofFn fun _ => Vector.ofFn output
  | s+1 =>
    let prev := observationRows x s
    let step := transition (x^(2^s))
    let prevRow (i : Fin (s+1)) (j : Fin 16) := prev[i.val][j.val]
    Vector.ofFn (Fin.snoc (fun i => Vector.ofFn (prevRow i ᵥ* step))
      (Vector.ofFn output))

/-- Observation rows at common dilation \(2^s\), ordered by increasing dilation. -/
irreducible_def observation {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    Matrix (Fin (s + 1)) (Fin 16) R :=
  of fun i j => (observationRows x s)[i.val][j.val]

private theorem observation_last {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    observation x s (Fin.last s) = output := by
  rw [observation_def]
  cases s <;> funext j <;>
    simp only [observationRows, of_apply, Vector.getElem_ofFn, Fin.eta, Fin.snoc_last]

private theorem observation_prefix {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    (observation x (s + 1)).submatrix Fin.castSucc id =
      observation x s * transition (x^(2^s)) := by
  rw [observation_def x (s + 1), observation_def x s]
  funext i j
  simp only [observationRows, Matrix.submatrix_apply, id_eq, of_apply,
    Vector.getElem_ofFn, Fin.eta, Fin.snoc_castSucc, Matrix.mul_apply, vecMul, dotProduct]

private theorem output_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f ∘ (output : Fin 16 → R) = output := by
  funext i
  fin_cases i <;> simp [output]

private theorem map_observation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) : (observation x s).map f = observation (f x) s := by
  induction s with
  | zero =>
    funext i j
    have e : i = Fin.last 0 := by
      apply Fin.ext
      have hi := i.isLt
      simp at hi ⊢
    simp only [e, Matrix.map_apply, observation_last]
    exact congrFun (output_map f) j
  | succ s ih =>
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Matrix.map_apply, observation_last]
      exact congrFun (output_map f) j
    · have h₁ := congrFun (congrFun (observation_prefix x s) k) j
      have h₂ := congrFun (congrFun (observation_prefix (f x) s) k) j
      change observation x (s + 1) k.castSucc j = _ at h₁
      change observation (f x) (s + 1) k.castSucc j = _ at h₂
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
    dilate s aSevenSeries = output ⬝ᵥ (dilate s ∘ coordinates) := by
  change (dilate s).toRingHom aSevenSeries = _
  rw [series_output, RingHom.map_dotProduct, output_map]
  rfl

private theorem observation_series (s : ℕ) (i : Fin (s + 1)) :
    dilate i.val aSevenSeries =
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
    (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aSevenSeries) =
      (emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s)) ⬝ᵥ (dilate s ∘ coordinates) := by
  rw [show (fun i : Fin (s + 1) => dilate i.val aSevenSeries) =
    observation (PowerSeries.X : Series) s *ᵥ (dilate s ∘ coordinates) from
      funext (observation_series s), dotProduct_mulVec]
  congr 1
  funext i
  symm
  change emb ((p ᵥ* observation (Polynomial.X : Poly) s) i) = _
  rw [RingHom.map_vecMul, map_observation]
  simp [emb]

private def observationAtTwoRows : Vector (Vector F 16) 16 :=
  #v[#v[72,73,79,27,38,75,58,98,57,71,86,50,69,72,81,47],
     #v[49,90,17,48,77,51,54,71,13,74,94,85,88,41,16,70],
     #v[76,40,0,17,8,22,26,75,90,58,48,83,17,55,46,19],
     #v[13,79,45,20,58,98,87,15,53,93,14,42,3,79,32,22],
     #v[15,31,2,54,49,42,23,31,52,67,12,71,82,35,28,28],
     #v[85,35,35,19,55,69,92,71,16,50,52,39,44,96,90,11],
     #v[97,41,32,12,31,78,38,6,46,87,76,82,38,75,53,48],
     #v[69,16,96,59,56,85,46,61,21,78,55,96,6,44,78,67],
     #v[74,25,5,38,88,26,61,17,48,63,26,76,47,40,83,23],
     #v[0,42,18,43,21,1,58,10,45,59,27,59,92,93,5,3],
     #v[2,32,2,6,12,39,30,72,65,19,88,0,80,81,52,76],
     #v[41,28,41,28,41,77,6,34,36,78,20,93,83,60,39,62],
     #v[71,47,71,47,71,47,71,71,95,47,71,38,71,99,11,23],
     #v[49,27,49,27,49,27,49,27,49,27,49,27,49,7,49,99],
     #v[31,32,31,32,31,32,31,32,31,32,31,32,31,32,31,63],
     #v[0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]]

/-- The coefficient of each dilation is the signed maximal minor deleting that row. -/
noncomputable def aSevenOperator : Fin 17 → Polynomial ℚ :=
  signedMinors (observation (Polynomial.X : Poly) 16)

private theorem last_minor {R : Type*} [CommRing R] (x : R) :
    signedMinors (observation x 16) (Fin.last 16) =
      (observation x 15).det * (transition (x^(2^15))).det := by
  rw [signedMinors, Fin.succAbove_last, observation_prefix, Matrix.det_mul]
  rw [Fin.val_last, (show Even (16 : ℕ) by decide).neg_one_pow, one_mul]

set_option maxRecDepth 4000 in
set_option cbv.maxSteps 4000000 in
set_option maxHeartbeats 6000000 in
-- Evaluate the observation and digit matrices over the finite field.
private theorem observation_and_transition_det_ne_zero :
    (observation (Polynomial.X : Poly) 15).det ≠ 0 ∧
      (transition ((Polynomial.X : Poly)^(2^15))).det ≠ 0 := by
  have observationDet : (observation (2 : F) 15).det = 23 := by
    -- Check all fifteen matrix multiplications before evaluating the determinant.
    have rowsEq : observationRows (2 : F) 15 = observationAtTwoRows := by decide +kernel
    rw [observation_def, rowsEq, det_small]
    cbv
  constructor
  · refine det_ne_zero_of_evaluation _ (observation (2 : ℤ) 15) (observation (2 : F) 15) 2 ?_ ?_ ?_
    · rw [map_observation, map_observation, Polynomial.coe_evalRingHom, Polynomial.eval_X,
        map_ofNat]
    · rw [map_observation, map_ofNat]
    · rw [observationDet]
      decide
  · have transitionDet : (transition ((2 : F)^(2^15))).det = 81 := by
      rw [show (2 : F)^(2^15) = 52 by decide +kernel, det_small]
      cbv
    have lastMinor : signedMinors (observation (2 : F) 16) (Fin.last 16) = 45 := by
      rw [last_minor, observationDet, transitionDet]
      decide +kernel
    refine det_ne_zero_of_evaluation _ (transition ((2 : ℤ)^(2^15)))
      (transition ((2 : F)^(2^15))) 2 ?_ ?_ ?_
    · rw [map_transition, map_transition, map_pow, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, map_ofNat]
    · rw [map_transition, map_pow, map_ofNat]
    · intro h
      rw [last_minor, h, mul_zero] at lastMinor
      exact (by decide : (0 : F) ≠ 45) lastMinor

set_option maxRecDepth 16000 in
private theorem operator_spec :
    aSevenOperator (Fin.last 16) ≠ 0 ∧
      (∑ i : Fin 17, (aSevenOperator i : PowerSeries ℚ) * dilate i.val aSevenSeries) = 0 := by
  constructor
  · rw [aSevenOperator, last_minor]
    exact mul_ne_zero observation_and_transition_det_ne_zero.1
      observation_and_transition_det_ne_zero.2
  · have h : (emb ∘ aSevenOperator) ⬝ᵥ (fun i => dilate i.val aSevenSeries) = 0 := by
      rw [scalar_relation, aSevenOperator, signedMinors_mul]
      simp [dotProduct, emb]
    simpa only [dotProduct, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] using h

private theorem independent_observations (p : Fin 16 → Poly)
    (hp : (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aSevenSeries) = 0) : p = 0 := by
  rw [scalar_relation] at hp
  let q := p ᵥ* observation (Polynomial.X : Poly) 15
  have hs (r : Fin (2^15)) : sectionPoly r ∘ q = 0 :=
    independent_coordinates _ (section_relation (by decide) r q coordinates hp)
  apply vecMul_eq_zero_of_det_ne_zero observation_and_transition_det_ne_zero.1
  funext i
  exact eq_zero_of_sections (by decide) _ (fun r => congrFun (hs r) i)

private theorem exclude_lower (k : ℕ) (hk : k < 16)
    (h : HasHomogeneousMahlerOrder aSevenSeries k) : False := by
  obtain ⟨p, hnz, hp⟩ := h
  let e : Fin (k+1) ↪ Fin 16 := Fin.castLEEmb (by omega)
  let q : Fin 16 → Poly := Function.extend e p 0
  have hq : (emb ∘ q) ⬝ᵥ (fun i => dilate i.val aSevenSeries) = 0 := by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      have he (i : Fin (k+1)) : (e i).val = i.val := rfl
      simpa only [Function.comp_apply, q, e.injective.extend_apply, he, emb,
        Polynomial.coeToPowerSeries.ringHom_apply, dilate, expand]
        using hp
    · intro i _ hi
      have hq_i : q i = 0 :=
        Function.extend_apply' p (0 : Fin 16 → Poly) i (by simpa using hi)
      simp [Function.comp_apply, hq_i]
  have he := congrFun (independent_observations q hq) (e (Fin.last k))
  exact hnz ((e.injective.extend_apply p 0 (Fin.last k)).symm.trans he)

/-- The signed-minor operator attains order sixteen, which is least over both coefficient rings. -/
theorem ding_q5_a_seven :
    IsLeast (homogeneousMahlerOrders aSevenSeries) 16 ∧
    aSevenOperator (Fin.last 16) ≠ 0 ∧
    (∑ i : Fin 17, (aSevenOperator i : PowerSeries ℚ) * dilate i.val aSevenSeries) = 0 ∧
    IsLeast (rationalOrders aSevenSeries) 16 := by
  have h : IsLeast (homogeneousMahlerOrders aSevenSeries) 16 := by
    refine ⟨⟨aSevenOperator, operator_spec⟩, ?_⟩
    intro k hk
    by_contra! hn
    exact exclude_lower k hn hk
  refine ⟨h, operator_spec.1, operator_spec.2, ?_⟩
  exact ⟨(rational_order_iff _ _).2 h.1, fun _ hk => h.2 ((rational_order_iff _ _).1 hk)⟩

end D5.S1.Recurrence.DingOriginalIndicator.ASeven
