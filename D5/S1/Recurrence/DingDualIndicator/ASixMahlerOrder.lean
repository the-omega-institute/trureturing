/- GID: D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder
   generality: I
   mirror-B: D5/B/S1/Recurrence/DingDualIndicator/ASixMahlerOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.RingTheory.PowerSeries.Expand]
   utility: none
   digest: Ding’s original modulus-six indicator series has least homogeneous 2-Mahler order twenty-one. -/

import D5.S1.Recurrence.DingDualIndicator.ASixRelations
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.Integer

/-! The modulus-six minimal-equation clause of Ding, arXiv:2612.17056v2, Question 5. -/

open scoped BigOperators Matrix
open Matrix

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace D5.S1.Recurrence.DingDualIndicator.ASix

open D5.S1.Recurrence.DingDualIndicator

private abbrev Series := PowerSeries ℚ
private abbrev Poly := Polynomial ℚ

/-! ## Common-dilation observations -/

private def output {R : Type*} [CommRing R] (i : Fin 24) : R := fullOutput i

private def observation {R : Type*} [CommRing R] (x : R) :
    (s : ℕ) → Matrix (Fin (s+1)) (Fin 24) R
  | 0 => of fun _ => output
  | s+1 => of <| Fin.snoc (fun i => observation x s i ᵥ* transition (x^(2^s))) output

private theorem map_observation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) :
    (observation x s).map f = observation (f x) s := by
  induction s with
  | zero =>
    funext i j
    exact map_natCast f _
  | succ s ih =>
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Matrix.map_apply, observation, Matrix.of_apply, Fin.snoc_last]
      exact map_natCast f _
    · simp only [Matrix.map_apply, observation, Matrix.of_apply, Fin.snoc_castSucc]
      rw [RingHom.map_vecMul, map_transition, map_pow]
      exact congrArg (fun A : Matrix (Fin (s+1)) (Fin 24) S => (A k ᵥ* _) j) ih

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

private theorem dilate_output (s : ℕ) :
    dilate s aSixSeries = output ⬝ᵥ (dilate s ∘ W) := by
  conv_lhs => rw [series_output]
  change (dilate s).toRingHom (_ ⬝ᵥ _) = _
  rw [RingHom.map_dotProduct]
  simp only [Function.comp_def, map_natCast]
  rfl

private theorem observation_series (s : ℕ) (i : Fin (s+1)) :
    dilate i.val aSixSeries =
      observation (PowerSeries.X : Series) s i ⬝ᵥ (dilate s ∘ W) := by
  induction s with
  | zero =>
    have hi : i.val = 0 := by have := i.isLt; omega
    rw [hi]
    exact dilate_output 0
  | succ s ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have hrow : observation (PowerSeries.X : Series) (s+1) (Fin.last (s+1)) =
          output := by
        funext j
        simp only [observation, Matrix.of_apply, Fin.snoc_last]
      rw [hrow, Fin.val_last]
      exact dilate_output (s+1)
    · have hrow : observation (PowerSeries.X : Series) (s+1) k.castSucc =
          observation PowerSeries.X s k ᵥ* transition (PowerSeries.X^(2^s)) := by
        funext j
        simp only [observation, Matrix.of_apply, Fin.snoc_castSucc]
      rw [Fin.val_castSucc, ih k, hrow]
      conv_lhs => rw [dilate_W s]
      rw [dotProduct_mulVec]

private theorem scalar_relation (s : ℕ) (p : Fin (s+1) → Poly) :
    (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aSixSeries) =
      (emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s)) ⬝ᵥ (dilate s ∘ W) := by
  have hp : emb ∘ (p ᵥ* observation (Polynomial.X : Poly) s) =
      (emb ∘ p) ᵥ* observation (PowerSeries.X : Series) s := by
    funext i
    change emb ((p ᵥ* _) i) = _
    rw [RingHom.map_vecMul, map_observation]
    rw [show emb Polynomial.X = PowerSeries.X from Polynomial.coe_X]
  rw [hp, ← dotProduct_mulVec]
  congr 1
  exact funext (observation_series s)

private irreducible_def stacked {R : Type*} [CommRing R] (x : R) (s : ℕ) :
    Matrix (Fin (3+(s+1))) (Fin 24) R :=
  of <| Fin.append (selectors (x^(2^s)) : Fin 3 → Fin 24 → R)
    (observation x s : Fin (s+1) → Fin 24 → R)

private theorem stacked_left {R : Type*} [CommRing R] (x : R) (s : ℕ)
    (i : Fin 3) (j : Fin 24) :
    stacked x s (Fin.castAdd (s+1) i) j = selectors (x^(2^s)) i j := by
  rw [stacked_def, of_apply]
  exact congrFun (Fin.append_left (selectors (x^(2^s)) : Fin 3 → Fin 24 → R)
    (observation x s : Fin (s+1) → Fin 24 → R) i) j

private theorem stacked_right {R : Type*} [CommRing R] (x : R) (s : ℕ)
    (i : Fin (s+1)) (j : Fin 24) :
    stacked x s (Fin.natAdd 3 i) j = observation x s i j := by
  rw [stacked_def, of_apply]
  exact congrFun (Fin.append_right (selectors (x^(2^s)) : Fin 3 → Fin 24 → R)
    (observation x s : Fin (s+1) → Fin 24 → R) i) j

private theorem map_stacked {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) : (stacked x s).map f = stacked (f x) s := by
  funext i j
  refine Fin.addCases (m := 3) (n := s+1) (fun k => ?_) (fun k => ?_) i
  · rw [map_apply, stacked_left, stacked_left, ← map_pow]
    exact congrFun (congrFun (map_selectors f (x^(2^s))) k) j
  · rw [map_apply, stacked_right, stacked_right]
    exact congrFun (congrFun (map_observation f x s) k) j

private theorem stacked_mul {R : Type*} [CommRing R] (x : R) (s : ℕ)
    (f : Fin 3 → R) (p : Fin (s+1) → R) :
    Fin.append f p ᵥ* stacked x s =
      (f ᵥ* selectors (x^(2^s))) + p ᵥ* observation x s := by
  funext j
  simp only [vecMul, dotProduct, Pi.add_apply]
  rw [Fin.sum_univ_add]
  simp only [stacked_left, stacked_right, Fin.append_left, Fin.append_right]

private theorem independent_observations (s : ℕ) (nrows : 3+(s+1) = 24)
    (relations : ∀ p : Fin 24 → Poly,
      (emb ∘ p) ⬝ᵥ (dilate s ∘ W) = 0 →
      ∃ f : Fin 3 → Poly, p = f ᵥ* selectors (Polynomial.X^(2^s) : Poly))
    (hdet : ((stacked (Polynomial.X : Poly) s).submatrix (Fin.cast nrows.symm) id).det ≠ 0)
    (p : Fin (s+1) → Poly) (hp : (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aSixSeries) = 0) :
    p = 0 := by
  rw [scalar_relation] at hp
  obtain ⟨f, hf⟩ := relations _ hp
  have h : Fin.append (-f) p ᵥ* stacked (Polynomial.X : Poly) s = 0 := by
    rw [stacked_mul, neg_vecMul, ← hf, neg_add_cancel]
  let e : Fin (3+(s+1)) ≃ Fin 24 := finCongr nrows
  have hmap : (Fin.append (-f) p ∘ e.symm) ᵥ*
      (stacked (Polynomial.X : Poly) s).submatrix (Fin.cast nrows.symm) id = 0 := by
    funext j
    rw [Pi.zero_apply]
    change (∑ i : Fin 24, Fin.append (-f) p (e.symm i) *
      stacked (Polynomial.X : Poly) s (e.symm i) j) = 0
    let term (i : Fin (3+(s+1))) := Fin.append (-f) p i *
      stacked (Polynomial.X : Poly) s i j
    exact (e.symm.sum_comp term).trans (congrFun h j)
  have hzero := vecMul_eq_zero_of_det_ne_zero hdet hmap
  funext i
  have hi := congrFun hzero (e (Fin.natAdd 3 i))
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.append_right, Pi.zero_apply] at hi
  exact hi

private theorem no_smaller_order
    (independent : ∀ p : Fin 21 → Poly,
      (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aSixSeries) = 0 → p = 0)
    (k : ℕ) (hk : k < 21) (h : HasHomogeneousMahlerOrder aSixSeries k) : False := by
  obtain ⟨p, hlast, hp⟩ := h
  let q : Fin 21 → Poly := fun i => if hi : i.val < k+1 then p ⟨i.val, hi⟩ else 0
  have hq : (emb ∘ q) ⬝ᵥ (fun i => dilate i.val aSixSeries) = 0 := by
    let e : Fin (k+1) ↪ Fin 21 := Fin.castLEEmb (by omega)
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      have hle (i : Fin (k+1)) : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      simpa [q, e, emb, hle] using hp
    · intro i _ hi
      have hlt : ¬ i.val < k+1 := by
        intro h
        exact hi (Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      change emb (q i) * _ = 0
      rw [show q i = 0 from dite_eq_right hlt, map_zero, zero_mul]
  apply hlast
  have hzero := congrFun (independent q hq) (⟨k, hk⟩ : Fin 21)
  simpa [q, Fin.last] using hzero

/-! ## The attaining cofactor operator -/

private theorem observation_relation_of_annihilation (s : ℕ)
    (a : Fin (3+(s+1)) → Poly) (ha : a ᵥ* stacked (Polynomial.X : Poly) s = 0) :
    (emb ∘ (fun i => a (Fin.natAdd 3 i))) ⬝ᵥ (fun i => dilate i.val aSixSeries) = 0 := by
  let f : Fin 3 → Poly := fun j => a (Fin.castAdd (s+1) j)
  have hsplit : a = Fin.append f ((fun i => a (Fin.natAdd 3 i))) := by
    funext i
    refine Fin.addCases (m := 3) (n := s+1) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
      exact rfl
  have h := ha
  rw [hsplit, stacked_mul] at h
  have hvec : (fun i => a (Fin.natAdd 3 i)) ᵥ* observation (Polynomial.X : Poly) s =
      -(f ᵥ* selectors (Polynomial.X^(2^s) : Poly)) := by
    funext j
    have hj := congrFun h j
    rw [Pi.add_apply, Pi.zero_apply] at hj
    rw [Pi.neg_apply]
    exact eq_neg_of_add_eq_zero_right hj
  rw [scalar_relation, hvec]
  have hmap : emb ∘ (-(f ᵥ* selectors (Polynomial.X^(2^s) : Poly))) =
      -(emb ∘ f) ᵥ* selectors (PowerSeries.X^(2^s) : Series) := by
    funext j
    change emb (-((f ᵥ* _) j)) = _
    rw [map_neg, RingHom.map_vecMul, map_selectors, map_pow, neg_vecMul]
    rw [show emb Polynomial.X = PowerSeries.X from Polynomial.coe_X]
    rfl
  rw [hmap, ← dotProduct_mulVec]
  change (-(emb ∘ f)) ⬝ᵥ
      (selectors ((PowerSeries.X : Series)^(2^s)) *ᵥ
        (expand (2^s) (pow_ne_zero _ (by decide)) ∘ W)) = 0
  rw [selector_dilate, dotProduct_zero]

/-! ## Integral models and reductions at x = 2 -/

private abbrev F := ZMod 101

private def squareIter (x : F) : ℕ → F
  | 0 => x
  | s+1 => let y := squareIter x s; y*y

private theorem squareIter_eq (x : F) (s : ℕ) : squareIter x s = x^(2^s) := by
  induction s with
  | zero => simp [squareIter]
  | succ s ih => rw [squareIter, ih, ← pow_two, ← pow_mul, pow_succ]

private def observationRows (x : F) : (s : ℕ) → Array (Array F)
  | 0 => Array.ofFn (n := 1) fun _ => Array.ofFn output
  | s+1 =>
    let prev := observationRows x s
    let step := transition (squareIter x s)
    Array.ofFn (Fin.snoc (fun i : Fin (s+1) => Array.ofFn <|
      (fun j : Fin 24 => (prev.getD i.val #[]).getD j.val 0) ᵥ* step)
      (Array.ofFn output))

private def observationFromRows (x : F) (s : ℕ) : Matrix (Fin (s+1)) (Fin 24) F :=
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
    · have h (c : Fin (s+1)) : (fun j : Fin 24 =>
          ((observationRows x s).getD c.val #[]).getD j.val 0) = observation x s c :=
        congrFun ih c
      simp [observationFromRows, observationRows, observation, Array.getD, ← h, squareIter_eq]

private def evaluatedRows (x : F) (s : ℕ) : Array (Array F) :=
  (Array.ofFn (n := 3) fun i => Array.ofFn (selectors (squareIter x s) i)) ++ observationRows x s

private def squareFromRows (rows : Array (Array F)) : Matrix (Fin 24) (Fin 24) F :=
  of fun i j => ((rows.getD i.val #[]).getD j.val 0)

private theorem evaluatedRows_entry (x : F) (s : ℕ) (i : Fin (3+(s+1))) (j : Fin 24) :
    ((evaluatedRows x s).getD i.val #[]).getD j.val 0 = stacked x s i j := by
  refine Fin.addCases (m := 3) (n := s+1) (fun k => ?_) (fun k => ?_) i
  · rw [stacked_left]
    have hk : k.val < 3 + (observationRows x s).size :=
      k.isLt.trans_le (Nat.le_add_right _ _)
    simp [evaluatedRows, Array.getD, Array.getElem_append_left, k.isLt, hk, squareIter_eq]
  · rw [stacked_right, ← observationFromRows_eq]
    simp [evaluatedRows, observationFromRows, Array.getD, Array.getElem_append_right]

private theorem eval_stack_det {s : ℕ} (rows : Fin 24 → Fin (3+(s+1))) (v : F)
    (hv : ((stacked (2 : F) s).submatrix rows id).det = v) (hne : v ≠ 0) :
    ((stacked (Polynomial.X : Poly) s).submatrix rows id).det ≠ 0 := by
  let q := Polynomial.mapRingHom (Int.castRingHom ℚ)
  let e := Polynomial.eval₂RingHom (Int.castRingHom F) 2
  let Z := (stacked (Polynomial.X : Polynomial ℤ) s).submatrix rows id
  have hQ : Z.map q = (stacked (Polynomial.X : Poly) s).submatrix rows id := by
    change ((stacked (Polynomial.X : Polynomial ℤ) s).map q).submatrix rows id = _
    rw [map_stacked]
    simp [q]
  have hF : Z.map e = (stacked (2 : F) s).submatrix rows id := by
    change ((stacked (Polynomial.X : Polynomial ℤ) s).map e).submatrix rows id = _
    rw [map_stacked]
    simp [e]
  intro h
  have hz : q Z.det = 0 := by
    rw [RingHom.map_det]
    change (Z.map q).det = 0
    rw [hQ, h]
  have hZ : Z.det = 0 :=
    (Polynomial.map_injective _ Int.cast_injective).eq_iff.mp (hz.trans (map_zero q).symm)
  have he : e Z.det = v := by
    rw [RingHom.map_det]
    change (Z.map e).det = v
    rw [hF, hv]
  rw [hZ, map_zero] at he
  exact hne he.symm

private def level_twenty_rows : Array (Array F) := #[  #[0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 20, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 20, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 1, 0, 0, 0, 0],
  #[47, 56, 9, 75, 54, 35, 37, 77, 83, 27, 72, 74, 89, 0, 65, 27, 51, 44, 45, 45, 7, 59, 27, 50],
  #[30, 79, 64, 80, 25, 73, 47, 67, 91, 27, 20, 87, 80, 80, 65, 18, 45, 88, 23, 22, 22, 68, 77, 10],
  #[12, 40, 16, 76, 78, 10, 50, 56, 67, 75, 45, 54, 75, 14, 13, 36, 58, 41, 57, 86, 95, 10, 7, 46],
  #[68, 10, 74, 87, 62, 0, 22, 14, 94, 44, 97, 54, 72, 43, 94, 76, 70, 12, 50, 85, 59, 38, 2, 32],
  #[1, 52, 53, 35, 69, 57, 42, 46, 8, 75, 86, 69, 18, 22, 56, 83, 12, 83, 19, 46, 93, 14, 4, 4],
  #[55, 98, 97, 88, 75, 79, 77, 56, 88, 76, 45, 7, 26, 87, 48, 91, 21, 12, 32, 75, 96, 72, 98, 16],
  #[26, 41, 95, 68, 53, 38, 27, 98, 98, 46, 74, 30, 32, 4, 55, 93, 0, 26, 27, 87, 64, 69, 90, 79],
  #[25, 82, 82, 79, 9, 20, 76, 50, 79, 23, 14, 14, 95, 31, 47, 89, 71, 59, 10, 12, 85, 32, 87, 24],
  #[62, 98, 70, 8, 30, 10, 45, 25, 86, 44, 15, 36, 98, 33, 52, 12, 27, 26, 4, 74, 16, 40, 38, 61],
  #[43, 6, 4, 89, 31, 8, 78, 94, 85, 36, 9, 17, 30, 31, 7, 7, 61, 72, 89, 8, 79, 64, 18, 87],
  #[85, 18, 58, 13, 44, 62, 8, 47, 13, 63, 82, 9, 95, 83, 36, 69, 12, 73, 71, 50, 0, 49, 91, 83],
  #[39, 32, 11, 98, 46, 40, 64, 48, 64, 71, 0, 60, 1, 95, 20, 32, 6, 50, 23, 62, 96, 42, 25, 81],
  #[28, 92, 47, 3, 42, 52, 11, 35, 96, 34, 62, 38, 28, 6, 27, 8, 34, 16, 20, 27, 52, 19, 73, 61],
  #[57, 20, 46, 79, 65, 7, 77, 2, 81, 48, 9, 62, 5, 98, 84, 77, 53, 3, 42, 30, 27, 30, 28, 43],
  #[18, 68, 18, 16, 72, 16, 54, 32, 74, 9, 96, 6, 22, 15, 0, 92, 57, 57, 33, 73, 38, 43, 61, 9],
  #[67, 72, 67, 72, 67, 65, 21, 11, 46, 59, 90, 88, 47, 66, 7, 49, 66, 93, 83, 17, 13, 6, 6, 29],
  #[36, 7, 36, 7, 36, 7, 36, 61, 36, 96, 49, 89, 28, 7, 36, 100, 32, 30, 43, 43, 7, 26, 55, 83],
  #[0, 21, 0, 21, 0, 21, 0, 21, 0, 8, 0, 36, 30, 21, 0, 21, 0, 37, 16, 21, 0, 21, 0, 61],
  #[97, 0, 97, 0, 97, 0, 97, 0, 97, 0, 97, 68, 97, 0, 97, 0, 97, 0, 97, 0, 97, 0, 97, 94],
  #[92, 93, 92, 93, 92, 93, 92, 93, 92, 93, 92, 93, 92, 93, 92, 93, 92, 93, 92, 93, 92, 93, 92, 84],
  #[0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem level_twenty_rows_eq :
    (evaluatedRows (2 : F) 20).extract 0 24 = level_twenty_rows := by
  decide +kernel

set_option cbv.maxSteps 16000000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem level_twenty_value :
    ((stacked (2 : F) 20).submatrix (Fin.cast rfl) id).det = 58 := by
  have h : (stacked (2 : F) 20).submatrix (Fin.cast rfl) id =
      squareFromRows level_twenty_rows := by
    funext i j
    rw [submatrix_apply, ← evaluatedRows_entry]
    have he := congrArg (fun a : Array (Array F) => (a.getD i.val #[]).getD j.val 0) level_twenty_rows_eq
    simpa [squareFromRows, Array.getD, i.isLt] using he
  rw [h, det_small]
  cbv

private def top_minor_rows : Array (Array F) := #[  #[0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0],
  #[93, 19, 67, 72, 50, 91, 80, 64, 27, 69, 63, 75, 19, 87, 21, 64, 77, 100, 37, 14, 65, 17, 47, 70],
  #[51, 40, 94, 35, 76, 10, 19, 91, 73, 20, 3, 44, 66, 27, 74, 84, 95, 21, 58, 1, 79, 9, 92, 14],
  #[63, 61, 69, 83, 15, 24, 30, 6, 84, 30, 87, 45, 5, 91, 74, 89, 21, 58, 59, 5, 67, 95, 18, 24],
  #[17, 50, 99, 71, 9, 55, 1, 35, 5, 25, 36, 50, 40, 62, 18, 85, 11, 67, 99, 2, 75, 72, 67, 65],
  #[42, 74, 90, 63, 98, 77, 52, 16, 4, 58, 58, 25, 74, 84, 60, 91, 50, 11, 33, 75, 85, 53, 4, 46],
  #[27, 21, 13, 32, 3, 17, 21, 18, 27, 69, 37, 77, 80, 26, 35, 35, 81, 96, 95, 31, 26, 65, 100, 83],
  #[30, 8, 60, 86, 59, 28, 49, 78, 32, 9, 45, 71, 30, 70, 10, 12, 46, 65, 27, 43, 40, 39, 88, 50],
  #[83, 64, 62, 82, 31, 95, 22, 75, 46, 12, 94, 88, 6, 21, 50, 79, 56, 0, 89, 50, 20, 41, 52, 74],
  #[9, 98, 3, 1, 62, 18, 41, 21, 43, 35, 8, 59, 62, 74, 45, 35, 6, 72, 99, 63, 44, 18, 48, 45],
  #[67, 0, 33, 72, 25, 10, 61, 6, 63, 89, 27, 88, 82, 9, 38, 99, 44, 1, 77, 56, 30, 74, 88, 41],
  #[56, 0, 39, 26, 52, 90, 41, 78, 78, 76, 8, 32, 14, 91, 22, 12, 83, 40, 77, 94, 39, 2, 29, 96],
  #[88, 9, 95, 22, 87, 80, 37, 37, 48, 69, 42, 39, 7, 10, 78, 22, 5, 26, 12, 77, 80, 51, 90, 73],
  #[37, 23, 90, 44, 58, 54, 74, 37, 30, 36, 81, 30, 39, 7, 70, 43, 26, 81, 20, 75, 60, 5, 51, 45],
  #[5, 47, 58, 43, 73, 89, 32, 32, 35, 28, 42, 14, 95, 35, 24, 5, 99, 53, 57, 99, 37, 6, 99, 40],
  #[76, 41, 69, 73, 57, 54, 14, 83, 45, 11, 36, 7, 40, 2, 59, 56, 34, 97, 46, 75, 79, 32, 59, 53],
  #[14, 12, 14, 79, 76, 38, 8, 78, 12, 47, 44, 64, 93, 78, 72, 57, 54, 30, 34, 71, 21, 62, 63, 81],
  #[85, 4, 85, 4, 85, 82, 32, 64, 35, 78, 77, 100, 93, 80, 42, 65, 22, 81, 19, 87, 9, 49, 36, 96],
  #[85, 5, 85, 5, 85, 5, 85, 93, 85, 50, 14, 13, 93, 5, 85, 37, 0, 8, 94, 89, 51, 63, 42, 45],
  #[76, 97, 76, 97, 76, 97, 76, 97, 76, 64, 76, 35, 35, 97, 76, 97, 76, 50, 29, 97, 76, 97, 76, 71],
  #[28, 42, 28, 42, 28, 42, 28, 42, 28, 42, 28, 20, 28, 42, 28, 42, 28, 42, 28, 42, 28, 42, 28, 57],
  #[81, 82, 81, 82, 81, 82, 81, 82, 81, 82, 81, 82, 81, 82, 81, 82, 81, 82, 81, 82, 81, 82, 81, 62]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem top_minor_rows_eq :
    (evaluatedRows (2 : F) 21).extract 0 24 = top_minor_rows := by
  decide +kernel

set_option cbv.maxSteps 16000000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem top_minor_value :
    ((stacked (2 : F) 21).submatrix (Fin.cast rfl ∘ Fin.castSucc) id).det = 28 := by
  have h : (stacked (2 : F) 21).submatrix (Fin.cast rfl ∘ Fin.castSucc) id =
      squareFromRows top_minor_rows := by
    funext i j
    rw [submatrix_apply, ← evaluatedRows_entry]
    have he := congrArg (fun a : Array (Array F) => (a.getD i.val #[]).getD j.val 0) top_minor_rows_eq
    simpa [squareFromRows, Array.getD, i.isLt] using he
  rw [h, det_small]
  cbv

private noncomputable abbrev laurent : Series →+* LaurentSeries ℚ := HahnSeries.ofPowerSeries ℤ ℚ

/-- Laurent expansion at zero of rational functions. -/
noncomputable def rationalLaurent : RatFunc ℚ →+* LaurentSeries ℚ :=
  IsFractionRing.lift (g := laurent.comp emb) ((HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)).comp (Polynomial.coe_injective ℚ))

private theorem rationalLaurent_polynomial (p : Poly) :
    rationalLaurent (algebraMap Poly (RatFunc ℚ) p) = laurent (emb p) :=
  IsFractionRing.lift_algebraMap _ _

/-- Homogeneous order over rational functions with Laurent expansion at zero. -/
def HasRationalMahlerOrder (f : Series) (k : ℕ) : Prop :=
  ∃ p : Fin (k+1) → RatFunc ℚ, p (Fin.last k) ≠ 0 ∧
    ∑ i, rationalLaurent (p i) * laurent (dilate i.val f) = 0

private theorem rational_order_iff (f : Series) (k : ℕ) :
    HasRationalMahlerOrder f k ↔ HasHomogeneousMahlerOrder f k := by
  constructor
  · rintro ⟨p, hlast, hp⟩
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors Poly) p
    choose q hq using hb
    have hcast (i : Fin (k+1)) :
        laurent (emb (q i)) = laurent (emb (b : Poly)) * rationalLaurent (p i) := by
      have h := congrArg rationalLaurent (hq i)
      simpa only [Algebra.smul_def, map_mul, rationalLaurent_polynomial] using h
    refine ⟨q, ?_, ?_⟩
    · intro he
      have hz := hcast (Fin.last k)
      rw [he, map_zero, map_zero] at hz
      have hn : laurent (emb (b : Poly)) ≠ 0 := by
        intro hz
        have hinj : Function.Injective (laurent.comp emb) :=
          HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective ℚ)
        apply (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
        apply hinj
        change laurent (emb (b : Poly)) = laurent (emb 0)
        rw [hz, map_zero, map_zero]
      have hpne : rationalLaurent (p (Fin.last k)) ≠ 0 := by
        simpa only [map_zero] using rationalLaurent.injective.ne hlast
      exact (mul_ne_zero hn hpne) hz.symm
    · apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ))
      rw [map_sum, map_zero]
      simp only [map_mul, ← Polynomial.coeToPowerSeries.ringHom_apply, hcast, mul_assoc]
      rw [← Finset.mul_sum]
      change laurent (emb (b : Poly)) * _ = 0
      rw [hp, mul_zero]
  · rintro ⟨p, hlast, hp⟩
    refine ⟨fun i => algebraMap Poly (RatFunc ℚ) (p i), ?_, ?_⟩
    · simpa only [map_zero] using (RatFunc.algebraMap_injective ℚ).ne hlast
    · have h := congrArg laurent hp
      simpa only [map_sum, map_zero, map_mul, rationalLaurent_polynomial,
        Polynomial.coeToPowerSeries.ringHom_apply] using h


/-- Any homogeneous equation in either coefficient convention has order at least 21. -/
theorem order_lower_bound (k : ℕ)
    (hk : HasHomogeneousMahlerOrder aSixSeries k ∨ HasRationalMahlerOrder aSixSeries k) :
    21 ≤ k := by
  have hpoly := hk.elim id (rational_order_iff _ k).mp
  by_contra! h
  apply no_smaller_order _ k h hpoly
  exact independent_observations 20 rfl
    (polynomial_relations (2^20) (pow_ne_zero _ (by decide)))
    (eval_stack_det _ 58 level_twenty_value (by decide))

/-- The order-21 observation cofactors attain the lower bound when a signed-minor
row with its nonzero last coefficient is supplied. -/
theorem order_of_annihilating_row (a : Fin (3+(21+1)) → Poly)
    (ha : a ᵥ* stacked (Polynomial.X : Poly) 21 = 0)
    (htop : a (Fin.last 24) ≠ 0) :
    IsLeast (homogeneousMahlerOrders aSixSeries) 21 ∧
    IsLeast {k | HasRationalMahlerOrder aSixSeries k} 21 ∧
    (∑ i : Fin 22, (a (Fin.natAdd 3 i) : Series) * dilate i.val aSixSeries) = 0 := by
  have hop : (∑ i : Fin 22, (a (Fin.natAdd 3 i) : Series) * dilate i.val aSixSeries) = 0 :=
    observation_relation_of_annihilation 21 a ha
  have hmem : HasHomogeneousMahlerOrder aSixSeries 21 :=
    ⟨(fun i => a (Fin.natAdd 3 i)), htop, hop⟩
  exact ⟨⟨hmem, fun k hk => order_lower_bound k (Or.inl hk)⟩,
    ⟨(rational_order_iff _ _).mpr hmem, fun k hk => order_lower_bound k (Or.inr hk)⟩, hop⟩

end D5.S1.Recurrence.DingDualIndicator.ASix
