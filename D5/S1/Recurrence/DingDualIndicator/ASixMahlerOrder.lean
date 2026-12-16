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
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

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
  of <| Fin.append (selectors (x^(2^s))) (observation x s)

private theorem map_stacked {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (s : ℕ) : (stacked x s).map f = stacked (f x) s := by
  rw [stacked_def, stacked_def]
  funext i j
  refine Fin.addCases (m := 3) (n := s+1) (fun k => ?_) (fun k => ?_) i
  · simp only [map_apply, of_apply, Fin.append_left]
    rw [← map_pow]
    exact congrFun (congrFun (map_selectors f (x^(2^s))) k) j
  · simp only [map_apply, of_apply, Fin.append_right]
    exact congrFun (congrFun (map_observation f x s) k) j

private theorem stacked_mul {R : Type*} [CommRing R] (x : R) (s : ℕ)
    (f : Fin 3 → R) (p : Fin (s+1) → R) :
    Fin.append f p ᵥ* stacked x s =
      (f ᵥ* selectors (x^(2^s))) + p ᵥ* observation x s := by
  funext j
  rw [stacked_def]
  simp only [vecMul, dotProduct, Pi.add_apply, Fin.sum_univ_add, of_apply,
    Fin.append_left, Fin.append_right]

private theorem independent_observations
    (relations : ∀ p : Fin 24 → Poly,
      (emb ∘ p) ⬝ᵥ (dilate 20 ∘ W) = 0 →
      ∃ f : Fin 3 → Poly, p = f ᵥ* selectors (Polynomial.X^(2^20) : Poly))
    (hdet : (stacked (Polynomial.X : Poly) 20).det ≠ 0)
    (p : Fin 21 → Poly) (hp : (emb ∘ p) ⬝ᵥ (fun i => dilate i.val aSixSeries) = 0) :
    p = 0 := by
  rw [scalar_relation] at hp
  obtain ⟨f, hf⟩ := relations _ hp
  have h : Fin.append (-f) p ᵥ* stacked (Polynomial.X : Poly) 20 = 0 := by
    rw [stacked_mul, neg_vecMul, ← hf, neg_add_cancel]
  have hzero := vecMul_eq_zero_of_det_ne_zero hdet h
  funext i
  simpa only [Fin.append_right, Pi.zero_apply] using congrFun hzero (Fin.natAdd 3 i)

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
      rw [q, dite_eq_right hlt, map_zero, zero_mul]
  apply hlast
  have hzero := congrFun (independent q hq) (⟨k, hk⟩ : Fin 21)
  simpa [q, Fin.last] using hzero

/-! ## The attaining cofactor operator -/

private noncomputable def padded : Matrix (Fin 25) (Fin 25) Poly :=
  of fun i => Fin.cons 0 (stacked (Polynomial.X : Poly) 21 i)

private noncomputable def cofactors : Fin 25 → Poly := padded.adjugate 0

/-- Cofactors on the observation rows, in increasing dilation order. -/
noncomputable def aSixOperator (i : Fin 22) : Poly := cofactors (Fin.natAdd 3 i)

private theorem cofactors_annihilate : cofactors ᵥ* stacked (Polynomial.X : Poly) 21 = 0 := by
  have hd : padded.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 (fun _ => rfl)
  have h := Matrix.adjugate_mul padded
  rw [hd, zero_smul] at h
  funext j
  have hj := congrFun (congrFun h 0) j.succ
  exact hj

private theorem operator_relation : (emb ∘ aSixOperator) ⬝ᵥ
    (fun i => dilate i.val aSixSeries) = 0 := by
  let f : Fin 3 → Poly := fun j => cofactors (Fin.castAdd 22 j)
  have hsplit : cofactors = Fin.append f aSixOperator := by
    funext i
    refine Fin.addCases (m := 3) (n := 22) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      rfl
  have h := cofactors_annihilate
  rw [hsplit, stacked_mul] at h
  have hvec : aSixOperator ᵥ* observation (Polynomial.X : Poly) 21 =
      -(f ᵥ* selectors (Polynomial.X^(2^21) : Poly)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h
  rw [scalar_relation, hvec]
  have hmap : emb ∘ (-(f ᵥ* selectors (Polynomial.X^(2^21) : Poly))) =
      -(emb ∘ f) ᵥ* selectors (PowerSeries.X^(2^21) : Series) := by
    funext j
    change emb (-((f ᵥ* _) j)) = _
    rw [map_neg, RingHom.map_vecMul, map_selectors, map_pow, neg_vecMul]
    rw [show emb Polynomial.X = PowerSeries.X from Polynomial.coe_X]
    rfl
  rw [hmap, ← dotProduct_mulVec]
  rw [selector_dilate]
  simp

private theorem operator_top :
    aSixOperator (Fin.last 21) =
      ((stacked (Polynomial.X : Poly) 21).submatrix Fin.castSucc id).det := by
  unfold aSixOperator cofactors
  have hlast : Fin.natAdd 3 (Fin.last 21) = Fin.last 24 := rfl
  rw [hlast, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.succAbove_zero]
  change (-1 : Poly)^24 * _ = _
  rw [show (-1 : Poly)^24 = 1 by exact Even.neg_one_pow (by decide), one_mul]
  rfl


/-- Homogeneous order over rational functions with Laurent expansion at zero. -/
def HasRationalMahlerOrder (f : Series) (k : ℕ) : Prop :=
  ∃ p : Fin (k+1) → RatFunc ℚ, p (Fin.last k) ≠ 0 ∧
    ∑ i, (p i : LaurentSeries ℚ) * (dilate i.val f : LaurentSeries ℚ) = 0

private theorem rational_order_iff (f : Series) (k : ℕ) :
    HasRationalMahlerOrder f k ↔ HasHomogeneousMahlerOrder f k := by
  constructor
  · rintro ⟨p, hlast, hp⟩
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors Poly) p
    choose q hq using hb
    let ι : Series →+* LaurentSeries ℚ := HahnSeries.ofPowerSeries ℤ ℚ
    have hcast (i : Fin (k+1)) :
        ι (emb (q i)) = ι (emb (b : Poly)) * (p i : LaurentSeries ℚ) := by
      have h := congrArg (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)) (hq i)
      change (((q i : RatFunc ℚ) : LaurentSeries ℚ)) =
        algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
          ((algebraMap Poly (RatFunc ℚ) (b : Poly)) * p i) at h
      rw [map_mul, ← RatFunc.coe_coe, ← RatFunc.coe_coe] at h
      exact h
    refine ⟨q, ?_, ?_⟩
    · intro he
      have hz := hcast (Fin.last k)
      rw [he, map_zero, map_zero] at hz
      have hn : ι (emb (b : Poly)) ≠ 0 :=
        (HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective ℚ)).ne
          (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
      have hpne := (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective.ne hlast
      exact (mul_ne_zero hn hpne) hz.symm
    · apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ))
      change ι _ = ι 0
      rw [map_sum, map_zero]
      simp only [map_mul, ← Polynomial.coeToPowerSeries.ringHom_apply, hcast, mul_assoc]
      rw [← Finset.mul_sum]
      change ι (emb (b : Poly)) * _ = 0
      rw [hp, mul_zero]
  · rintro ⟨p, hlast, hp⟩
    refine ⟨fun i => (p i : RatFunc ℚ), (RatFunc.algebraMap_injective _).ne hlast, ?_⟩
    have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) hp
    push_cast at h
    simpa only [← RatFunc.coe_coe] using h

end D5.S1.Recurrence.DingDualIndicator.ASix
