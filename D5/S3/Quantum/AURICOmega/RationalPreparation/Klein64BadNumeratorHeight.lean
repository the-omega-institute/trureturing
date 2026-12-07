/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Removing ramified and inert factors from the retention numerator preserves exact Klein64 matrix-entry height at payload two. -/

import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceNumerator
import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false

def BadFactors (b : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ b → p = 2 ∨ p % 4 = 3

open D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceNumerator
  (square_dvd_iff_root neg_one_square_reduced_iff)
open D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceResolution
  (output_offDiagonal scaled_coherence_integral)
open D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
  (IntegralEntries clears_iff_integral_entries)

private theorem badFactors_positive {b : ℕ} (bad : BadFactors b) : 0 < b := by
  by_contra! h
  have hb : b = 0 := Nat.eq_zero_of_le_zero h
  subst b
  have impossible := bad 5 (by decide) (dvd_zero 5)
  omega

private theorem first_divides {b : ℕ} (hb : 0 < b) (bad : BadFactors b) (x y : ℤ)
    (h : (b : ℤ)^2 ∣ x^2+y^2) : (b : ℤ) ∣ x := by
  by_cases hx : x.natAbs = 0
  · simp [Int.natAbs_eq_zero.mp hx]
  · have root := (square_dvd_iff_root (p := b) (q := 1) (k := x.natAbs) hb
      (Nat.coprime_one_right b)).mp ⟨y, by
        simpa only [Nat.cast_one, mul_one, Int.natCast_natAbs, sq_abs] using h⟩
    have full := (neg_one_square_reduced_iff hb).mp root
    have natDiv : b ∣ x.natAbs := (Nat.factorization_le_iff_dvd hb.ne' hx).mp (by
      rw [Finsupp.le_def]
      intro p
      by_cases pp : p.Prime
      · by_cases dp : p ∣ b
        · have excluded : p % 4 ≠ 1 := by
            rcases bad p pp dp with h2 | h3
            · omega
            · omega
          exact (pp.pow_dvd_iff_le_factorization hx).mp (full p pp excluded)
        · have ez : b.factorization p = 0 := (Nat.factorization_eq_zero_iff b p).mpr (Or.inr (Or.inl dp))
          simp [ez]
      · simp [Nat.factorization_eq_zero_of_not_prime b pp])
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr natDiv)

private theorem bad_factors_divide_each (b : ℕ) (hb : 0 < b) (bad : BadFactors b) (x y : ℤ)
    (h : (b : ℤ)^2 ∣ x^2+y^2) : (b : ℤ) ∣ x ∧ (b : ℤ) ∣ y :=
  ⟨first_divides hb bad x y h, first_divides hb bad y x (by simpa only [add_comm] using h)⟩

theorem exact_clearing_invariance {b a q H : ℕ} (cop : b.Coprime q)
    (bad : BadFactors b) {X Z w : ℚ}
    (square_deficit : (q*X)^2 + (a*w)^2 = (a:ℚ)^2*(1-Z^2)) :
    IntegralEntries H X Z ↔ IntegralEntries H ((b:ℚ)*X) Z := by
  have hb := badFactors_positive bad
  constructor
  · rintro ⟨s,t,k,hs,ht,hk⟩
    refine ⟨s,t,(b:ℤ)*k,hs,ht,?_⟩
    push_cast
    rw [← hk]
    ring
  · rintro ⟨s,t,k,hs,ht,hk⟩
    let c : ℚ := (b*a*H/8)*w
    have complement_eq : c^2 = (((b:ℤ)*a)^2*s*t-(k*q)^2 : ℤ) := by
      push_cast
      rw [← hs, ← ht, ← hk]
      unfold c
      linear_combination (((b:ℚ)*H/8)^2) * square_deficit
    have completion_square : IsSquare ((((b : ℤ) * a) ^ 2 * s * t - (k * q) ^ 2 : ℤ) : ℚ) :=
      ⟨c, by simpa [pow_two] using complement_eq.symm⟩
    obtain ⟨root, hroot⟩ := Rat.isSquare_intCast_iff.mp completion_square
    have cast_root :
        ((((b : ℤ) * a) ^ 2 * s * t - (k * q) ^ 2 : ℤ) : ℚ) = (root : ℚ) ^ 2 := by
      exact_mod_cast (show ((b : ℤ) * a) ^ 2 * s * t - (k * q) ^ 2 = root ^ 2 by
        simpa [pow_two] using hroot)
    obtain ⟨j, ej⟩ : ∃ j : ℤ, c = (j : ℚ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (complement_eq.trans cast_root) with heq | heq
      · exact ⟨root, heq⟩
      · exact ⟨-root, by simpa only [Int.cast_neg] using heq⟩
    have integral_det : (k*q)^2+j^2 = ((b:ℤ)*a)^2*s*t := by
      rw [ej] at complement_eq
      exact_mod_cast (show ((k:ℚ)*q)^2+(j:ℚ)^2 = ((b:ℚ)*a)^2*s*t by
        push_cast at complement_eq
        linarith)
    have divsum : (b:ℤ)^2 ∣ (k*q)^2+j^2 := by
      use (a:ℤ)^2*s*t
      rw [integral_det]
      ring
    have intDiv := (bad_factors_divide_each b hb bad (k*q) j divsum).1
    have natDiv : b ∣ (k*q : ℤ).natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr intDiv)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at natDiv
    have cancels : b ∣ k.natAbs := cop.dvd_of_dvd_mul_right natDiv
    obtain ⟨v,hv⟩ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr cancels)
    refine ⟨s,t,v,hs,ht,?_⟩
    have qb : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [hv] at hk
    push_cast at hk
    apply mul_left_cancel₀ qb
    linear_combination hk

open D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity (Index output sheet)
open D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight (clears height exact_height)
open D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
  (PurePreparable deficit pure_image_classification)

/-- The real cross-sheet entry with coinciding tags. -/
theorem cross_entry (Z X : ℚ) : output X Z (false, 0) (true, 0) = X / 8 :=
  output_offDiagonal X Z 0

/-- All positive even payload dimensions supporting a rational Gram preparation. -/
def EvenPreparations (m X Z : ℚ) : Set ℕ :=
  {k | 0 < k ∧ Even k ∧ PurePreparable k (X/m) Z}

private theorem least_even_payload_two (m X Z : ℚ) :
    IsLeast (EvenPreparations m X Z) 2 ↔ ∃ w : ℚ, deficit (X/m) Z = w^2 := by
  rw [← pure_image_classification.2.2.1]
  constructor
  · exact fun h => h.1.2.2
  · intro h
    refine ⟨⟨by decide,by decide,h⟩,?_⟩
    rintro k ⟨kp,he,_⟩
    obtain ⟨l,eq⟩ := he
    omega

/-- The least positive integer clearing every actual output matrix entry. -/
def HasExactHeight (H : ℕ) (X Z : ℚ) : Prop :=
  IsLeast {D : ℕ | 0<D ∧ clears D (output X Z)} H

/-- Payload-two outputs at fixed exact height in the open or closed ellipse. -/
def PayloadTwoAtHeight (strict : Bool) (m : ℚ) (H : ℕ) (X Z : ℚ) : Prop :=
  IsLeast (EvenPreparations m X Z) 2 ∧ (strict = true → 0 < deficit (X/m) Z) ∧ HasExactHeight H X Z

private theorem numerator_height_invariance {b a q H : ℕ} (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (cop : b.Coprime q) (bad : BadFactors b) (strict : Bool) (X Z : ℚ) :
    PayloadTwoAtHeight strict ((a:ℚ)/q) H X Z ↔
      PayloadTwoAtHeight strict ((((b*a : ℕ):ℚ))/q) H ((b:ℚ)*X) Z := by
  have br : (b:ℚ)≠0 := by positivity
  have ar : (a:ℚ)≠0 := by positivity
  have qr : (q:ℚ)≠0 := by positivity
  have same : (b:ℚ)*X/(((b*a:ℕ):ℚ)/q)=X/((a:ℚ)/q) := by
    push_cast
    field_simp
  have prep : EvenPreparations (((b*a:ℕ):ℚ)/q) ((b:ℚ)*X) Z=EvenPreparations ((a:ℚ)/q) X Z := by
    unfold EvenPreparations
    rw [same]
  unfold PayloadTwoAtHeight
  rw [prep, same]
  refine and_congr_right (fun least => and_congr_right (fun _ => ?_))
  obtain ⟨w,hsq⟩ := (least_even_payload_two _ _ _).mp least
  have hdet : (q*X)^2 + (a*w)^2 = (a:ℚ)^2*(1-Z^2) := by
    unfold deficit at hsq
    have scaled : (X/((a:ℚ)/q)) * (a:ℚ) = X*q := by field_simp
    have square := congrArg (fun z : ℚ => z ^ 2) scaled
    simp only [mul_pow] at square
    linear_combination -(a:ℚ)^2 * hsq - square
  have hset : {D : ℕ | 0<D ∧ clears D (output X Z)} =
      {D : ℕ | 0<D ∧ clears D (output ((b:ℚ)*X) Z)} := by
    ext D
    change (0<D ∧ clears D (output X Z)) ↔ (0<D ∧ clears D (output ((b:ℚ)*X) Z))
    rw [clears_iff_integral_entries, clears_iff_integral_entries,
      exact_clearing_invariance cop bad hdet]
  unfold HasExactHeight
  rw [hset]

private def heightEquivalence {b a q H : ℕ} (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (cop : b.Coprime q) (bad : BadFactors b) (strict : Bool) :
    {u : ℚ × ℚ // PayloadTwoAtHeight strict ((a:ℚ)/q) H u.1 u.2} ≃
      {u : ℚ × ℚ // PayloadTwoAtHeight strict ((((b*a : ℕ):ℚ))/q) H u.1 u.2} where
  toFun x := ⟨((b:ℚ)*x.1.1,x.1.2), (numerator_height_invariance hb ha hq cop bad strict _ _).1 x.2⟩
  invFun y := ⟨(y.1.1/(b:ℚ),y.1.2), (numerator_height_invariance hb ha hq cop bad strict _ _).2 (by
    rw [mul_div_cancel₀ _ (by positivity : (b:ℚ)≠0)]
    exact y.2)⟩
  left_inv x := Subtype.ext (Prod.ext (mul_div_cancel_left₀ _ (by positivity : (b:ℚ)≠0)) rfl)
  right_inv y := Subtype.ext (Prod.ext (mul_div_cancel₀ _ (by positivity : (b:ℚ)≠0)) rfl)

/-- Removing the specified numerator factors preserves exact height, with a signed inverse. -/
theorem numerator_height_equivalence {b a q H : ℕ} (ha : 0 < a) (hq : 0 < q)
    (cop : b.Coprime q) (bad : BadFactors b) (strict : Bool) :
    ∃ e : {u : ℚ × ℚ // PayloadTwoAtHeight strict ((a:ℚ)/q) H u.1 u.2} ≃
      {u : ℚ × ℚ // PayloadTwoAtHeight strict ((((b*a : ℕ):ℚ))/q) H u.1 u.2},
      (∀ u, (e u).1 = ((b:ℚ)*u.1.1,u.1.2)) ∧
      (∀ v, (e.symm v).1 = (v.1.1/(b:ℚ),v.1.2)) ∧
      (∀ u, u.1.1 = 0 → (e u).1 = u.1) ∧
      (∀ u, ∃ j : ℤ,
        (H:ℚ) * output u.1.1 u.1.2 (false, 0) (true, 0) = j ∧
        (H:ℚ) * output (e u).1.1 (e u).1.2 (false, 0) (true, 0) = (b:ℚ)*j) := by
  have hb := badFactors_positive bad
  refine ⟨heightEquivalence hb ha hq cop bad strict, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro u hz
    change ((b:ℚ)*u.1.1,u.1.2) = u.1
    exact Prod.ext (by simp [hz]) rfl
  · intro u
    obtain ⟨j,hj⟩ := scaled_coherence_integral u.2.2.2.1.2
    refine ⟨j, ?_, ?_⟩
    · rw [cross_entry]
      linear_combination hj
    · rw [cross_entry]
      change (H:ℚ) * (((b:ℚ)*u.1.1)/8) = (b:ℚ)*j
      linear_combination (b:ℚ)*hj

end D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight
