/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.split_five_claim; result=D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.split_five_refutation; claim=D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BadNumeratorHeight.split_five_claim
   digest: Removing ramified and inert factors from the retention numerator preserves exact Klein64 matrix-entry height at payload two. -/

import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false

def BadFactors (b : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ b → p = 2 ∨ p % 4 = 3

private theorem inert_dvd_both (p : ℕ) (pr : p.Prime) (mod4 : p % 4 = 3)
    (x y : ℤ) (h : (p : ℤ) ∣ x^2 + y^2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  let : Fact p.Prime := ⟨pr⟩
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have eq : (x : ZMod p)^2 = -(y : ZMod p)^2 := by
    simpa only [Int.cast_add, Int.cast_pow, add_eq_zero_iff_eq_neg] using z
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  · by_contra hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hn eq mod4
  · by_contra hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hn eq mod4

private theorem two_dvd_both (x y : ℤ) (h : (2 : ℤ)^2 ∣ x^2+y^2) : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y := by
  obtain ⟨w,e⟩ := h
  have mod4 := congrArg (· % (4:ℤ)) e
  rw [Int.add_emod, Int.sq_emod_four, Int.sq_emod_four] at mod4
  norm_num at mod4
  omega

private theorem bad_factors_divide_each (b : ℕ) (hb : 0 < b) (bad : BadFactors b) (x y : ℤ)
    (h : (b : ℤ)^2 ∣ x^2+y^2) : (b : ℤ) ∣ x ∧ (b : ℤ) ∣ y := by
  induction b using Nat.strong_induction_on generalizing x y with
  | h b ih =>
    by_cases one : b = 1
    · simp [one]
    obtain ⟨p,pr,hpb⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨c,eq⟩ := hpb
    have prov : (p : ℤ) ∣ b := by exact_mod_cast (show p ∣ b from ⟨c,eq⟩)
    have hp2 : (p : ℤ)^2 ∣ x^2+y^2 := (pow_dvd_pow_of_dvd prov 2).trans h
    have tentp : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
      rcases bad p pr ⟨c,eq⟩ with two | inert
      · subst p
        exact two_dvd_both x y hp2
      · exact inert_dvd_both p pr inert x y ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hp2)
    have hc : 0 < c := by
      by_contra! zero
      have : c = 0 := by omega
      simp [eq,this] at hb
    have smaller : c < b := by
      rw [eq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right pr.one_lt hc
    obtain ⟨⟨u,hx⟩,⟨v,hy⟩⟩ := tentp
    obtain ⟨w,hw⟩ := h
    have cancel : u^2+v^2 = (c:ℤ)^2*w := by
      have e : (p:ℤ)^2*(u^2+v^2) = (p:ℤ)^2*((c:ℤ)^2*w) := by
        rw [hx,hy,eq] at hw
        push_cast at hw
        linear_combination hw
      have nzp : (p : ℤ) ≠ 0 := by exact_mod_cast pr.ne_zero
      have nz : (p:ℤ)^2 ≠ 0 := pow_ne_zero _ nzp
      exact mul_left_cancel₀ nz e
    have cbad : BadFactors c := fun r hr dr =>
      bad r hr (eq ▸ dvd_mul_of_dvd_right dr p)
    obtain ⟨⟨d,hu⟩,⟨e,hv⟩⟩ := ih c smaller hc cbad u v ⟨w,cancel⟩
    refine ⟨⟨d,?_⟩,⟨e,?_⟩⟩
    · rw [hx,hu,eq]
      push_cast
      ring
    · rw [hy,hv,eq]
      push_cast
      ring

theorem integral_of_integral_square (u : ℚ) (k : ℤ) (square : u ^ 2 = k) :
    ∃ c : ℤ, u = c := by
  have den := congrArg Rat.den square
  rw [Rat.den_pow, Rat.den_intCast] at den
  have one : u.den = 1 := by
    have hp := u.den_pos
    nlinarith
  exact ⟨u.num, (Rat.coe_int_num_of_den_eq_one one).symm⟩

def IntegralEntries (H : ℕ) (X Z : ℚ) : Prop :=
  ∃ s t k : ℤ, (H:ℚ)*(1+Z)/8 = s ∧ (H:ℚ)*(1-Z)/8 = t ∧ (H:ℚ)*X/8 = k

theorem exact_clearing_invariance {b a q H : ℕ} (hb : 0 < b) (cop : b.Coprime q)
    (bad : BadFactors b) {X Z w : ℚ}
    (square_deficit : (q*X)^2 + (a*w)^2 = (a:ℚ)^2*(1-Z^2)) :
    IntegralEntries H X Z ↔ IntegralEntries H ((b:ℚ)*X) Z := by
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
    obtain ⟨j,ej⟩ := integral_of_integral_square c _ complement_eq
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
theorem cross_entry (Z X : ℚ) : output X Z (false, 0) (true, 0) = X / 8 := by
  simp [output, sheet]
  ring

private theorem clears_iff_integral_entries (H : ℕ) (X Z : ℚ) :
    clears H (output X Z) ↔ IntegralEntries H X Z := by
  have first : ∀ i : Index, i.1 = false →
      (H:ℚ)*output X Z i i = (H:ℚ)*(1+Z)/8 := by
    rintro ⟨flag,tag⟩ rfl
    simp [output,sheet]
    ring
  have second : ∀ i : Index, i.1 = true →
      (H:ℚ)*output X Z i i = (H:ℚ)*(1-Z)/8 := by
    rintro ⟨flag,tag⟩ rfl
    simp [output,sheet]
    ring
  have cross : ∀ i j : Index, i.1 ≠ j.1 → i.2 = j.2 →
      (H:ℚ)*output X Z i j = (H:ℚ)*X/8 := by
    intro i j cross same
    simp [output,sheet,cross,same]
    ring
  constructor
  · intro h
    obtain ⟨s,hs⟩ := h (false,0) (false,0)
    obtain ⟨t,ht⟩ := h (true,0) (true,0)
    obtain ⟨k,hk⟩ := h (false,0) (true,0)
    rw [first _ rfl] at hs
    rw [second _ rfl] at ht
    rw [cross_entry] at hk
    have hk' : (H:ℚ)*X/8 = k := by linear_combination hk
    exact ⟨s,t,k,hs,ht,hk'⟩
  · rintro ⟨s,t,k,hs,ht,hk⟩ ⟨i,a⟩ ⟨j,b⟩
    by_cases eq : a = b
    · subst b
      cases i <;> cases j
      · exact ⟨s, (first _ rfl).trans hs⟩
      · exact ⟨k, (cross (false, a) (true, a) (show false ≠ true by decide) rfl).trans hk⟩
      · exact ⟨k, (cross (true, a) (false, a) (show true ≠ false by decide) rfl).trans hk⟩
      · exact ⟨t, (second _ rfl).trans ht⟩
    · exact ⟨0, by simp [output,eq]⟩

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
      exact_clearing_invariance hb cop bad hdet]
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
theorem numerator_height_equivalence {b a q H : ℕ} (hb : 0 < b) (ha : 0 < a) (hq : 0 < q)
    (cop : b.Coprime q) (bad : BadFactors b) (strict : Bool) :
    ∃ e : {u : ℚ × ℚ // PayloadTwoAtHeight strict ((a:ℚ)/q) H u.1 u.2} ≃
      {u : ℚ × ℚ // PayloadTwoAtHeight strict ((((b*a : ℕ):ℚ))/q) H u.1 u.2},
      (∀ u, (e u).1 = ((b:ℚ)*u.1.1,u.1.2)) ∧
      (∀ v, (e.symm v).1 = (v.1.1/(b:ℚ),v.1.2)) ∧
      (∀ u, u.1.1 = 0 → (e u).1 = u.1) ∧
      (∀ u, ∃ j : ℤ, (H:ℚ)*u.1.1/8 = j ∧ (H:ℚ)*(e u).1.1/8 = (b:ℚ)*j) := by
  refine ⟨heightEquivalence hb ha hq cop bad strict, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro u hz
    change ((b:ℚ)*u.1.1,u.1.2) = u.1
    exact Prod.ext (by simp [hz]) rfl
  · intro u
    obtain ⟨_,_,j,_,_,hj⟩ := (clears_iff_integral_entries _ _ _).1 u.2.2.2.1.2
    refine ⟨j,hj,?_⟩
    change (H:ℚ)*((b:ℚ)*u.1.1)/8 = (b:ℚ)*j
    linear_combination (b:ℚ)*hj

/-- A split factor can strictly decrease exact height in the open ellipse. -/
theorem split_five_lowers_height :
    PayloadTwoAtHeight true (1/6) 80 (1/10) 0 ∧
      PayloadTwoAtHeight true (5/6) 16 (1/2) 0 ∧ (5:ℚ)*(1/10)=1/2 := by
  have witness : ∀ D : ℕ, ∃ a b c : ℤ, 1*a+0*b+(D:ℤ)*c=1 :=
    fun _ => ⟨1,0,0,by ring⟩
  have before := (exact_height 10 (by decide) 1 0 (witness 10)).1
  have after := (exact_height 2 (by decide) 1 0 (witness 2)).1
  refine ⟨⟨(least_even_payload_two _ _ _).2 ⟨4/5, by norm_num [deficit]⟩, ?_, ?_⟩,
    ⟨(least_even_payload_two _ _ _).2 ⟨4/5, by norm_num [deficit]⟩, ?_, ?_⟩, by norm_num⟩
  · intro _
    norm_num [deficit]
  · simpa [HasExactHeight,height] using before
  · intro _
    norm_num [deficit]
  · simpa [HasExactHeight,height] using after

/-- The factor five would preserve every height in the open ellipse. -/
def split_five_claim : Prop :=
  ∀ (m X Z : ℚ) (H : ℕ), 0 < m → 5*m ≤ 1 →
    PayloadTwoAtHeight true m H X Z → PayloadTwoAtHeight true (5*m) H (5*X) Z

/-- The exact height decreases from eighty to sixteen for the source's example. -/
theorem split_five_refutation : ¬ split_five_claim := by
  intro preserves
  obtain ⟨before, after, scale⟩ := split_five_lowers_height
  have predicted := preserves (1/6) (1/10) 0 80 (by norm_num) (by norm_num) before
  rw [show (5 : ℚ)*(1/6) = 5/6 by norm_num, scale] at predicted
  have impossible : (80 : ℕ) ≤ 16 := predicted.2.2.2 after.2.2.1
  omega

end D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight
