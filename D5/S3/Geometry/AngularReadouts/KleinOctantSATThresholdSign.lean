/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATThresholdSign
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATThresholdSign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single rational edge weight tests the number of matchings avoiding that edge against an integer threshold when the current total is known. Both possible readout signs have an absolute gap greater than one half. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRootOracle

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATThresholdSign
set_option autoImplicit false

open KleinOctantSATOneEdgeCancellation KleinOctantSATMatrixReadout KleinOctantSATRootOracle
variable {q : ℕ}

def numerator (k : ℕ) := 2*k+1
def denominator (N k : ℕ) := 2*(N-k)-1
def testWeight (N k : ℕ) : ℚ := -(numerator k:ℚ)/(denominator N k:ℚ)

private theorem denominator_eq {N k : ℕ} (hk : k<N) :
    (denominator N k:ℚ)=2*(N:ℚ)-(2*(k:ℚ)+1) := by
  have h : denominator N k + (2*k+1)=2*N := by unfold denominator; omega
  have sum : (denominator N k:ℚ)+(2*k+1)=2*N := by exact_mod_cast h
  linarith

theorem parts_bound {N k : ℕ} (hk : k<N) : 0<numerator k ∧ numerator k<2*N ∧
    0<denominator N k ∧ denominator N k<2*N := by
  unfold numerator denominator
  omega

/-- At the half-integer threshold the numerator of the comparison has a whole
factor N, even if the number of matchings through the marked edge is zero. -/
theorem scaled (x : Query q) {N k : ℕ} (total : (matchings x.1).card=N) (hk : k<N) :
    value (marked x.1 x.2 (testWeight N k))*(denominator N k:ℚ)=
      (N:ℚ)*(2*((around x.1 x.2).card:ℚ)-(2*k+1)) := by
  have parts := counts x.1 x.2
  rw [total] at parts
  have sum : ((through x.1 x.2).card:ℚ)+(around x.1 x.2).card=N := by exact_mod_cast parts
  have pos : 0<(denominator N k:ℚ) := by exact_mod_cast (parts_bound hk).2.2.1
  rw [affine,testWeight,add_mul,mul_assoc,div_mul_cancel₀ _ pos.ne',denominator_eq hk]
  simp only [numerator,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linear_combination -(2*(k:ℚ)+1)*sum

/-- The strict sign is separated from zero by more than one half on either side. -/
theorem gap (x : Query q) {N k : ℕ} (total : (matchings x.1).card=N) (hk : k<N) :
    ((around x.1 x.2).card≤k → value (marked x.1 x.2 (testWeight N k)) < -(1/2:ℚ)) ∧
    (k<(around x.1 x.2).card → (1/2:ℚ) < value (marked x.1 x.2 (testWeight N k))) := by
  have h := scaled x total hk
  have low : 0<(denominator N k:ℚ) := by exact_mod_cast (parts_bound hk).2.2.1
  have hi : (denominator N k:ℚ)<2*(N:ℚ) := by exact_mod_cast (parts_bound hk).2.2.2
  have nn : 0≤(N:ℚ) := Nat.cast_nonneg _
  constructor
  · intro yes
    have le : ((around x.1 x.2).card:ℚ)≤k := by exact_mod_cast yes
    apply (mul_lt_mul_iff_left₀ low).mp
    rw [h]
    nlinarith [mul_nonneg nn (sub_nonneg.mpr le)]
  · intro no
    have le : (k:ℚ)+1≤(around x.1 x.2).card := by exact_mod_cast no
    apply (mul_lt_mul_iff_left₀ low).mp
    rw [h]
    nlinarith [mul_nonneg nn (sub_nonneg.mpr le)]

noncomputable def signBit (x : Query q) (t : ℚ) := decide (value (marked x.1 x.2 t)<0)

theorem sign_iff (x : Query q) {N k : ℕ} (total : (matchings x.1).card=N) (hk : k<N) :
    signBit x (testWeight N k)=true ↔ (around x.1 x.2).card≤k := by
  obtain ⟨left,right⟩ := gap x total hk
  simp only [signBit,decide_eq_true_eq]
  constructor
  · intro h
    by_contra! no
    linarith [right no]
  · intro yes
    linarith [left yes]

theorem weight_bits (x : Query q) {N k : ℕ} (total : (matchings x.1).card=N) (hk : k<N) :
    numerator k<2^(q*q+2) ∧ denominator N k<2^(q*q+2) := by
  have lim : N<2^(q*q+1) := total ▸ binary_bound (count_bound (matchings x.1))
  obtain ⟨_,p,_,d⟩ := parts_bound hk
  rw [show q*q+2=q*q+1+1 by omega,pow_succ]
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantSATThresholdSign
