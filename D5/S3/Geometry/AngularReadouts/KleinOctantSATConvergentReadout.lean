/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATConvergentReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATConvergentReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decode a bounded rational remainder by scanning Euclidean convergents. Certify coverage, soundness, and recovery for both signs of the exact scalar answer. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATConvergentCoverage
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBoundedRationalReadout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATConvergentReadout
open KleinOctantSATBoundedRationalReadout (scale)
open KleinOctantSATConvergentCoverage (fractions)
set_option autoImplicit false

private def good (D R : ℕ) (y v : ℚ) : Bool :=
  decide (v.den≤D ∧ |(v.den : ℚ)*y-(scale D R : ℚ)*v.num|≤R)

private def unsigned (D R : ℕ) (y : ℚ) : ℚ :=
  match (fractions (y/scale D R)).find? (good D R y) with
  | none => 0
  | some v => y-(scale D R : ℚ)*v

def decode (D R : ℕ) (y : ℚ) : ℚ :=
  if y<0 then -unsigned D R (-y) else unsigned D R y

private theorem numerator (v : ℚ) : (v.den : ℚ)*v=v.num := by
  rw [mul_comm]
  exact (eq_div_iff (by exact_mod_cast v.den_ne_zero)).mp v.num_div_den.symm

private theorem included {D R : ℕ} {y v : ℚ} (hy : 0≤y) (hv : good D R y v=true) :
    v∈fractions (y/scale D R) := by
  obtain ⟨hd,hz⟩ := of_decide_eq_true hv
  let M : ℚ := scale D R
  have hm : 0<M := by dsimp [M,scale]; positivity
  have hd' : 0<(v.den : ℚ) := by exact_mod_cast v.den_pos
  have e : |y/M-v| *(M*v.den)≤R := by
    rw [←abs_of_pos (mul_pos hm hd'),←abs_mul]
    convert hz using 2
    field_simp
    rw [←numerator v]
    ring
  have width : 2*(v.den : ℚ)*R<M := by
    have bound := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ).mpr hd) (Nat.cast_nonneg (α:=ℚ) R)
    dsimp [M,scale]; push_cast; linarith
  apply KleinOctantSATConvergentCoverage.accurate (div_nonneg hy hm.le)
  apply (lt_div_iff₀ (by positivity : 0<2*(v.den : ℚ)^2)).mpr
  apply (mul_lt_mul_iff_right₀ hm).mp
  have scaled := mul_le_mul_of_nonneg_left e (show 0≤2*(v.den : ℚ) by positivity)
  change M*(|y/M-v| *(2*(v.den : ℚ)^2))<M*1
  linarith

private theorem recover_unsigned {D R d : ℕ} {u z : ℤ} {y : ℚ} (hy0 : 0≤y)
    (hd : 0<d) (hdD : d≤D) (hz : z.natAbs≤R)
    (hy : (d : ℚ)*y=(scale D R : ℚ)*u+z) : unsigned D R y=(z : ℚ)/d := by
  let v := (u : ℚ)/d
  let M : ℚ := scale D R
  have hd' : 0<(d : ℚ) := by exact_mod_cast hd
  have hdv : v.den≤d := by
    have e : v=Rat.divInt u (d : ℤ) := by rw [Rat.divInt_eq_div]; rfl
    exact Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp (e ▸ Rat.den_dvd u d))
  have close : (d : ℚ)*(y-M*v)=z := by
    dsimp only [v,M]
    field_simp
    linear_combination hy
  have hvalid : good D R y v=true := by
    apply decide_eq_true
    refine ⟨hdv.trans hdD,?_⟩
    rw [←numerator v,show (v.den : ℚ)*y-(scale D R : ℚ)*(v.den*v)=(v.den : ℚ)*(y-M*v) by dsimp [M]; ring,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hbnd := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ).mpr hdv) (abs_nonneg (y-M*v))
    rw [←abs_of_pos hd',←abs_mul,close] at hbnd
    exact hbnd.trans (by exact_mod_cast (Int.natCast_natAbs z ▸ Nat.cast_le (α:=ℤ).mpr hz))
  unfold unsigned
  cases h : (fractions (y/scale D R)).find? (good D R y) with
  | none => exact (List.find?_eq_none.mp h v (included hy0 hvalid) hvalid).elim
  | some w =>
    have ok := List.find?_some h
    obtain ⟨hwD,hw⟩ := of_decide_eq_true ok
    obtain ⟨hvD,hv⟩ := of_decide_eq_true hvalid
    have det := KleinOctantSATBoundedRationalReadout.unique_fraction hvD hwD hv hw
    have eq : w=v := by
      rw [←Rat.num_div_den w,←Rat.num_div_den v]
      apply (div_eq_div_iff (by exact_mod_cast w.den_ne_zero) (by exact_mod_cast v.den_ne_zero)).mpr
      simpa [mul_comm] using (show (v.den : ℚ)*w.num=(w.den : ℚ)*v.num by exact_mod_cast det)
    rw [eq]
    apply (eq_div_iff hd'.ne').mpr
    simpa only [mul_comm] using close

theorem recover {D R d : ℕ} {u z : ℤ} {y : ℚ} (hd : 0<d) (hdD : d≤D) (hz : z.natAbs≤R)
    (hy : (d : ℚ)*y=(scale D R : ℚ)*u+z) : decode D R y=(z : ℚ)/d := by
  unfold decode
  split_ifs with h
  · have rev : (d : ℚ)*(-y)=(scale D R : ℚ)*(-u : ℤ)+(-z : ℤ) := by push_cast; linarith
    rw [recover_unsigned (neg_nonneg.mpr h.le) hd hdD (by simpa only [Int.natAbs_neg] using hz) rev]
    push_cast
    ring
  · exact recover_unsigned (le_of_not_gt h) hd hdD hz hy

end D5.S3.Geometry.AngularReadouts.KleinOctantSATConvergentReadout
