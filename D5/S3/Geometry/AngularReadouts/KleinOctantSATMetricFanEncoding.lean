/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricFanEncoding
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricFanEncoding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A uniform integer encoding of the six squared lengths of a fan cell uses a common denominator at most 4B⁴ and numerators at most 24B⁴(i+2)² when input numerators and denominators have magnitude at most B. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricLabelFan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricFanEncoding
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATCoordinateClearing KleinOctantSATMetricLabelFan

/-- Integer numerators on the common coordinate denominator s.
The last two tips have x-coordinates u/s and v/s. -/
def encode (s u v i : ℤ) : Lengths ℤ :=
  ![s^2, u^2+s^2+(i*s)^2, v^2+s^2+((i+1)*s)^2,
    (s-u)^2+s^2+(i*s)^2, (s-v)^2+s^2+((i+1)*s)^2, (u-v)^2+s^2]

theorem exact_lengths (w : ℕ → ℚ) (i : ℕ) (n d m f : ℤ)
    (hd : 0<d) (hf : 0<f) (a : w i=n/d) (b : w (i+1)=m/f) (k : Fin 6) :
    let s := 2*d*f
    squared (spokes w i) k=
      (encode s ((n+d)*f) ((m+f)*d) i k:ℚ)/(s:ℚ)^2 := by
  have nz : (d:ℚ)≠0 := by exact_mod_cast (ne_of_gt hd)
  have mz : (f:ℚ)≠0 := by exact_mod_cast (ne_of_gt hf)
  dsimp only
  fin_cases k <;>
    simp [encode,squared,spokes,axis,tip,pair,Fin.sum_univ_three,a,b] <;>
    field_simp
  all_goals ring

private theorem square_bound {x t : ℤ} (h : |x| ≤ t) : x^2 ≤ t^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2

theorem magnitude (i : ℕ) (n d m f B : ℤ) (hd : 0<d) (hf : 0<f)
    (nd : |n| ≤ B) (md : |m| ≤ B) (dd : d ≤ B) (fd : f ≤ B) (k : Fin 6) :
    let s := 2*d*f
    0<s^2 ∧ s^2 ≤ 4*B^4 ∧
      0 ≤ encode s ((n+d)*f) ((m+f)*d) i k ∧
      encode s ((n+d)*f) ((m+f)*d) i k ≤ 24*B^4*((i:ℤ)+2)^2 := by
  let s := 2*d*f
  let u := (n+d)*f
  let v := (m+f)*d
  let t := 2*B^2
  have hB : 0 ≤ B := by omega
  have nn : 0 ≤ s := by dsimp [s]; positivity
  have sn : 0<s := by dsimp [s]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have dB := mul_le_mul dd fd (le_of_lt hf) hB
  have sb : s ≤ t := by dsimp [s,t]; nlinarith
  have su : |s| ≤ t := (abs_of_nonneg nn).le.trans sb
  have coord (x y z : ℤ) (hx : |x| ≤ B) (hy : 0 ≤ y) (hz : 0 ≤ z) (by' : y ≤ B) (bz : z ≤ B) :
      |(x+y)*z| ≤ t := by
    rw [abs_mul,abs_of_nonneg hz]
    have hxy := (abs_add_le x y).trans (add_le_add hx ((abs_of_nonneg hy).le.trans by'))
    simpa [t,pow_two,add_mul,two_mul] using mul_le_mul hxy bz hz (by omega : 0 ≤ B+B)
  have hu := coord n d f nd hd.le hf.le dd fd
  have hv := coord m f d md hf.le hd.le fd dd
  have difference (x y : ℤ) (hx : |x| ≤ t) (hy : |y| ≤ t) : (x-y)^2 ≤ (2*t)^2 :=
    by
    apply square_bound
    have h := abs_add_le x (-y)
    rw [abs_neg] at h
    exact h.trans (by omega)
  have I : 0 ≤ (i:ℤ) := by positivity
  have big : (1:ℤ) ≤ (i:ℤ)+2 := by omega
  have bigsq := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) big 2
  have ib := pow_le_pow_left₀ I (by omega : (i:ℤ) ≤ (i:ℤ)+2) 2
  have jb := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ (i:ℤ)+1) (by omega : (i:ℤ)+1 ≤ (i:ℤ)+2) 2
  have ts := square_bound su
  have uu := square_bound hu
  have vv := square_bound hv
  let cap := t^2*((i:ℤ)+2)^2
  have small : t^2 ≤ cap := by simpa [cap] using mul_le_mul_of_nonneg_left bigsq (sq_nonneg t)
  have iz : ((i:ℤ)*s)^2 ≤ cap := by rw [mul_pow]; exact (mul_le_mul ib ts (sq_nonneg _) (sq_nonneg _)).trans_eq (mul_comm ..)
  have jz : (((i:ℤ)+1)*s)^2 ≤ cap := by rw [mul_pow]; exact (mul_le_mul jb ts (sq_nonneg _) (sq_nonneg _)).trans_eq (mul_comm ..)
  have cap_eq : 6*cap=24*B^4*((i:ℤ)+2)^2 := by dsimp [cap,t]; ring
  change 0<s^2 ∧ s^2 ≤ 4*B^4 ∧ 0 ≤ encode s u v i k ∧ encode s u v i k ≤ _
  refine ⟨by positivity,ts.trans_eq (by dsimp [t]; ring),?_,?_⟩
  · fin_cases k <;> simp [encode] <;> positivity
  · rw [←cap_eq]
    have du := difference s u su hu
    have dv := difference s v su hv
    have uv := difference u v hu hv
    change u^2 ≤ t^2 at uu
    change v^2 ≤ t^2 at vv
    fin_cases k <;> simp [encode] <;> nlinarith


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricFanEncoding
