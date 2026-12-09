/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube
   mirror-E: none(waiver:fixed-hyperideal-axial-collar)
   anchors: []
   utility: none
   digest: The actual near-ideal truncated tetrahedron has six pairwise separated radius collars, with all nonincident walls clear and the exact Fermi metric. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.AxialDoubleTube

/-- Squared negative norm of the axial projection of a nonincident
unit polar normal, in the physical edge Gram matrix with off-diagonal -h. -/
noncomputable def projection (h u v : ℝ) : ℝ :=
  (u^2+2*h*u*v+v^2)/(h^2-1)

/-- Solving the two actual Gram equations fixes the normal, rather than
assuming independent light-cone parameters. -/
theorem physical_projection (h u v a b : ℝ)
    (hh : 1<h) (ha : a-h*b = -u) (hb : b-h*a = -v) :
    -(a^2-2*h*a*b+b^2) = projection h u v := by
  have hpos : 0 < h^2-1 := by nlinarith [sq_nonneg (h-1)]
  unfold projection
  apply (eq_div_iff hpos.ne').2
  rw [show u = -(a-h*b) by linarith, show v= -(b-h*a) by linarith]
  ring

/-- The radius parameter csch(ℓ) clears both nonincident caps. -/
theorem strict_polar_margin (h u v : ℝ) (hh : 1<h) (hu : 1≤u) (hv : 1≤v) :
    1/(h^2-1) < projection h u v := by
  have hpos : 0 < h^2-1 := by nlinarith [sq_nonneg (h-1)]
  unfold projection
  apply (div_lt_div_iff_of_pos_right hpos).2
  have hm : 1 ≤ u*v := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  have hh' : 0 ≤ h := by linarith
  have x := mul_nonneg hh' (sub_nonneg.mpr hm)
  nlinarith [sq_nonneg (u-1),sq_nonneg (v-1)]

/-- A nonincident cap is strictly clear for the entire transverse disk,
uniformly in the positive null-coordinate axial parameter. -/
theorem whole_disk_clear
    (U V P Q y z v w c s : ℝ)
    (hu : 0<U) (hv : 0<V) (hp : 0<P) (hq : 0<Q) (huv : U*V=1)
    (hn : y^2+z^2=1+P*Q) (hw : v^2+w^2≤1)
    (hc : 0<c) (_hs : 0≤s) (hcs : c^2-s^2=1) (hr : s^2<P*Q) :
    -c*(P*V+Q*U)/2 + s*(y*v+z*w) < 0 := by
  have hax : 0 < P*V+Q*U := add_pos (mul_pos hp hv) (mul_pos hq hu)
  have hprod : (P*V)*(Q*U)=P*Q := by calc
    _ = (P*Q)*(U*V) := by ring
    _ = _ := by rw [huv,mul_one]
  have haxs : 4*(P*Q) ≤ (P*V+Q*U)^2 := by nlinarith [sq_nonneg (P*V-Q*U)]
  have hpq : 0 < P*Q := mul_pos hp hq
  have hys : (y*v+z*w)^2 ≤ 1+P*Q := by
    have hh := mul_nonneg (show 0≤1+P*Q by linarith) (sub_nonneg.mpr hw)
    rw [← hn] at hh
    nlinarith [sq_nonneg (y*w-z*v)]
  have ha' := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr haxs)
  have hb' := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hys)
  have hid : c^2*(P*Q)-s^2*(1+P*Q) = P*Q-s^2 := by
    calc
      _ = (c^2-s^2)*(P*Q)-s^2 := by ring
      _ = _ := by rw [hcs,one_mul]
  have hgap : (2*s*(y*v+z*w))^2 < (c*(P*V+Q*U))^2 := by
    nlinarith only [ha',hb',hid,hr]
  have hpos : 0<c*(P*V+Q*U) := mul_pos hc hax
  have hout : 2*s*(y*v+z*w) < c*(P*V+Q*U) := by
    by_contra! hf
    have hh := mul_nonneg (sub_nonneg.mpr hf) (show 0≤2*s*(y*v+z*w)+c*(P*V+Q*U) by linarith)
    nlinarith only [hh,hgap]
  linarith

/-- Lower bound for every pair of axial points on edges meeting the same
perpendicular cap. K is the cap-endpoint cosh distance. -/
theorem common_cap_keeps_distance (K c d s t : ℝ) (hK : 1≤K)
    (hc : 1≤c) (hd : 1≤d) (hs : c^2-s^2=1) (ht : d^2-t^2=1) :
    K ≤ K*c*d-s*t := by
  have hx : 1≤c*d := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd)]
  have hident : (c*d-1)^2-(s*t)^2=(c-d)^2 := by
    have hcc : c^2=s^2+1 := by linarith
    have hdd : d^2=t^2+1 := by linarith
    calc
      _ = c^2*d^2 - 2*c*d+1-s^2*t^2 := by ring
      _ = c^2 + d^2 - 2*c*d := by rw [hcc,hdd]; ring
      _ = (c-d)^2 := by ring
  have hxy : s*t≤c*d-1 := by
    by_contra! hbad
    have hm := mul_pos (sub_pos.mpr hbad) (show 0<s*t+(c*d-1) by linarith)
    nlinarith [sq_nonneg (c-d)]
  have hmul := mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hx)
  nlinarith only [hmul,hxy]

/-- Positive axial coefficients give a sharp estimate in terms of
the sum of coordinates on the hyperideal vertex basis. -/
theorem opposite_axis_sum (h a b : ℝ) (hh : 1<h) (hn : a^2-2*h*a*b+b^2 = -1) :
    2 ≤ (h-1)*(a+b)^2 := by
  have hx := mul_nonneg (show 0≤h+1 by linarith) (sq_nonneg (a-b))
  nlinarith only [hx,hn]

/-- The numerator of the common-cap lower bound exceeds the radius-sum
numerator with these canonical edge-dependent radii. -/
theorem incident_threshold (h k l : ℝ) (hl : 1<l) : h*k+1<h*k+l := by linarith

/-- Opposite edges are also strictly separated in the corrected small
positive chart. This uses the literal cosh Gram range, not comparable rates. -/
theorem opposite_threshold (h k : ℝ)
    (hh : 1<h) (hk : 1<k) (hH : h≤3/2) (hK : k≤3/2) :
    (h*k+1)^2 < 4*(h+1)*(k+1) := by
  have hprod := mul_le_mul hH hK (show 0≤k by linarith) (show (0:ℝ)≤3/2 by norm_num)
  have hmin := mul_nonneg (show 0≤h-1 by linarith) (show 0≤k-1 by linarith)
  have hhk : 0<h*k := mul_pos (by linarith) (by linarith)
  have hsq := mul_nonneg (show 0≤13/4-(h*k+1) by linarith) (show 0≤13/4+(h*k+1) by linarith)
  nlinarith only [hprod,hmin,hh,hk,hsq]


/-- Distance numerator between the common-cap feet of two actual axes.
The edge lengths determine h and k; l is the cross Gram entry. -/
theorem incident_foot_numerator (h k l : ℝ) :
    -(-l+k*(-h)+h*(-k)+h*k)=h*k+l := by ring

/-- If C²−S²=1 and S=csch(ℓ), positivity gives C=h S with
h=cosh ℓ. This determines exactly the radius-sum numerator. -/
theorem edge_radius_identity (h C S : ℝ) (hh : 1<h) (hc : 0≤C) (hs : 0<S)
    (hS : S^2*(h^2-1)=1) (hC : C^2-S^2=1) :
    C = h*S := by
  have hprod : 0<h*S := mul_pos (by linarith) hs
  have heq : C^2=(h*S)^2 := by nlinarith only [hS,hC]
  have hp : 0<C+h*S := by linarith
  rcases lt_trichotomy C (h*S) with hlt | he | hgt
  · have hm := mul_pos (sub_pos.mpr hlt) hp
    nlinarith only [heq,hm]
  · exact he
  · have hm := mul_pos (sub_pos.mpr hgt) hp
    nlinarith only [heq,hm]

theorem radius_sum_numerator (h k C D S T : ℝ) (hh : 1<h) (hk : 1<k)
    (hc : 0≤C) (hd : 0≤D) (hs : 0<S) (ht : 0<T)
    (hS : S^2*(h^2-1)=1) (hT : T^2*(k^2-1)=1)
    (hC : C^2-S^2=1) (hD : D^2-T^2=1) :
    C*D+S*T = (h*k+1)*(S*T) := by
  rw [edge_radius_identity h C S hh hc hs hS hC,
      edge_radius_identity k D T hk hd ht hT hD]
  ring

/-- In the actual signed-null chart an old reciprocal normal (one zero
incidence) and a vertex normal (all negative incidences) are future axial. -/
theorem axial_projection_positive (r P Q u v : ℝ) (hr : 1<r)
    (hu : 0<u) (hv : 0≤v) (h1 : P-Q=2*u) (h2 : r*Q-P/r=2*v) :
    0<P ∧ 0<Q := by
  have hr0 : 0<r := by linarith
  have hx : 0<r-1/r := by
    exact sub_pos.mpr (by rw [div_lt_iff₀ hr0]; nlinarith)
  have he : Q*(r-1/r)=2*v+2*u/r := by
    rw [show P=Q+2*u by linarith, add_div] at h2
    ring_nf at h2 ⊢
    linarith
  have hp : 0<2*v+2*u/r := add_pos_of_nonneg_of_pos (by linarith) (div_pos (by linarith) hr0)
  have hq : 0<Q := by
    by_contra! hq
    have hn := mul_nonpos_of_nonpos_of_nonneg hq hx.le
    linarith
  exact ⟨by linarith,hq⟩

private theorem abs_three_mul (a b c x y z D : ℝ)
    (ha : |a|≤1/6) (hb : |b|≤1/6) (hc : |c|≤1/6)
    (hx : |x|≤D) (hy : |y|≤D) (hz : |z|≤D) :
    |a*x+b*y+c*z|≤D/2 := by
  have h1 := mul_le_mul ha hx (abs_nonneg x) (show 0≤(1:ℝ)/6 by norm_num)
  have h2 := mul_le_mul hb hy (abs_nonneg y) (show 0≤(1:ℝ)/6 by norm_num)
  have h3 := mul_le_mul hc hz (abs_nonneg z) (show 0≤(1:ℝ)/6 by norm_num)
  have h := abs_add_le (a*x+b*y) (c*z)
  have h' := abs_add_le (a*x) (b*y)
  rw [abs_mul] at h
  rw [abs_mul,abs_mul] at h'
  linarith

private theorem inv_regular_row_bound (a b c d D E : ℝ)
    (ha : |a|≤D/2) (hb : |b|≤D/2) (hc : |c|≤D/2) (hd : |d|≤D/2)
    (he : |E|≤1/4) :
    |E-(a-b-c-d)/4|≤1/4+D/2 := by
  have h1 := abs_sub a b
  have h2 := abs_sub (a-b) c
  have h3 := abs_sub (a-b-c) d
  have h4 := abs_sub E ((a-b-c-d)/4)
  rw [abs_div,abs_of_pos (show (0:ℝ)<4 by norm_num)] at h4
  linarith

/-- Explicit infinity-norm estimate for any reciprocal column of
the perturbed four-tip Gram. e_i coordinates are the columns of
(2I-J)⁻¹, with absolute values 1/4. p,q,r,s are the perturbation rows.
The hypotheses encode x = (2I-J)⁻¹ e − (2I-J)⁻¹ E x. -/
theorem reciprocal_column_bound
    (x y z w a b c d e f e0 e1 e2 e3 : ℝ)
    (ha : |a|≤1/6) (hb : |b|≤1/6) (hc : |c|≤1/6)
    (hd : |d|≤1/6) (he : |e|≤1/6) (hf : |f|≤1/6)
    (h0 : |e0|≤1/4) (h1 : |e1|≤1/4) (h2 : |e2|≤1/4) (h3 : |e3|≤1/4) :
    let p:=a*y+b*z+c*w
    let q:=a*x+d*z+e*w
    let r:=b*x+d*y+f*w
    let s:=c*x+e*y+f*z
    x=e0-(p-q-r-s)/4 →
    y=e1-(q-p-r-s)/4 →
    z=e2-(r-p-q-s)/4 →
    w=e3-(s-p-q-r)/4 →
    |x|≤1/2 ∧ |y|≤1/2 ∧ |z|≤1/2 ∧ |w|≤1/2 := by
  dsimp
  intro hx hy hz hw
  let D:=max (max |x| |y|) (max |z| |w|)
  have hxD : |x|≤D := (le_max_left _ _).trans (le_max_left _ _)
  have hyD : |y|≤D := (le_max_right _ _).trans (le_max_left _ _)
  have hzD : |z|≤D := (le_max_left _ _).trans (le_max_right _ _)
  have hwD : |w|≤D := (le_max_right _ _).trans (le_max_right _ _)
  have hp:=abs_three_mul a b c y z w D ha hb hc hyD hzD hwD
  have hq:=abs_three_mul a d e x z w D ha hd he hxD hzD hwD
  have hr:=abs_three_mul b d f x y w D hb hd hf hxD hyD hwD
  have hs:=abs_three_mul c e f x y z D hc he hf hxD hyD hzD
  have hx' : |x|≤1/4+D/2 := hx ▸ inv_regular_row_bound _ _ _ _ _ _ hp hq hr hs h0
  have hy' : |y|≤1/4+D/2 := hy ▸ inv_regular_row_bound _ _ _ _ _ _ hq hp hr hs h1
  have hz' : |z|≤1/4+D/2 := hz ▸ inv_regular_row_bound _ _ _ _ _ _ hr hp hq hs h2
  have hw' : |w|≤1/4+D/2 := hw ▸ inv_regular_row_bound _ _ _ _ _ _ hs hp hq hr h3
  have hD : D≤1/4+D/2 := max_le (max_le hx' hy') (max_le hz' hw')
  have hB : D≤1/2 := by linarith
  exact ⟨hxD.trans hB,hyD.trans hB,hzD.trans hB,hwD.trans hB⟩

/-- At either nonincident old reciprocal wall one axial incidence is zero,
and the normalization from the actual inverse Gram leaves a strict margin. -/
theorem old_nonincident_margin (h g u : ℝ) (hh : 1<h) (_hg : 0<g)
    (hG : g≤1/2) (hu : u^2*g=1) :
    1/(h^2-1) < projection h u 0 := by
  have hp : 0 < h^2-1 := by nlinarith [sq_nonneg (h-1)]
  have hm := mul_nonneg (show 0≤1/2-g by linarith) (sq_nonneg u)
  unfold projection
  apply (div_lt_div_iff_of_pos_right hp).2
  rw [show u^2+2*h*u*0+(0:ℝ)^2 = u^2 by ring]
  nlinarith only [hm,hu]

/-- The three actual hyperboloid coordinate derivatives have the Fermi
metric with no cross terms. Variables are exact cosh/sinh and unit screen
coordinates; the geometric substitution takes place before gluing. -/
theorem fermi_metric (U V c s x y : ℝ)
    (hUV : U*V=1) (hcs : c^2-s^2=1) (hxy : x^2+y^2=1) :
    (-(s*U)*(s*V)+(c*x)^2+(c*y)^2 = 1) ∧
    (-(c*U)*(-c*V)=c^2) ∧
    ((-s*y)^2+(s*x)^2=s^2) ∧
    ((-(s*U)*(-c*V)-(s*V)*(c*U))/2=0) ∧
    ((c*x)*(-s*y)+(c*y)*(s*x)=0) := by
  constructor
  · linear_combination -s^2*hUV+c^2*hxy+hcs
  constructor
  · linear_combination c^2*hUV
  constructor
  · linear_combination s^2*hxy
  constructor <;> ring

/-- The actual incident axis distance strictly exceeds the sum-of-radii
cosh throughout both slabs: K is the distance of the normalized feet. -/
theorem incident_pair_collar
    (h k l S T c d s t : ℝ) (hh : 1<h) (hk : 1<k) (hl : 1<l)
    (hS : 0<S) (hT : 0<T) (hSM : S^2*(h^2-1)=1) (hTM : T^2*(k^2-1)=1)
    (hc : 1≤c) (hd : 1≤d) (hcs : c^2-s^2=1) (hdt : d^2-t^2=1) :
    (h*k+1)*(S*T) < ((h*k+l)*(S*T))*c*d-s*t := by
  have hHS : 0<h*S := mul_pos (by linarith) hS
  have hKT : 0<k*T := mul_pos (by linarith) hT
  have hhS : 1≤h*S := by
    by_contra! hf
    nlinarith [mul_pos (sub_pos.mpr hf) (show 0<1+h*S by linarith),sq_nonneg S]
  have hkT : 1≤k*T := by
    by_contra! hf
    nlinarith [mul_pos (sub_pos.mpr hf) (show 0<1+k*T by linarith),sq_nonneg T]
  have hST : 0<S*T := mul_pos hS hT
  have hth : h*k*(S*T)≥1 := by
    calc
      _ = (h*S)*(k*T) := by ring
      _ ≥ 1*1 := mul_le_mul hhS hkT (by norm_num) hHS.le
      _ = 1 := by norm_num
  have hbase : 1≤(h*k+l)*(S*T) := by
    nlinarith only [hth,mul_nonneg (show 0≤l by linarith) hST.le]
  have ht : (h*k+1)*(S*T)<(h*k+l)*(S*T) :=
    mul_lt_mul_of_pos_right (incident_threshold h k l hl) hST
  exact ht.trans_le (common_cap_keeps_distance _ _ _ _ _ hbase hc hd hcs hdt)

/-- Connecting the two distinct-axis distance bounds to the actual
canonical radius sums; neither relative edge rate is constrained. -/
theorem opposite_pair_collar
    (h k S T a b c d : ℝ) (hh : 1<h) (hk : 1<k) (hH : h≤3/2) (hK : k≤3/2)
    (hS : 0<S) (hT : 0<T) (hSM : S^2*(h^2-1)=1) (hTM : T^2*(k^2-1)=1)
    (ha : 0<a+b) (hb : 0<c+d) (hn : a^2-2*h*a*b+b^2 = -1)
    (hm : c^2-2*k*c*d+d^2 = -1) :
    (h*k+1)*(S*T) < (a+b)*(c+d) := by
  have hA := opposite_axis_sum h a b hh hn
  have hB := opposite_axis_sum k c d hk hm
  have hP := mul_pos (show 0<h-1 by linarith) (show 0<k-1 by linarith)
  have hM : 4 ≤ ((h-1)*(k-1))*(((a+b)*(c+d))^2) := by
    convert mul_le_mul hA hB (by norm_num : (0:ℝ)≤2) (by linarith) using 1 <;> ring
  have hTg := opposite_threshold h k hh hk hH hK
  have hSq : ((h*k+1)*(S*T))^2 * ((h-1)*(k-1)) < 4 := by
    have hM' := mul_lt_mul_of_pos_right hTg (show 0<(S*T)^2*((h-1)*(k-1)) by positivity)
    have hID : 4*(h+1)*(k+1)*((S*T)^2*((h-1)*(k-1)))=4 := by
      calc
        _ = 4*(S^2*(h^2-1))*(T^2*(k^2-1)) := by ring
        _ = _ := by rw [hSM,hTM]; ring
    rw [hID] at hM'
    nlinarith only [hM']
  have hN : 0<(a+b)*(c+d) := mul_pos ha hb
  by_contra! hle
  have hR : 0≤((h*k+1)*(S*T))+((a+b)*(c+d)) := by positivity
  have hdiff := mul_nonneg (sub_nonneg.mpr hle) hR
  have hdiff' := mul_nonneg hdiff hP.le
  nlinarith only [hM,hSq,hdiff']

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.AxialDoubleTube



