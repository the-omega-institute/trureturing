/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn
   mirror-E: none(waiver:literal-hyperideal-edge-double-cap-return)
   anchors: []
   utility: none
   digest: The two literal perpendicular endpoint reflections of a doubled hyperideal edge give exactly twice its axial displacement and identically zero transverse twist. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.IdealAxialHolonomy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn

noncomputable section

open IdealAxialHolonomy (V lorentz scale NullSeam)

def form (X : V) : ℝ := -X.1*X.2.1+X.2.2.1^2+X.2.2.2^2
def axis (a : ℝ) : V := ⟨a,a⁻¹,0,0⟩
def normal (a : ℝ) : V := ⟨a,-a⁻¹,0,0⟩
def extract (n : V) (X : V) : V :=
  ⟨X.1-lorentz X n*n.1, X.2.1-lorentz X n*n.2.1, X.2.2.1-lorentz X n*n.2.2.1, X.2.2.2-lorentz X n*n.2.2.2⟩
def cap (a : ℝ) (X : V) : V := ⟨a^2*X.2.1,X.1/a^2,X.2.2.1,X.2.2.2⟩
/-- The true cap operation is the Lorentz reflection in its unit normal, not
an arbitrary chart map preserving the cap merely as a set. -/
theorem actual_cap_reflection (a : ℝ) (X : V) (ha : a≠0) :
    extract (normal a) X = cap a X := by
  rcases X with ⟨u,v,y,z⟩
  simp only [extract,normal,cap,lorentz,Prod.mk.injEq]
  constructor
  · field_simp [ha]; ring
  constructor
  · field_simp [ha]; ring
  · simp

/-- Any unit normal in the actual axis plane and orthogonal to its
marked endpoint gives the same cap reflection, with either orientation. -/
theorem perpendicular_cap_unique (a : ℝ) (n X : V) (ha : a≠0)
    (hy : n.2.2.1=0) (hz : n.2.2.2=0) (hn : form n=1)
    (ho : lorentz (axis a) n=0) : extract n X=cap a X := by
  rcases n with ⟨r,s,y,z⟩
  change y=0 at hy
  change z=0 at hz
  subst y z
  have hN : -r*s=1 := by simpa [form] using hn
  have hO : -a*s-a⁻¹*r=0 := by
    simp [axis,lorentz] at ho
    linarith
  have hr : r = -a^2*s := by
    field_simp [ha] at hO
    linear_combination -hO
  have hs2 : s^2=1/a^2 := by
    apply (eq_div_iff (pow_ne_zero _ ha)).mpr
    rw [hr] at hN
    linear_combination hN
  have hr2 : r^2=a^2 := by
    have h := congrArg (fun h : ℝ => h^2) hr
    have he := (eq_div_iff (pow_ne_zero _ ha)).mp hs2
    linear_combination h+a^2*he
  simp only [extract,cap,Prod.mk.injEq,lorentz]
  refine ⟨?_,?_,by ring,by ring⟩
  · linear_combination -X.1*hN+X.2.1*hr2
  · linear_combination -X.2.1*hN+X.1*hs2

def screen (g : ℝ → ℝ → ℝ × ℝ) (X : V) : V :=
  ⟨X.1,X.2.1,(g X.2.2.1 X.2.2.2).1,(g X.2.2.1 X.2.2.2).2⟩

/-- Traverse the two ordered perpendicular polar faces while staying in
one incident corner sector. The doubled word is a pure axial translation:
both actual screen coordinates are fixed, for all inputs. -/
theorem two_cap_return (a b : ℝ) (X : V) (ha : a≠0) (hb : b≠0) :
    extract (normal b) (extract (normal a) X) = scale ((b/a)^2) X := by
  rw [actual_cap_reflection _ _ ha,actual_cap_reflection _ _ hb]
  rcases X with ⟨u,v,y,z⟩
  simp only [cap,scale,Prod.mk.injEq,and_true]
  constructor <;> field_simp [ha,hb]

/-- The ordered cap pair has its translation determined
by the two intrinsic endpoint coordinates, independent of normal choices. -/
theorem two_geometric_caps_force_longitude (a b : ℝ) (n₀ n₁ X : V)
    (ha : a≠0) (hb : b≠0)
    (h₀ : n₀.2.2.1=0 ∧ n₀.2.2.2=0 ∧ form n₀=1 ∧ lorentz (axis a) n₀=0)
    (h₁ : n₁.2.2.1=0 ∧ n₁.2.2.2=0 ∧ form n₁=1 ∧ lorentz (axis b) n₁=0) :
    extract n₁ (extract n₀ X) = scale ((b/a)^2) X := by
  rcases h₀ with ⟨h₀y,h₀z,h₀N,h₀O⟩
  rcases h₁ with ⟨h₁y,h₁z,h₁N,h₁O⟩
  rw [perpendicular_cap_unique _ _ _ ha h₀y h₀z h₀N h₀O,
      perpendicular_cap_unique _ _ _ hb h₁y h₁z h₁N h₁O]
  have h := two_cap_return a b X ha hb
  rw [actual_cap_reflection _ _ ha,actual_cap_reflection _ _ hb] at h
  exact h

/-- A positively ordered pair of perpendicular polar caps supplies an
actual ordered null-ray seam, with measured reciprocal dilation. -/
def doubleCapSeam (a b : ℝ) (n₀ n₁ : V) (ha : 0<a) (hb : 0<b)
    (h₀ : n₀.2.2.1=0 ∧ n₀.2.2.2=0 ∧ form n₀=1 ∧ lorentz (axis a) n₀=0)
    (h₁ : n₁.2.2.1=0 ∧ n₁.2.2.2=0 ∧ form n₁=1 ∧ lorentz (axis b) n₁=0) :
    NullSeam where
  map X := extract n₁ (extract n₀ X)
  plusScale := (b/a)^2
  minusScale := ((b/a)^2)⁻¹
  plus_pos := sq_pos_of_pos (div_pos hb ha)
  minus_pos := inv_pos.mpr (sq_pos_of_pos (div_pos hb ha))
  isometry := by
    intro X Y
    rw [two_geometric_caps_force_longitude a b n₀ n₁ X ha.ne' hb.ne' h₀ h₁,
      two_geometric_caps_force_longitude a b n₀ n₁ Y ha.ne' hb.ne' h₀ h₁]
    have h : (b/a)^2 ≠ 0 := (sq_pos_of_pos (div_pos hb ha)).ne'
    simp only [scale,lorentz]
    field_simp [h]
  plus_ray := by
    rw [two_geometric_caps_force_longitude a b n₀ n₁ _ ha.ne' hb.ne' h₀ h₁]
    simp [scale,IdealAxialHolonomy.ePlus]
  minus_ray := by
    rw [two_geometric_caps_force_longitude a b n₀ n₁ _ ha.ne' hb.ne' h₀ h₁]
    simp [scale,IdealAxialHolonomy.eMinus]

/-- The actual cap pair has rapidity shift twice the ordered endpoint
length, and both transverse coordinates return identically. -/
theorem double_cap_rapidity (a b : ℝ) (n₀ n₁ X : V)
    (ha : 0<a) (hb : 0<b)
    (h₀ : n₀.2.2.1=0 ∧ n₀.2.2.2=0 ∧ form n₀=1 ∧ lorentz (axis a) n₀=0)
    (h₁ : n₁.2.2.1=0 ∧ n₁.2.2.2=0 ∧ form n₁=1 ∧ lorentz (axis b) n₁=0)
    (hu : 0<X.1) (hv : 0<X.2.1) :
    let S := doubleCapSeam a b n₀ n₁ ha hb h₀ h₁
    IdealAxialHolonomy.axial (S.map X) =
      IdealAxialHolonomy.axial X + 2*Real.log (b/a) ∧ (S.map X).2.2 = X.2.2 := by
  dsimp only
  let S := doubleCapSeam a b n₀ n₁ ha hb h₀ h₁
  refine ⟨?_,?_⟩
  · have h := IdealAxialHolonomy.seam_axial_translation S.map S.isometry
      S.plusScale S.minusScale S.plus_pos S.minus_pos S.plus_ray S.minus_ray X hu hv
    change IdealAxialHolonomy.axial (S.map X) =
      IdealAxialHolonomy.axial X + Real.log ((b/a)^2) at h
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  · change (extract n₁ (extract n₀ X)).2.2 = X.2.2
    rw [two_geometric_caps_force_longitude a b n₀ n₁ X ha.ne' hb.ne' h₀ h₁]
    rfl

private theorem pure_axial_commutes (m : ℝ) (g : ℝ → ℝ → ℝ × ℝ) (X : V) :
    scale m (screen g X) = screen g (scale m X) := rfl

/-- The actual double cap word commutes with any screen-only map. -/
theorem actual_cap_pair_commutes (a b : ℝ) (n₀ n₁ X : V)
    (g : ℝ → ℝ → ℝ × ℝ) (ha : a≠0) (hb : b≠0)
    (h₀ : n₀.2.2.1=0 ∧ n₀.2.2.2=0 ∧ form n₀=1 ∧ lorentz (axis a) n₀=0)
    (h₁ : n₁.2.2.1=0 ∧ n₁.2.2.2=0 ∧ form n₁=1 ∧ lorentz (axis b) n₁=0) :
    extract n₁ (extract n₀ (screen g X)) = screen g (extract n₁ (extract n₀ X)) := by
  rw [two_geometric_caps_force_longitude a b n₀ n₁ (screen g X) ha hb h₀ h₁,
    two_geometric_caps_force_longitude a b n₀ n₁ X ha hb h₀ h₁]
  exact pure_axial_commutes _ g X

/-- The exact length normalization fixes the Cayley parameter: if x is
the screen/axis conversion factor then x times L is the boost half-angle
parameter. It is not an independent finite-angle constant. -/
def cayley (a b x : ℝ) : ℝ := ((b/a)^2-1)/(x*((b/a)^2+1))

private theorem cayley_identity (a b x : ℝ)
    (hx : x≠0) :
    1-x*cayley a b x ≠ 0 ∧
      (1+x*cayley a b x)/(1-x*cayley a b x) = (b/a)^2 := by
  let m := (b/a)^2
  have hd : m+1≠0 := by have h : 0≤m := sq_nonneg _; linarith
  have e : x*cayley a b x=(m-1)/(m+1) := by
    change x*((m-1)/(x*(m+1)))=(m-1)/(m+1)
    field_simp [hx,hd]
  rw [e]
  have h : 1-(m-1)/(m+1)=2/(m+1) := by field_simp [hd]; ring
  rw [h]
  refine ⟨div_ne_zero (by norm_num) hd,?_⟩
  change (1+(m-1)/(m+1))/(2/(m+1))=m
  field_simp [hd]
  ring

theorem cayley_reads_length (a b x : ℝ) (ha : 0<a) (hb : 0<b) (hx : x≠0) :
    x*cayley a b x = Real.tanh (Real.log (b/a)) := by
  let r := b/a
  have hr : 0<r := div_pos hb ha
  have hm : r^2+1≠0 := by positivity
  have hp : r+r⁻¹≠0 := ne_of_gt (add_pos hr (inv_pos.mpr hr))
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_log (div_pos hb ha), Real.cosh_log (div_pos hb ha)]
  change x*((r^2-1)/(x*(r^2+1)))=((r-r⁻¹)/2)/((r+r⁻¹)/2)
  field_simp [hx,hm,hp,ne_of_gt hr]

/-- At a fixed transverse offset, a literal convex crossing between the
two axis caps stays timelike. No angle-ratio lower bound is used. -/
def corridor (a b t y z : ℝ) : V :=
  ⟨(1-t)*a+t*b,(1-t)*a⁻¹+t*b⁻¹,y,z⟩

theorem fixed_screen_corridor_timelike (a b t y z : ℝ)
    (ha : 0<a) (hb : 0<b) (ht : 0≤t) (ht' : t≤1)
    (hR : y^2+z^2<1) :
    form (corridor a b t y z)<0 := by
  have e : ((1-t)*a+t*b)*((1-t)*a⁻¹+t*b⁻¹) =
      1+((b-a)^2*t*(1-t))/(a*b) := by
    field_simp [ne_of_gt ha,ne_of_gt hb]
    ring
  have h : 0≤((b-a)^2*t*(1-t))/(a*b) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ht) (sub_nonneg.mpr ht'))
      (le_of_lt (mul_pos ha hb))
  unfold form corridor
  dsimp
  nlinarith only [e,h,hR]

/-- Linear cuts certified strictly at both ends remain strict throughout
the entire homogeneous corridor. -/
private theorem strict_cut_along_corridor (f₀ f₁ t : ℝ)
    (f₀' : f₀<0) (f₁' : f₁<0) (ht : 0≤t) (hu : t≤1) :
    (1-t)*f₀+t*f₁<0 := by
  have hu' : 0≤1-t := by linarith
  by_cases h : t=0
  · simpa [h] using f₀'
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hu' f₀'.le)
      (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht (Ne.symm h)) f₁')

/-- Import-free comparison with the corrected previous boost convention.
Read the axial null coordinates as T+xq and T−xq. -/
def block (x L T q : ℝ) : ℝ × ℝ :=
  (((1+x^2*L^2)/(1-x^2*L^2))*T+x^2*(2*L/(1-x^2*L^2))*q,
   (2*L/(1-x^2*L^2))*T+((1+x^2*L^2)/(1-x^2*L^2))*q)

private theorem cayley_block_readout (x L T q : ℝ) (hp : 1+x*L≠0) (hm : 1-x*L≠0) :
    (block x L T q).1+x*(block x L T q).2 = ((1+x*L)/(1-x*L))*(T+x*q) ∧
    (block x L T q).1-x*(block x L T q).2 = ((1-x*L)/(1+x*L))*(T-x*q) := by
  have hh : 1-x^2*L^2=(1-x*L)*(1+x*L) := by ring
  simp only [block,hh]
  constructor <;> field_simp [hp,hm] <;> ring

/-- The actual ordered cap pair agrees with the finite-angle Cayley block.
The normalization parameter is fixed by the endpoint length. -/
theorem actual_cayley_cap_pair (a b x T q y z : ℝ) (n₀ n₁ : V)
    (ha : 0<a) (hb : 0<b) (hx : x≠0)
    (h₀ : n₀.2.2.1=0 ∧ n₀.2.2.2=0 ∧ form n₀=1 ∧ lorentz (axis a) n₀=0)
    (h₁ : n₁.2.2.1=0 ∧ n₁.2.2.2=0 ∧ form n₁=1 ∧ lorentz (axis b) n₁=0) :
    let L := cayley a b x
    let Y := block x L T q
    extract n₁ (extract n₀ (T+x*q,T-x*q,y,z)) =
      (Y.1+x*Y.2,Y.1-x*Y.2,y,z) ∧ x*L = Real.tanh (Real.log (b/a)) := by
  dsimp only
  have hm : (b/a)^2 ≠ 0 := (sq_pos_of_pos (div_pos hb ha)).ne'
  obtain ⟨hminus,hplus⟩ := cayley_identity a b x hx
  have hpos : 1+x*cayley a b x ≠ 0 := by
    intro hz
    rw [hz,zero_div] at hplus
    exact hm hplus.symm
  have hrec :
      (1-x*cayley a b x)/(1+x*cayley a b x) = 1/((b/a)^2) := by
    rw [← hplus, div_div_eq_mul_div, one_mul]
  have ⟨hP,hM⟩ := cayley_block_readout x (cayley a b x) T q hpos hminus
  refine ⟨?_,cayley_reads_length a b x ha hb hx⟩
  rw [two_geometric_caps_force_longitude a b n₀ n₁ _ ha.ne' hb.ne' h₀ h₁,hP,hM,hplus,hrec]
  simp [scale,div_eq_mul_inv,mul_comm]

/-- Every actual homogeneous linear cut certified at both same-offset
endpoints holds throughout the whole carrier corridor. -/
private theorem actual_corridor_cut (a b y z t : ℝ) (N : V)
    (ht : 0≤t) (hu : t≤1)
    (h₀ : lorentz (corridor a b 0 y z) N < 0)
    (h₁ : lorentz (corridor a b 1 y z) N < 0) :
    lorentz (corridor a b t y z) N < 0 := by
  have h : lorentz (corridor a b t y z) N =
      (1-t)*lorentz (corridor a b 0 y z) N+t*lorentz (corridor a b 1 y z) N := by
    simp only [lorentz,corridor]
    ring
  rw [h]
  exact strict_cut_along_corridor _ _ _ h₀ h₁ ht hu

/-- Normalize the homogeneous corridor to the future unit hyperboloid. -/
def normalizedCorridor (a b t y z : ℝ) : V :=
  let X := corridor a b t y z
  let d := Real.sqrt (-form X)
  (X.1/d,X.2.1/d,X.2.2.1/d,X.2.2.2/d)

/-- Actual same-offset homogeneous interpolation yields a future unit
hyperboloid crossing that preserves all endpoint-certified inactive cuts. -/
theorem normalized_corridor {ι : Type*} (a b y z t : ℝ) (N : ι → V)
    (ha : 0<a) (hb : 0<b) (ht : 0≤t) (hu : t≤1)
    (hR : y^2+z^2<1)
    (h₀ : ∀ i, lorentz (corridor a b 0 y z) (N i) < 0)
    (h₁ : ∀ i, lorentz (corridor a b 1 y z) (N i) < 0) :
    let X := normalizedCorridor a b t y z
    form X = -1 ∧ 0<X.1 ∧ 0<X.2.1 ∧ ∀ i, lorentz X (N i) < 0 := by
  dsimp only
  let X := corridor a b t y z
  let d := Real.sqrt (-form X)
  have htime : form X < 0 := fixed_screen_corridor_timelike a b t y z ha hb ht hu hR
  have hd : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hds : d^2 = -form X := Real.sq_sqrt (by linarith)
  refine ⟨?_,?_,?_,?_⟩
  · change form (X.1/d,X.2.1/d,X.2.2.1/d,X.2.2.2/d) = -1
    unfold form
    field_simp [hd.ne']
    unfold form at hds
    linarith only [hds]
  · change 0 < X.1/d
    apply div_pos _ hd
    change 0 < (1-t)*a+t*b
    have hm := mul_nonneg (sub_nonneg.mpr hu) ha.le
    have hn := mul_nonneg ht hb.le
    by_cases he : t=0
    · simp [he,ha]
    · exact add_pos_of_nonneg_of_pos hm (mul_pos (lt_of_le_of_ne ht (Ne.symm he)) hb)
  · change 0 < X.2.1/d
    apply div_pos _ hd
    change 0 < (1-t)*a⁻¹+t*b⁻¹
    have hm := mul_nonneg (sub_nonneg.mpr hu) (inv_nonneg.mpr ha.le)
    by_cases he : t=0
    · simp [he,ha]
    · exact add_pos_of_nonneg_of_pos hm (mul_pos (lt_of_le_of_ne ht (Ne.symm he)) (inv_pos.mpr hb))
  · intro i
    have hcut := actual_corridor_cut a b y z t (N i) ht hu (h₀ i) (h₁ i)
    have he : lorentz (normalizedCorridor a b t y z) (N i) = lorentz X (N i)/d := by
      change lorentz (X.1/d,X.2.1/d,X.2.2.1/d,X.2.2.2/d) (N i) = _
      unfold lorentz
      field_simp [hd.ne']
    rw [he]
    exact div_neg_of_neg_of_pos hcut hd

end

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.actual_cap_reflection
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.two_cap_return

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.perpendicular_cap_unique
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.cayley_reads_length

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.two_geometric_caps_force_longitude

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.fixed_screen_corridor_timelike
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.double_cap_rapidity
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.actual_cayley_cap_pair
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.normalized_corridor
