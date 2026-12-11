/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/PolarDoubleCapReturn
   mirror-E: none(waiver:literal-hyperideal-edge-double-cap-return)
   anchors: []
   utility: none
   digest: The two literal perpendicular endpoint reflections of a doubled hyperideal edge give exactly twice its axial displacement and identically zero transverse twist. -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn

noncomputable section

structure Null where
  u : ℝ
  v : ℝ
  y : ℝ
  z : ℝ

def form (X : Null) : ℝ := -X.u*X.v+X.y^2+X.z^2
def dot2 (X Y : Null) : ℝ := -X.u*Y.v-X.v*Y.u+2*X.y*Y.y+2*X.z*Y.z
def axis (a : ℝ) : Null := ⟨a,a⁻¹,0,0⟩
def normal (a : ℝ) : Null := ⟨a,-a⁻¹,0,0⟩
def extract (n : Null) (X : Null) : Null :=
  ⟨X.u-dot2 X n*n.u, X.v-dot2 X n*n.v, X.y-dot2 X n*n.y, X.z-dot2 X n*n.z⟩
def cap (a : ℝ) (X : Null) : Null := ⟨a^2*X.v,X.u/a^2,X.y,X.z⟩
def axial (m : ℝ) (X : Null) : Null := ⟨m*X.u,X.v/m,X.y,X.z⟩

theorem unit_axis_and_normal (a : ℝ) (ha : a≠0) :
    form (axis a) = -1 ∧ form (normal a)=1 ∧ dot2 (axis a) (normal a)=0 := by
  constructor
  · simp [form,axis,ha]
  constructor
  · simp [form,normal,ha]
  · simp [dot2,axis,normal,ha]

/-- The true cap operation is the Lorentz reflection in its unit normal, not
an arbitrary chart map preserving the cap merely as a set. -/
theorem actual_cap_reflection (a : ℝ) (X : Null) (ha : a≠0) :
    extract (normal a) X = cap a X := by
  cases X
  simp only [extract,normal,cap,dot2,Null.mk.injEq]
  constructor
  · field_simp [ha]; ring
  constructor
  · field_simp [ha]; ring
  · simp

theorem cap_preserves_form (a : ℝ) (X : Null) (ha : a≠0) :
    form (cap a X)=form X := by
  simp only [form,cap]
  field_simp [ha]

theorem cap_fixes_iff (a : ℝ) (X : Null) (ha : a≠0) :
    cap a X=X ↔ X.u=a^2*X.v := by
  cases X with
  | mk u v y z =>
    simp only [cap,Null.mk.injEq,and_true]
    constructor
    · exact fun h => h.1.symm
    · intro h
      refine ⟨h.symm,?_⟩
      exact (div_eq_iff (pow_ne_zero _ ha)).mpr (by rw [h,mul_comm])

theorem cap_normal_reversed (a : ℝ) (X : Null) (ha : a≠0) :
    dot2 (cap a X) (normal a) = -dot2 X (normal a) := by
  simp only [cap,normal,dot2]
  field_simp [ha]
  ring

/-- Any unit normal in the actual axis plane and orthogonal to its
marked endpoint gives the same cap reflection, with either orientation. -/
theorem perpendicular_cap_unique (a : ℝ) (n X : Null) (ha : a≠0)
    (hy : n.y=0) (hz : n.z=0) (hn : form n=1)
    (ho : dot2 (axis a) n=0) : extract n X=cap a X := by
  cases n with
  | mk r s y z =>
    change y=0 at hy
    change z=0 at hz
    subst y z
    have hN : -r*s=1 := by simpa [form] using hn
    have hO : -a*s-a⁻¹*r=0 := by simpa [axis,dot2] using ho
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
    simp only [extract,cap,Null.mk.injEq,dot2]
    refine ⟨?_,?_,by ring,by ring⟩
    · linear_combination -X.u*hN+X.v*hr2
    · linear_combination -X.v*hN+X.u*hs2

def screen (g : ℝ → ℝ → ℝ × ℝ) (X : Null) : Null :=
  ⟨X.u,X.v,(g X.y X.z).1,(g X.y X.z).2⟩

/-- Traverse the two ordered perpendicular polar faces while staying in
one incident corner sector. The doubled word is a pure axial translation:
both actual screen coordinates are fixed, for all inputs. -/
theorem two_cap_return (a b : ℝ) (X : Null) (ha : a≠0) (hb : b≠0) :
    extract (normal b) (extract (normal a) X) = axial ((b/a)^2) X := by
  rw [actual_cap_reflection _ _ ha,actual_cap_reflection _ _ hb]
  cases X
  simp only [cap,axial,Null.mk.injEq,and_true]
  constructor <;> field_simp [ha,hb]

/-- The ordered positively realized cap pair has its translation determined
by the two intrinsic endpoint coordinates, independent of normal choices. -/
theorem two_geometric_caps_force_longitude (a b : ℝ) (n₀ n₁ X : Null)
    (ha : a≠0) (hb : b≠0)
    (h₀ : n₀.y=0 ∧ n₀.z=0 ∧ form n₀=1 ∧ dot2 (axis a) n₀=0)
    (h₁ : n₁.y=0 ∧ n₁.z=0 ∧ form n₁=1 ∧ dot2 (axis b) n₁=0) :
    extract n₁ (extract n₀ X) = axial ((b/a)^2) X := by
  rcases h₀ with ⟨h₀y,h₀z,h₀N,h₀O⟩
  rcases h₁ with ⟨h₁y,h₁z,h₁N,h₁O⟩
  rw [perpendicular_cap_unique _ _ _ ha h₀y h₀z h₀N h₀O,
      perpendicular_cap_unique _ _ _ hb h₁y h₁z h₁N h₁O]
  have h := two_cap_return a b X ha hb
  rw [actual_cap_reflection _ _ ha,actual_cap_reflection _ _ hb] at h
  exact h

theorem pure_axial_commutes (m : ℝ) (g : ℝ → ℝ → ℝ × ℝ) (X : Null) :
    axial m (screen g X) = screen g (axial m X) := rfl

theorem axial_moves_axis (a m : ℝ) :
    axial m (axis a)=axis (m*a) := by
  simp [axis,axial,div_eq_mul_inv,mul_comm]

theorem distance_readout (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Real.cosh (Real.log (b/a)) = -(dot2 (axis a) (axis b))/2 := by
  rw [Real.cosh_log (div_pos hb ha)]
  simp only [dot2,axis,mul_zero,add_zero]
  field_simp [ne_of_gt ha,ne_of_gt hb]
  ring

theorem physical_edge_length_nonnegative (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    0≤Real.log (b/a) := by
  exact Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using hab))

theorem opposite_poles_same_cosh (a b : ℝ) :
    dot2 (normal a) ⟨-b,b⁻¹,0,0⟩ = dot2 (axis a) (axis b) := by
  simp [normal,axis,dot2]

/-- Logarithmic axial distance along this future unit geodesic, in the
ordered direction. The longitude runs exactly twice the endpoint length. -/
theorem axial_displacement_twice (a b c : ℝ) (hc : 0<c) :
    Real.log (((b/a)^2*c)/c) = 2*Real.log (b/a) := by
  rw [mul_div_cancel_right₀ _ (ne_of_gt hc),Real.log_pow]
  norm_num

/-- The exact length normalization fixes the Cayley parameter: if x is
the screen/axis conversion factor then x times L is the boost half-angle
parameter. It is not an independent finite-angle constant. -/
def cayley (a b x : ℝ) : ℝ := ((b/a)^2-1)/(x*((b/a)^2+1))

theorem cayley_identity (a b x : ℝ)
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
def corridor (a b t y z : ℝ) : Null :=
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
theorem strict_cut_along_corridor (f₀ f₁ t : ℝ)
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

theorem cayley_block_readout (x L T q : ℝ) (hp : 1+x*L≠0) (hm : 1-x*L≠0) :
    (block x L T q).1+x*(block x L T q).2 = ((1+x*L)/(1-x*L))*(T+x*q) ∧
    (block x L T q).1-x*(block x L T q).2 = ((1-x*L)/(1+x*L))*(T-x*q) := by
  have hh : 1-x^2*L^2=(1-x*L)*(1+x*L) := by ring
  simp only [block,hh]
  constructor <;> field_simp [hp,hm] <;> ring

end

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.actual_cap_reflection
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.cap_fixes_iff
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.two_cap_return
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.pure_axial_commutes
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.distance_readout
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.axial_displacement_twice
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.cayley_identity
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.cayley_block_readout

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.perpendicular_cap_unique
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.physical_edge_length_nonnegative
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.cayley_reads_length

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.two_geometric_caps_force_longitude

#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.fixed_screen_corridor_timelike
#print axioms D5.S3.Geometry.Hyperideal.ProjectiveVolume.PolarDoubleCapReturn.strict_cut_along_corridor
