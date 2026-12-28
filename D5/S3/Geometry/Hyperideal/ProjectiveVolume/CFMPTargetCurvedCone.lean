/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTargetCurvedCone
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTargetCurvedCone
   mirror-E: none(waiver:exact-geometric-certificate)
   anchors: []
   utility: none
   digest: Exact scoped geometric target and determinant certificate. -/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPTargetCurvedCone

def lower (S X Y : ℝ) : ℝ := max 0 (X+Y-S)
def upper (X Y : ℝ) : ℝ := min X Y
def conePoly (S X Y t : ℝ) : ℝ :=
  9*((S-X-Y+t)^2+t^2-(X-t)^2)-4*(Y-t)^2

/-- Exact monotonic gap on the coefficient interval. In particular,
the unique root is strictly ordered for positive total S. -/
theorem conePoly_gap (S X Y t u : ℝ)
    (hY : Y≤S) (ht : 0≤t) (htu : t≤u) :
    8*S*(u-t)≤conePoly S X Y u-conePoly S X Y t := by
  have hco : 8*S≤18*S-10*Y+5*(t+u) := by linarith
  have hm := mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hco)
  unfold conePoly
  nlinarith only [hm]

theorem conePoly_strict (S X Y t u : ℝ)
    (hS : 0<S) (hY : Y≤S) (ht : 0≤t) (htu : t<u) :
    conePoly S X Y t<conePoly S X Y u := by
  have hh := conePoly_gap S X Y t u hY ht htu.le
  have hp : 0<8*S*(u-t) := by positivity
  linarith

def coneMember (S X Y : ℝ) : Prop :=
    ∃ t, lower S X Y≤t ∧ t≤upper X Y ∧ conePoly S X Y t=0

/-- Exact semialgebraic characterization of the actual four-row normal
cone with weights (2,3,2,2) and its quadratic compatibility relation. -/
theorem cone_membership_iff (S X Y : ℝ)
    (hS : 0≤S) (hX : 0≤X) (hXS : X≤S) (hY : 0≤Y) (hYS : Y≤S) :
    coneMember S X Y ↔
      conePoly S X Y (lower S X Y)≤0 ∧ 0≤conePoly S X Y (upper X Y) := by
  have hL : 0≤lower S X Y := le_max_left _ _
  have hLU : lower S X Y≤upper X Y := by
    unfold lower upper
    exact max_le (le_min hX hY) (le_min (by linarith) (by linarith))
  constructor
  · rintro ⟨t,htL,htU,ht⟩
    have hg1 := conePoly_gap S X Y (lower S X Y) t hYS hL htL
    have hg2 := conePoly_gap S X Y t (upper X Y) hYS (hL.trans htL) htU
    have h1 : 0≤8*S*(t-lower S X Y) := by positivity
    have h2 : 0≤8*S*(upper X Y-t) := by positivity
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hl,hu⟩
    have hcont : Continuous (conePoly S X Y) := by unfold conePoly; fun_prop
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hLU hcont.continuousOn ⟨hl,hu⟩
    exact ⟨t,ht.1,ht.2,he⟩

/-- All four extreme rays of the naive square cone fail the exact
quadratic compatibility condition. -/
theorem four_extreme_rays_excluded :
    ¬coneMember 1 0 0 ∧ ¬coneMember 1 0 1 ∧
    ¬coneMember 1 1 0 ∧ ¬coneMember 1 1 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro h
  · obtain ⟨t,hL,hU,hf⟩ := h
    norm_num [lower,upper] at hL hU
    have ht : t=0 := by linarith
    norm_num [conePoly,ht] at hf
  · obtain ⟨t,hL,hU,hf⟩ := h
    norm_num [lower,upper] at hL hU
    have ht : t=0 := by linarith
    norm_num [conePoly,ht] at hf
  · obtain ⟨t,hL,hU,hf⟩ := h
    norm_num [lower,upper] at hL hU
    have ht : t=0 := by linarith
    norm_num [conePoly,ht] at hf
  · obtain ⟨t,hL,hU,hf⟩ := h
    norm_num [lower,upper] at hL hU
    have ht : t=1 := by linarith
    norm_num [conePoly,ht] at hf

theorem strict_interior_witness :
    coneMember 9 4 5 ∧ conePoly 9 4 5 (lower 9 4 5)<0 ∧
       0<conePoly 9 4 5 (upper 4 5) := by
  refine ⟨⟨2,?_,?_,?_⟩,?_,?_⟩ <;> norm_num [lower,upper,conePoly]

#print axioms conePoly_gap
#print axioms cone_membership_iff
#print axioms four_extreme_rays_excluded
#print axioms strict_interior_witness
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPTargetCurvedCone
