/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPCappedConductance
   mirror-E: none(waiver:exact-boundary-certificate)
   anchors: []
   utility: none
   digest: Exact capped two-apex conductance scalar optimization and conic hypograph. -/
import D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPConductanceCollision
set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPCappedConductance
open D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPConductanceCollision

/-- The remaining routes have total conductance s. -/
noncomputable def splitCost (a s t : ℝ) : ℝ := t^2/a+(1-t)^2/s

def capExcess (a b G : ℝ) : ℝ := max 0 (max (2*a-G) (2*b-G))

noncomputable def capConductance (a b G : ℝ) : ℝ := G-capExcess a b G ^ 2/G

theorem split_unconstrained_lower (a s t : ℝ) (ha : 0<a) (hs : 0<s) :
    1/(a+s) ≤ splitCost a s t := by
  have h := parallel_voltage_lower (1/a) (1/s) t (by positivity)
  have he : (1/a)*(1/s)/(1/a+1/s)=1/(a+s) := by
    field_simp
    ring
  rw [he] at h
  unfold splitCost
  convert h using 1; ring

theorem split_unconstrained_attained (a s : ℝ) (ha : 0<a) (hs : 0<s) :
    splitCost a s (a/(a+s)) = 1/(a+s) := by
  unfold splitCost
  field_simp
  ring

/-- When the first conductance dominates, the half-cap is optimal. -/
theorem split_half_lower (a s t : ℝ) (ha : 0<a) (hs : 0<s) (hdom : s ≤ a)
    (ht : t ≤ 1/2) :
    splitCost a s (1/2) ≤ splitCost a s t := by
  have hz : 0 ≤ (1/2-t)*(a-s+ (a+s)*(1/2-t)) := by
    apply mul_nonneg (by linarith)
    positivity
  unfold splitCost
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left (b := a*s) ?_ (by positivity)
  have he : a*s*(t^2/a+(1-t)^2/s-((1/2)^2/a+(1-1/2)^2/s)) =
      (1/2-t)*(a-s+(a+s)*(1/2-t)) := by
    field_simp
    ring
  rw [mul_comm, he]
  exact hz

theorem half_reciprocal (a s : ℝ) (ha : 0<a) (hs : 0<s) :
    1/splitCost a s (1/2)=4*a*s/(a+s) := by
  unfold splitCost
  field_simp
  ring

theorem half_conductance_identity (a s : ℝ) (h : 0<a+s) :
    (a+s)-(a-s)^2/(a+s)=4*a*s/(a+s) := by
  field_simp
  ring

theorem cap_inactive (a b G : ℝ) (ha : 2*a≤G) (hb : 2*b≤G) :
    capConductance a b G=G := by
  unfold capConductance capExcess
  rw [max_eq_left (max_le (by linarith) (by linarith))]
  simp

theorem cap_left_active (a b s : ℝ) (ha : s≤a) (hb : b≤s) (h : 0<a+s) :
    capConductance a b (a+s)=4*a*s/(a+s) := by
  unfold capConductance capExcess
  have hb' : 2*b-(a+s) ≤ 2*a-(a+s) := by linarith
  rw [max_eq_left hb', max_eq_right (by linarith : 0 ≤ 2*a-(a+s))]
  convert half_conductance_identity a s h using 1; ring

theorem cap_symmetric (a b G : ℝ) :
    capConductance a b G=capConductance b a G := by
  unfold capConductance capExcess
  rw [max_comm (2*a-G) (2*b-G)]

/-- Rotated quadratic hypograph, including total conductance zero. -/
theorem cap_hypograph (a b G x : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hab : a+b≤G) (_hx : 0≤x) :
    x≤capConductance a b G ↔
      ∃ z v : ℝ, 0≤z ∧ 2*a-G≤z ∧ 2*b-G≤z ∧ 0≤v ∧ z^2≤v*G ∧ x≤G-v := by
  have hG : 0≤G := by linarith
  have he : 0≤capExcess a b G := le_max_left _ _
  rcases hG.eq_or_lt with hzero | hpos
  · have hG0 : G=0 := hzero.symm
    have ha0 : a=0 := by linarith
    have hb0 : b=0 := by linarith
    subst G; subst a; subst b
    simp only [capConductance, capExcess, sub_zero, mul_zero, max_self]
    constructor
    · intro h
      exact ⟨0,0,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by simpa using h⟩
    · rintro ⟨z,v,hz,_,_,hv,_,h⟩
      linarith
  · constructor
    · intro hc
      refine ⟨capExcess a b G, capExcess a b G ^ 2/G, he, ?_, ?_, by positivity, ?_, hc⟩
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
      · rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
    · rintro ⟨z,v,hz,hza,hzb,hv,hq,hxv⟩
      have hle : capExcess a b G ≤ z := max_le hz (max_le hza hzb)
      have hsq : capExcess a b G ^ 2 ≤ z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg he hz)]
      have hv' : capExcess a b G ^ 2/G ≤ v := (div_le_iff₀ hpos).2 (le_trans hsq hq)
      unfold capConductance
      linarith

/-- The proportional allocation of the remaining half obeys the other cap. -/
theorem other_half_feasible (b s : ℝ) (hb : 0≤b) (hs : 0<s) (hbs : b≤s) :
    0≤b/(2*s) ∧ b/(2*s)≤1/2 := by
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0<2*s)).2
    linarith

theorem cap_lone_apex (a : ℝ) (ha : 0<a) :
    capConductance a 0 a=0 := by
  have h := cap_left_active a 0 0 (by positivity) le_rfl (by simpa using ha)
  simpa using h

theorem cap_all_disabled : capConductance 0 0 0=0 := by
  simp [capConductance, capExcess]

end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPCappedConductance
