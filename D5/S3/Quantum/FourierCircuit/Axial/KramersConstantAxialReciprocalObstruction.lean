/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersConstantAxialReciprocalObstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersConstantAxialReciprocalObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Basic.Real.Basic, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.LinearCombination, mathlib/module/Mathlib.Tactic.NormNum, mathlib/module/Mathlib.Tactic.FieldSimp, mathlib/module/Mathlib.Data.Fintype.Fin, mathlib/module/Mathlib.Tactic.FinCases]
   utility: none
   digest: Symmetric signed axial quartic identity and exact six-edge reciprocal product obstruction for four anchors. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Quantum.FourierCircuit.Axial.KramersConstantAxialReciprocalObstruction

/-- The common signed quartic of the unequal axial rotor branches, after
using the negative chirp parity to choose consistent signed square roots. -/
def axialGate (t u : ℝ) : ℝ :=
  9*t^2*u^2*(t^2+u^2-2)+3*(t^2+u^2)-2-9*t*u*(1-t^2)*(1-u^2)

private def c0 (E F G : ℝ) : ℝ :=
  -9*E^3*G+9*E^2*F^2+9*E^2*F+3*E^2+36*E*F*G+18*E*G-
    27*F^3-36*F^2-15*F-18*G^2-2
private def c1 (E F G : ℝ) : ℝ := -9*(F+1)*(E^3-3*E*F-E+3*G)
private def c2 (E F G : ℝ) : ℝ := 3*(3*E^2*F+3*E^2+3*E*G-9*F^2-12*F-4)

private theorem pair_remainder (t u r : ℝ) :
    let E := t+u+r
    let F := t*u+t*r+u*r
    let G := t*u*r
    axialGate t u=c0 E F G+c1 E F G*r+c2 E F G*r^2 := by
  simp only [axialGate,c0,c1,c2]
  ring

private theorem quadratic_zero (a b c x y z : ℝ)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : a+b*x+c*x^2=0) (hy : a+b*y+c*y^2=0)
    (hz : a+b*z+c*z^2=0) : a=0 ∧ b=0 ∧ c=0 := by
  have h1 : (x-y)*(b+c*(x+y))=0 := by linear_combination hx-hy
  have h2 : (x-z)*(b+c*(x+z))=0 := by linear_combination hx-hz
  have hh1 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy)
  have hh2 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz)
  have h3 : c*(y-z)=0 := by linear_combination hh1-hh2
  have hc := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hyz)
  rw [hc,zero_mul,add_zero] at hh1
  rw [hc,hh1,zero_mul,zero_mul,add_zero,add_zero] at hx
  exact ⟨hx,hh1,hc⟩

/-- Three distinct signed axial roots satisfying all three physical branch
quartics obey exact elementary-symmetric relations and the squared sum law. -/
theorem signed_triple_axial_identity (t u r : ℝ)
    (htu : t≠u) (htr : t≠r) (hur : u≠r)
    (h1 : axialGate t u=0) (h2 : axialGate t r=0) (h3 : axialGate u r=0) :
    3*(t^2+u^2+r^2)=4+9*t^2*u^2*r^2 := by
  let E := t+u+r
  let F := t*u+t*r+u*r
  let G := t*u*r
  have hr : c0 E F G+c1 E F G*r+c2 E F G*r^2=0 := by
    rw [←pair_remainder t u r]
    exact h1
  have hu : c0 E F G+c1 E F G*u+c2 E F G*u^2=0 := by
    have h := pair_remainder t r u
    rw [h2] at h
    have hE : t+r+u=E := by dsimp [E]; ring
    have hF : t*r+t*u+r*u=F := by dsimp [F]; ring
    have hG : t*r*u=G := by dsimp [G]; ring
    rw [hE,hF,hG] at h
    exact h.symm
  have ht : c0 E F G+c1 E F G*t+c2 E F G*t^2=0 := by
    have h := pair_remainder u r t
    rw [h3] at h
    have hE : u+r+t=E := by dsimp [E]; ring
    have hF : u*r+u*t+r*t=F := by dsimp [F]; ring
    have hG : u*r*t=G := by dsimp [G]; ring
    rw [hE,hF,hG] at h
    exact h.symm
  obtain ⟨hc0,hc1,hc2⟩ := quadratic_zero _ _ _ t u r htu htr hur ht hu hr
  have hf : F+1≠0 := by
    intro hh
    have hf1 : F= -1 := by linarith only [hh]
    have h0 := hc0
    have h2' := hc2
    rw [hf1] at h0 h2'
    unfold c0 at h0
    unfold c2 at h2'
    have hEG : 3*E*G=1 := by linarith only [h2']
    have hbad : -2-18*G^2=0 := by
      linear_combination h0+(3*E^2+6)*hEG
    nlinarith only [hbad,sq_nonneg G]
  have hK : E^3-3*E*F-E+3*G=0 := by
    unfold c1 at hc1
    exact (mul_eq_zero.mp hc1).resolve_left (mul_ne_zero (by norm_num) hf)
  have hsq : (E^2-3*F-2)^2=0 := by
    unfold c2 at hc2
    linear_combination E*hK-hc2/3
  have hEF : E^2-3*F-2=0 := by
    exact (mul_eq_zero.mp (by simpa [pow_two] using hsq)).elim id id
  have hEG : E+3*G=0 := by
    linear_combination hK-E*hEF
  have hEG2 : E^2=9*G^2 := by
    linear_combination (E-3*G)*hEG
  have hsum : t^2+u^2+r^2=E^2-2*F := by dsimp [E,F]; ring
  have hG2 : G^2=t^2*u^2*r^2 := by dsimp [G]; ring
  linear_combination 3*hsum+2*hEF+hEG2+9*hG2

private theorem anchor_factor_gt (t u r : ℝ)
    (ht : 0<t^2) (hu : 0<u^2) (hr : 0<r^2)
    (ht' : t^2<1) (hu' : u^2<1) (hr' : r^2<1)
    (hs : 3*(t^2+u^2+r^2)=4+9*t^2*u^2*r^2) :
    1<((1+3*t^2)/2)*((1+3*u^2)/2)*((1+3*r^2)/2) := by
  have hprod : 0<t^2*u^2*r^2 := mul_pos (mul_pos ht hu) hr
  have hcomp : 0≤(1-t^2)*(1-u^2)*(1-r^2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hu'.le)) (sub_nonneg.mpr hr'.le)
  have hpoly : 8*(((1+3*t^2)/2)*((1+3*u^2)/2)*((1+3*r^2)/2))=
      12*(t^2+u^2+r^2)-8+36*t^2*u^2*r^2+9*((1-t^2)*(1-u^2)*(1-r^2)) := by ring
  nlinarith only [hpoly,hs,hprod,hcomp]

private def sideFactor (v : Fin 4 → Fin 3 → ℝ) (i : Fin 4) (j : Fin 3) : ℝ :=
  (1+3*(v i j)^2)/2
private def anchorFactor (v : Fin 4 → Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  sideFactor v i 0*sideFactor v i 1*sideFactor v i 2

/-- The complete four-anchor six-edge reciprocal product obstruction after
the actual incident chirp branches have been reduced to the signed quartic.
Row coordinates list the other three vertices in increasing order. -/
theorem six_edge_reciprocal_no_go (v : Fin 4 → Fin 3 → ℝ)
    (hpos : ∀ i j, 0<(v i j)^2) (hunit : ∀ i j, (v i j)^2<1)
    (hdist : ∀ i, v i 0≠v i 1 ∧ v i 0≠v i 2 ∧ v i 1≠v i 2)
    (hgate : ∀ i, axialGate (v i 0) (v i 1)=0 ∧
      axialGate (v i 0) (v i 2)=0 ∧ axialGate (v i 1) (v i 2)=0)
    (h01 : (v 1 0)^2=(1-(v 0 0)^2)/(1+3*(v 0 0)^2))
    (h02 : (v 2 0)^2=(1-(v 0 1)^2)/(1+3*(v 0 1)^2))
    (h03 : (v 3 0)^2=(1-(v 0 2)^2)/(1+3*(v 0 2)^2))
    (h12 : (v 2 1)^2=(1-(v 1 1)^2)/(1+3*(v 1 1)^2))
    (h13 : (v 3 1)^2=(1-(v 1 2)^2)/(1+3*(v 1 2)^2))
    (h23 : (v 3 2)^2=(1-(v 2 2)^2)/(1+3*(v 2 2)^2)) : False := by
  have hrow (i : Fin 4) : 1<anchorFactor v i := by
    obtain ⟨hd1,hd2,hd3⟩ := hdist i
    obtain ⟨hg1,hg2,hg3⟩ := hgate i
    exact anchor_factor_gt _ _ _ (hpos i 0) (hpos i 1) (hpos i 2)
      (hunit i 0) (hunit i 1) (hunit i 2)
      (signed_triple_axial_identity _ _ _ hd1 hd2 hd3 hg1 hg2 hg3)
  have hedge (i j : Fin 4) (a b : Fin 3)
      (h : (v j b)^2=(1-(v i a)^2)/(1+3*(v i a)^2)) :
      sideFactor v i a*sideFactor v j b=1 := by
    have hp : 0<1+3*(v i a)^2 := by nlinarith only [hpos i a]
    unfold sideFactor
    rw [h]
    field_simp [hp.ne']
    ring
  have heq : anchorFactor v 0*anchorFactor v 1*anchorFactor v 2*anchorFactor v 3=1 := by
    calc
      _ = (sideFactor v 0 0*sideFactor v 1 0)*(sideFactor v 0 1*sideFactor v 2 0)*
        (sideFactor v 0 2*sideFactor v 3 0)*(sideFactor v 1 1*sideFactor v 2 1)*
        (sideFactor v 1 2*sideFactor v 3 1)*(sideFactor v 2 2*sideFactor v 3 2) := by
          unfold anchorFactor
          ring
      _=1 := by rw [hedge _ _ _ _ h01,hedge _ _ _ _ h02,hedge _ _ _ _ h03,
        hedge _ _ _ _ h12,hedge _ _ _ _ h13,hedge _ _ _ _ h23]; norm_num
  have hp01 : 1<anchorFactor v 0*anchorFactor v 1 := by
    nlinarith only [hrow 0,hrow 1,mul_pos (sub_pos.mpr (hrow 0)) (sub_pos.mpr (hrow 1))]
  have hp23 : 1<anchorFactor v 2*anchorFactor v 3 := by
    nlinarith only [hrow 2,hrow 3,mul_pos (sub_pos.mpr (hrow 2)) (sub_pos.mpr (hrow 3))]
  have hp : 1<(anchorFactor v 0*anchorFactor v 1)*(anchorFactor v 2*anchorFactor v 3) := by
    nlinarith only [hp01,hp23,mul_pos (sub_pos.mpr hp01) (sub_pos.mpr hp23)]
  rw [show (anchorFactor v 0*anchorFactor v 1)*(anchorFactor v 2*anchorFactor v 3)=
    anchorFactor v 0*anchorFactor v 1*anchorFactor v 2*anchorFactor v 3 by ring,heq] at hp
  exact (lt_irrefl (1:ℝ)) hp


/-- The actual physical branch sign multiplies the positive axial amplitudes. -/
def chirpGate (t u e : ℝ) : ℝ :=
  9*t^2*u^2*(t^2+u^2-2)+3*(t^2+u^2)-2+e*9*t*u*(1-t^2)*(1-u^2)

/-- Actual three chirp signs of product minus one admit one signed-root
gauge, and the six reciprocal physical side relations then contradict each
other. This is the full final finite algebraic obstruction after the written
unequal-rotor resultant and singular-sum exclusion. -/
theorem all_six_chirp_no_go (w e : Fin 4 → Fin 3 → ℝ)
    (hpos : ∀ i j, 0<(w i j)^2) (hunit : ∀ i j, (w i j)^2<1)
    (hdist : ∀ i, (w i 0)^2≠(w i 1)^2 ∧ (w i 0)^2≠(w i 2)^2 ∧ (w i 1)^2≠(w i 2)^2)
    (hesq : ∀ i j, (e i j)^2=1)
    (heparity : ∀ i, e i 0*e i 1*e i 2= -1)
    (hgate : ∀ i, chirpGate (w i 0) (w i 1) (e i 0)=0 ∧
      chirpGate (w i 0) (w i 2) (e i 1)=0 ∧ chirpGate (w i 1) (w i 2) (e i 2)=0)
    (h01 : (w 1 0)^2=(1-(w 0 0)^2)/(1+3*(w 0 0)^2))
    (h02 : (w 2 0)^2=(1-(w 0 1)^2)/(1+3*(w 0 1)^2))
    (h03 : (w 3 0)^2=(1-(w 0 2)^2)/(1+3*(w 0 2)^2))
    (h12 : (w 2 1)^2=(1-(w 1 1)^2)/(1+3*(w 1 1)^2))
    (h13 : (w 3 1)^2=(1-(w 1 2)^2)/(1+3*(w 1 2)^2))
    (h23 : (w 3 2)^2=(1-(w 2 2)^2)/(1+3*(w 2 2)^2)) : False := by
  let v : Fin 4 → Fin 3 → ℝ := fun i j => if j=0 then w i 0 else if j=1 then
    -e i 0*w i 1 else -e i 1*w i 2
  have hv0 (i : Fin 4) : v i 0=w i 0 := by simp [v]
  have hv1 (i : Fin 4) : v i 1= -e i 0*w i 1 := by simp [v]
  have hv2 (i : Fin 4) : v i 2= -e i 1*w i 2 := by simp [v]
  have hvsq (i : Fin 4) (j : Fin 3) : (v i j)^2=(w i j)^2 := by
    have h : j=0 ∨ j=1 ∨ j=2 := by
      fin_cases j <;> simp
    rcases h with rfl|rfl|rfl
    · rw [hv0]
    · rw [hv1,mul_pow,neg_sq,hesq,one_mul]
    · rw [hv2,mul_pow,neg_sq,hesq,one_mul]
  have hvgate (i : Fin 4) : axialGate (v i 0) (v i 1)=0 ∧
      axialGate (v i 0) (v i 2)=0 ∧ axialGate (v i 1) (v i 2)=0 := by
    obtain ⟨hg1,hg2,hg3⟩ := hgate i
    have hs : e i 0*e i 1= -e i 2 := by
      linear_combination (e i 2)*heparity i-e i 0*e i 1*hesq i 2
    refine ⟨?_,?_,?_⟩
    · unfold axialGate chirpGate at *
      rw [hvsq,hvsq,hv0,hv1]
      linear_combination hg1
    · unfold axialGate chirpGate at *
      rw [hvsq,hvsq,hv0,hv2]
      linear_combination hg2
    · unfold axialGate chirpGate at *
      rw [hvsq,hvsq,hv1,hv2]
      linear_combination hg3-9*w i 1*w i 2*(1-(w i 1)^2)*(1-(w i 2)^2)*hs
  have hvdist (i : Fin 4) : v i 0≠v i 1 ∧ v i 0≠v i 2 ∧ v i 1≠v i 2 := by
    obtain ⟨h1,h2,h3⟩ := hdist i
    constructor
    · intro h
      exact h1 (by rw [←hvsq i 0,←hvsq i 1,h])
    constructor
    · intro h
      exact h2 (by rw [←hvsq i 0,←hvsq i 2,h])
    · intro h
      exact h3 (by rw [←hvsq i 1,←hvsq i 2,h])
  apply six_edge_reciprocal_no_go v (fun i j => by rw [hvsq]; exact hpos i j)
    (fun i j => by rw [hvsq]; exact hunit i j) hvdist hvgate
  all_goals simp only [hvsq]
  all_goals assumption

end D5.S3.Quantum.FourierCircuit.Axial.KramersConstantAxialReciprocalObstruction
