/- GID: D5/S3/Quantum/FourierCircuit/KramersDegenerateFourthAxes
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersDegenerateFourthAxes
   mirror-E: none(waiver:actual-degenerate-fourth-packet-axis-transport)
   anchors: []
   utility: none
   digest: Actual cubic and sixth-turn quaternionic transports exclude the repeated-swapped-axis degenerate fourth packet. -/
import D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Quaternion InnerProductSpace
noncomputable section
namespace D5.S3.Quantum.FourierCircuit.KramersDegenerateFourthAxes
open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel (inner_eq_components)
private abbrev H := ℍ[ℝ]

/-- The literal complex-axis quaternion phase. -/
def phase (a b : ℝ) : H := ⟨a,b,0,0⟩

/-- The actual phases of repeated swapped packet overlaps with the
zero-middle fourth packet, and between the repeated swapped pairs. -/
def cubicPhase : H := phase (-1/2) (Real.sqrt 3/2)
def sixthPhase : H := phase (Real.sqrt 3/2) (1/2)

/-- Orthogonality after both conjugate relative phases. -/
def bothTransport (q u v : H) : Prop :=
  ⟪u,q*v*star q⟫_ℝ=0 ∧ ⟪u,star q*v*q⟫_ℝ=0

private theorem phase_dot (a b : ℝ) (u v : H) (hu : u.re=0) :
    ⟪u,phase a b*v*star (phase a b)⟫_ℝ =
      (a^2+b^2)*u.imI*v.imI+
      (a^2-b^2)*(u.imJ*v.imJ+u.imK*v.imK)+
      2*a*b*(u.imK*v.imJ-u.imJ*v.imK) := by
  rw [inner_eq_components]
  simp [phase,hu,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  <;> ring

private theorem phase_star (a b : ℝ) : star (phase a b)=phase a (-b) := by
  ext <;> simp [phase,Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]

private theorem transport_equations (a b z : ℝ) (u v : H) (hu : u.re=0)
    (hn : a^2+b^2=1) (hz : a^2-b^2=z) (hab : a*b≠0)
    (h : bothTransport (phase a b) u v) :
    u.imI*v.imI+z*(u.imJ*v.imJ+u.imK*v.imK)=0 ∧
      u.imK*v.imJ-u.imJ*v.imK=0 := by
  obtain ⟨hp,hm⟩ := h
  rw [phase_dot a b u v hu,hn,hz,one_mul] at hp
  have he : a^2+(-b)^2=1 := by nlinarith only [hn]
  have hf : a^2-(-b)^2=z := by nlinarith only [hz]
  have hg : star (phase a (-b))=phase a b := by rw [phase_star,neg_neg]
  rw [phase_star a b,←hg,phase_dot a (-b) u v hu,he,hf,one_mul] at hm
  constructor
  · linear_combination (hp+hm)/2
  · have hh : (4*(a*b))*(u.imK*v.imJ-u.imJ*v.imK)=0 := by
      linear_combination hp-hm
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hab)

private theorem coordinate_obstruction (n0 n1 n2 b0 b1 b2 c0 c1 c2 : ℝ)
    (hn : n0^2+n1^2+n2^2=1) (hb : b0^2+b1^2+b2^2=1)
    (hc : c0^2+c1^2+c2^2=1)
    (hbd : 2*n0*b0-n1*b1-n2*b2=0)
    (hcd : 2*n0*c0-n1*c1-n2*c2=0)
    (hbx : n1*b2-n2*b1=0) (hcx : n1*c2-n2*c1=0)
    (hbc : 2*b0*c0+b1*c1+b2*c2=0)
    (hcross : b1*c2-b2*c1=0) : False := by
  have h01 : b0*c1-c0*b1=0 := by
    by_cases h : n1^2+n2^2=0
    · have hn1 : n1=0 := by
        have hh : n1^2=0 := by nlinarith [sq_nonneg n1,sq_nonneg n2]
        exact sq_eq_zero_iff.mp hh
      have hn2 : n2=0 := by
        have hh : n2^2=0 := by nlinarith [sq_nonneg n1,sq_nonneg n2]
        exact sq_eq_zero_iff.mp hh
      have hn0 : n0≠0 := by intro e; rw [e,hn1,hn2] at hn; norm_num at hn
      have hp : (2*n0)*b0=0 := by simpa [hn1,hn2] using hbd
      have hq : (2*n0)*c0=0 := by simpa [hn1,hn2] using hcd
      have hb0 := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) hn0)
      have hc0 := (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (by norm_num) hn0)
      simp [hb0,hc0]
    · have h1 : n1*(b0*c1-c0*b1)+n2*(b0*c2-c0*b2)=0 := by
        linear_combination c0*hbd-b0*hcd
      have h2 : n1*(b0*c2-c0*b2)-n2*(b0*c1-c0*b1)=0 := by
        linear_combination b0*hcx-c0*hbx
      have h3 : (n1^2+n2^2)*(b0*c1-c0*b1)=0 := by
        linear_combination n1*h1-n2*h2
      exact (mul_eq_zero.mp h3).resolve_left h
  have h02 : b0*c2-c0*b2=0 := by
    by_cases h : n1^2+n2^2=0
    · have hn1 : n1=0 := by
        have hh : n1^2=0 := by nlinarith [sq_nonneg n1,sq_nonneg n2]
        exact sq_eq_zero_iff.mp hh
      have hn2 : n2=0 := by
        have hh : n2^2=0 := by nlinarith [sq_nonneg n1,sq_nonneg n2]
        exact sq_eq_zero_iff.mp hh
      have hn0 : n0≠0 := by intro e; rw [e,hn1,hn2] at hn; norm_num at hn
      have hp : (2*n0)*b0=0 := by simpa [hn1,hn2] using hbd
      have hq : (2*n0)*c0=0 := by simpa [hn1,hn2] using hcd
      have hb0 := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) hn0)
      have hc0 := (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (by norm_num) hn0)
      simp [hb0,hc0]
    · have h1 : n1*(b0*c1-c0*b1)+n2*(b0*c2-c0*b2)=0 := by
        linear_combination c0*hbd-b0*hcd
      have h2 : n1*(b0*c2-c0*b2)-n2*(b0*c1-c0*b1)=0 := by
        linear_combination b0*hcx-c0*hbx
      have h3 : (n1^2+n2^2)*(b0*c2-c0*b2)=0 := by
        linear_combination n2*h1+n1*h2
      exact (mul_eq_zero.mp h3).resolve_left h
  have hL : (2*b0^2+b1^2+b2^2)*(2*c0^2+c1^2+c2^2) =
      (2*b0*c0+b1*c1+b2*c2)^2+
        2*(b0*c1-c0*b1)^2+2*(b0*c2-c0*b2)^2+(b1*c2-b2*c1)^2 := by ring
  rw [h01,h02,hbc,hcross] at hL
  have hbpos : 0<2*b0^2+b1^2+b2^2 := by nlinarith only [hb,sq_nonneg b0]
  have hcpos : 0<2*c0^2+c1^2+c2^2 := by nlinarith only [hc,sq_nonneg c0]
  have hpos := mul_pos hbpos hcpos
  norm_num at hL
  rcases hL with h|h
  · exact hbpos.ne' h
  · exact hcpos.ne' h

/-- Literal physical axis obstruction for the degenerate fourth packet:
its two repeated swapped-packet axes cannot satisfy both cubic-phase
transport tests with the fourth axis and both sixth-phase transports
with each other. The full sparse geometry supplies these hypotheses;
the endpoint does not assert unrestricted Kramers or MUB nonexistence. -/
theorem no_degenerate_fourth_axis_transport (n b c : H)
    (hnr : n.re=0) (hbr : b.re=0) (hcr : c.re=0)
    (hn : Quaternion.normSq n=1) (hb : Quaternion.normSq b=1)
    (hc : Quaternion.normSq c=1)
    (hbn : bothTransport cubicPhase b n) (hcn : bothTransport cubicPhase c n)
    (hbc : bothTransport sixthPhase c b) : False := by
  have hs : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have hs0 : 0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcu : ((-1/2:ℝ)^2)+(Real.sqrt 3/2)^2=1 := by nlinarith only [hs]
  have hcz : ((-1/2:ℝ)^2)-(Real.sqrt 3/2)^2= -1/2 := by nlinarith only [hs]
  have hsu : (Real.sqrt 3/2)^2+(1/2:ℝ)^2=1 := by nlinarith only [hs]
  have hsz : (Real.sqrt 3/2)^2-(1/2:ℝ)^2=1/2 := by nlinarith only [hs]
  have hcp : (-1/2:ℝ)*(Real.sqrt 3/2)≠0 :=
    mul_ne_zero (by norm_num) (ne_of_gt (by positivity))
  have hsp : (Real.sqrt 3/2)*(1/2:ℝ)≠0 := by positivity
  obtain ⟨hbd,hbx⟩ := transport_equations (-1/2) (Real.sqrt 3/2) (-1/2)
    b n hbr hcu hcz hcp hbn
  obtain ⟨hcd,hcx⟩ := transport_equations (-1/2) (Real.sqrt 3/2) (-1/2)
    c n hcr hcu hcz hcp hcn
  obtain ⟨hpair,hcross⟩ := transport_equations (Real.sqrt 3/2) (1/2) (1/2)
    c b hcr hsu hsz hsp hbc
  have hnn : n.imI^2+n.imJ^2+n.imK^2=1 := by simpa [Quaternion.normSq_def',hnr] using hn
  have hbb : b.imI^2+b.imJ^2+b.imK^2=1 := by simpa [Quaternion.normSq_def',hbr] using hb
  have hcc : c.imI^2+c.imJ^2+c.imK^2=1 := by simpa [Quaternion.normSq_def',hcr] using hc
  apply coordinate_obstruction n.imI n.imJ n.imK b.imI b.imJ b.imK
    c.imI c.imJ c.imK hnn hbb hcc
  · linear_combination 2*hbd
  · linear_combination 2*hcd
  · linear_combination hbx
  · linear_combination hcx
  · linear_combination 2*hpair
  · linear_combination hcross

#print axioms no_degenerate_fourth_axis_transport
end D5.S3.Quantum.FourierCircuit.KramersDegenerateFourthAxes
