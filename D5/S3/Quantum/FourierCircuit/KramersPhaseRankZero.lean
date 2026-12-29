/- GID: D5/S3/Quantum/FourierCircuit/KramersPhaseRankZero
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersPhaseRankZero
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Nonconstant positive row masses exclude zero coefficient rank in the literal shared-phase system. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersPhaseRankZero
open D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation

private theorem bilinear_three
    (L0 L1 L2 M0 M1 M2 X0 X1 X2 Y0 Y1 Y2 : ℂ)
    (hM0 : M0 ≠ 0)
    (hLX : L0*X0+L1*X1+L2*X2=0)
    (hLY : L0*Y0+L1*Y1+L2*Y2=0)
    (hMX : M0*X0+M1*X1+M2*X2=0)
    (hMY : M0*Y0+M1*Y1+M2*Y2=0) :
    (L1*M0=L0*M1 ∧ L2*M0=L0*M2) ∨
      (X0*Y2=Y0*X2 ∧ X1*Y2=Y1*X2) := by
  by_cases hz : X1*Y2-X2*Y1=0
  · right
    have hh : M0*(X0*Y2-Y0*X2)=0 := by
      linear_combination Y2*hMX-X2*hMY-M1*hz
    have h0 := (mul_eq_zero.mp hh).resolve_left hM0
    exact ⟨sub_eq_zero.mp h0, by linear_combination hz⟩
  · left
    have hx : (L1*M0-L0*M1)*X1+(L2*M0-L0*M2)*X2=0 := by
      linear_combination M0*hLX-L0*hMX
    have hy : (L1*M0-L0*M1)*Y1+(L2*M0-L0*M2)*Y2=0 := by
      linear_combination M0*hLY-L0*hMY
    have h1 : (L1*M0-L0*M1)*(X1*Y2-X2*Y1)=0 := by
      linear_combination Y2*hx-X2*hy
    have h2 : (L2*M0-L0*M2)*(X1*Y2-X2*Y1)=0 := by
      linear_combination X1*hy-Y1*hx
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hz),
      sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hz)⟩

private theorem cycle_equal_of_ratio
    (x0 x1 x2 v0 v1 v2 w0 w1 w2 : ℝ)
    (hw0 : 0<w0) (hw1 : 0<w1) (hw2 : 0<w2)
    (hd0 : v0-w0=x1-x0) (hd1 : v1-w1=x2-x1) (hd2 : v2-w2=x0-x2)
    (h1 : v1*w0=v0*w1) (h2 : v2*w0=v0*w2) : x0=x1 ∧ x1=x2 := by
  rcases le_total v0 w0 with h | h
  · have h1' : v1 ≤ w1 := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hw0
      have hq := mul_nonneg (sub_nonneg.mpr h) hw1.le
      nlinarith only [hp,hq,h1]
    have h2' : v2 ≤ w2 := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hw0
      have hq := mul_nonneg (sub_nonneg.mpr h) hw2.le
      nlinarith only [hp,hq,h2]
    constructor <;> linarith
  · have h1' : w1 ≤ v1 := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hw0
      have hq := mul_nonneg (sub_nonneg.mpr h) hw1.le
      nlinarith only [hp,hq,h1]
    have h2' : w2 ≤ v2 := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hw0
      have hq := mul_nonneg (sub_nonneg.mpr h) hw2.le
      nlinarith only [hp,hq,h2]
    constructor <;> linarith

private theorem paired_mass_const
    (a b : Fin 3 → ℂ) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (h1 : (b 1*a 2)*(a 0*b 1)=(b 0*a 1)*(a 1*b 2))
    (h2 : (b 2*a 0)*(a 0*b 1)=(b 0*a 1)*(a 2*b 0)) :
    Complex.normSq (a 0)=Complex.normSq (a 1) ∧
      Complex.normSq (a 1)=Complex.normSq (a 2) := by
  let x0 := Complex.normSq (a 0)
  let x1 := Complex.normSq (a 1)
  let x2 := Complex.normSq (a 2)
  let y0 := Complex.normSq (b 0)
  let y1 := Complex.normSq (b 1)
  let y2 := Complex.normSq (b 2)
  have hu0 : x0+y0=1 := hu 0
  have hu1 : x1+y1=1 := hu 1
  have hu2 : x2+y2=1 := hu 2
  have hw0 : 0<x0*y1 := mul_pos (Complex.normSq_pos.mpr (ha 0)) (Complex.normSq_pos.mpr (hb 1))
  have hw1 : 0<x1*y2 := mul_pos (Complex.normSq_pos.mpr (ha 1)) (Complex.normSq_pos.mpr (hb 2))
  have hw2 : 0<x2*y0 := mul_pos (Complex.normSq_pos.mpr (ha 2)) (Complex.normSq_pos.mpr (hb 0))
  have h1n := congrArg Complex.normSq h1
  have h2n := congrArg Complex.normSq h2
  simp only [Complex.normSq_mul] at h1n h2n
  exact cycle_equal_of_ratio x0 x1 x2 (y0*x1) (y1*x2) (y2*x0)
    (x0*y1) (x1*y2) (x2*y0) hw0 hw1 hw2
    (by linear_combination x1*hu0-x0*hu1)
    (by linear_combination x2*hu1-x1*hu2)
    (by linear_combination x0*hu2-x2*hu0) h1n h2n

private theorem both_cross_zero (U V : ℂ)
    (h1 : U.re+V.re=0) (h2 : V.im-U.im=0)
    (h3 : U.im+V.im=0) (h4 : U.re-V.re=0) : U=0 ∧ V=0 := by
  constructor <;> apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> linarith

/-- The actual four coefficient rows cannot all vanish unless an incident
component mass profile is constant, when all four arrays have nonzero
entries and both row pairs have unit total norm square. -/
theorem rank_zero_forces_constant_profile (a b c d : Fin 3 → ℂ)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hc : ∀ i, c i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hv : ∀ i, Complex.normSq (c i)+Complex.normSq (d i)=1)
    (hz : ∀ i : Bool × Bool, (phaseRow a b c d i).1=0 ∧ (phaseRow a b c d i).2.1=0) :
    (Complex.normSq (a 0)=Complex.normSq (a 1) ∧ Complex.normSq (a 1)=Complex.normSq (a 2)) ∨
    (Complex.normSq (c 0)=Complex.normSq (c 1) ∧ Complex.normSq (c 1)=Complex.normSq (c 2)) := by
  let f : Fin 3 → ℂ := fun i => conj (a i)*c i
  let g : Fin 3 → ℂ := fun i => b i*conj (d i)
  let h : Fin 3 → ℂ := fun i => conj (a i)*d i
  let k : Fin 3 → ℂ := fun i => -b i*conj (c i)
  have h00 := hz (false,false)
  have h01 := hz (false,true)
  have h10 := hz (true,false)
  have h11 := hz (true,true)
  change (cross g f).re+(cross f g).re=0 ∧ (cross f g).im-(cross g f).im=0 at h00
  change (cross g f).im+(cross f g).im=0 ∧ (cross g f).re-(cross f g).re=0 at h01
  change (cross k h).re+(cross h k).re=0 ∧ (cross h k).im-(cross k h).im=0 at h10
  change (cross k h).im+(cross h k).im=0 ∧ (cross k h).re-(cross h k).re=0 at h11
  obtain ⟨hgf,hfg⟩ := both_cross_zero (cross g f) (cross f g) h00.1 h00.2 h01.1 h01.2
  obtain ⟨hkh,hhk⟩ := both_cross_zero (cross k h) (cross h k) h10.1 h10.2 h11.1 h11.2
  have hfg' := congrArg (fun z : ℂ => conj z) hfg
  have hhk' := congrArg (fun z : ℂ => conj z) hhk
  let L0 := b 0*a 1
  let L1 := b 1*a 2
  let L2 := b 2*a 0
  let M0 := a 0*b 1
  let M1 := a 1*b 2
  let M2 := a 2*b 0
  let X0 := conj (d 0*c 1)
  let X1 := conj (d 1*c 2)
  let X2 := conj (d 2*c 0)
  let Y0 := conj (c 0*d 1)
  let Y1 := conj (c 1*d 2)
  let Y2 := conj (c 2*d 0)
  have hLX : L0*X0+L1*X1+L2*X2=0 := by
    dsimp [L0,L1,L2,X0,X1,X2]
    simp [cross,g,f,map_mul] at hgf
    simp only [map_mul]
    linear_combination hgf
  have hLY : L0*Y0+L1*Y1+L2*Y2=0 := by
    dsimp [L0,L1,L2,Y0,Y1,Y2]
    simp [cross,k,h,map_mul] at hkh
    simp only [map_mul]
    linear_combination -hkh
  have hMX : M0*X0+M1*X1+M2*X2=0 := by
    dsimp [M0,M1,M2,X0,X1,X2]
    simp [cross,h,k,map_mul,map_add,map_neg] at hhk'
    simp only [map_mul]
    linear_combination -hhk'
  have hMY : M0*Y0+M1*Y1+M2*Y2=0 := by
    dsimp [M0,M1,M2,Y0,Y1,Y2]
    simp [cross,f,g,map_mul,map_add] at hfg'
    simp only [map_mul]
    linear_combination hfg'
  have hM0 : M0≠0 := mul_ne_zero (ha 0) (hb 1)
  rcases bilinear_three L0 L1 L2 M0 M1 M2 X0 X1 X2 Y0 Y1 Y2
      hM0 hLX hLY hMX hMY with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl (paired_mass_const a b ha hb hu h1 h2)
  · right
    have h0' := congrArg (fun z : ℂ => conj z) h1
    have h1' := congrArg (fun z : ℂ => conj z) h2
    simp [X0,X1,X2,Y0,Y1,Y2,map_mul] at h0' h1'
    have hn : c 2*d 0≠0 := mul_ne_zero (hc 2) (hd 0)
    have h12 : (d 1*c 2)*(c 0*d 1)=(d 0*c 1)*(c 1*d 2) := by
      apply (mul_right_cancel₀ hn)
      linear_combination (c 0*d 1)*h1'-(c 1*d 2)*h0'
    have h20 : (d 2*c 0)*(c 0*d 1)=(d 0*c 1)*(c 2*d 0) := by
      linear_combination -h0'
    exact paired_mass_const c d hc hd hv h12 h20

/-- For two nonconstant full-support incident profiles, there is an
actual nonzero coefficient row in the shared-phase system. -/
theorem nonconstant_profile_nonzero_row (a b c d : Fin 3 → ℂ)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hc : ∀ i, c i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1)
    (hv : ∀ i, Complex.normSq (c i)+Complex.normSq (d i)=1)
    (hna : ¬ (Complex.normSq (a 0)=Complex.normSq (a 1) ∧
      Complex.normSq (a 1)=Complex.normSq (a 2)))
    (hnc : ¬ (Complex.normSq (c 0)=Complex.normSq (c 1) ∧
      Complex.normSq (c 1)=Complex.normSq (c 2))) :
    ∃ i : Bool × Bool, (phaseRow a b c d i).1≠0 ∨ (phaseRow a b c d i).2.1≠0 := by
  by_contra hn
  have hz : ∀ i : Bool × Bool, (phaseRow a b c d i).1=0 ∧ (phaseRow a b c d i).2.1=0 := by
    intro i
    constructor
    · by_contra h
      exact hn ⟨i,Or.inl h⟩
    · by_contra h
      exact hn ⟨i,Or.inr h⟩
  rcases rank_zero_forces_constant_profile a b c d ha hb hc hd hu hv hz with h | h
  · exact hna h
  · exact hnc h

#print axioms rank_zero_forces_constant_profile
#print axioms nonconstant_profile_nonzero_row

end D5.S3.Quantum.FourierCircuit.KramersPhaseRankZero
