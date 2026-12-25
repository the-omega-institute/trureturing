/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPUniformGenuineFloor
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPUniformGenuineFloor
   mirror-E: none(waiver:actual-genuine-determinant-floor)
   anchors: []
   utility: none
   digest: Literal owner allocation gives an explicit strictly positive actual Gram floor. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPGenuineFullTurnCollar
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform nondegeneracy from the actual finite genuine star allocation. -/

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPUniformGenuineFloor
open CFMPPhysicalCorner Real
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPGenuineFullTurnCollar
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPFullTurnFlatAlphabet
noncomputable section

/-- The actual exact root and nonroot allocations have a uniform
positive selected-error floor, regardless of the incoming error. The
maximum literal occurrence degree is checked on the actual owner rows. -/
theorem literal_selected_error_floor (i j : ℕ) (r : List ℕ)
    (hr : (i,j,r)∈CFMPMixedSplice.orbitRows)
    (E D : ℝ) (hE : 0<E) (hD : 0≤D) :
    let d : ℝ := 2*(r.length:ℝ)
    E/3040≤E/20 ∧
    E/3040≤(D+E/20)/(d-2) ∧
    E/3040≤(D+E/20)/2 ∧
    E/3040≤E/(20*(d-3)) ∧
    E/3040≤E/(10*(d-2)) := by
  have hmax :
      (CFMPMixedSplice.orbitRows.all fun (_,_,r) => decide (2*r.length≤154))=true := by decide
  have hminN : 6≤2*r.length := of_decide_eq_true
    (List.all_eq_true.mp CFMPMixedSplice.literalAllOwnersDegreeAtLeastSix (i,j,r) hr)
  have hmaxN : 2*r.length≤154 := of_decide_eq_true (List.all_eq_true.mp hmax (i,j,r) hr)
  let d : ℝ := 2*(r.length:ℝ)
  have hlo : 6≤d := by dsimp [d]; exact_mod_cast hminN
  have hhi : d≤154 := by dsimp [d]; exact_mod_cast hmaxN
  change E/3040≤E/20 ∧ E/3040≤(D+E/20)/(d-2) ∧ E/3040≤(D+E/20)/2 ∧
    E/3040≤E/(20*(d-3)) ∧ E/3040≤E/(10*(d-2))
  refine ⟨by linarith,?_,by linarith,?_,?_⟩
  · apply (le_div_iff₀ (show 0<d-2 by linarith)).2
    nlinarith only [hD,hE,mul_nonneg hE.le (show 0≤154-d by linarith)]
  · apply (le_div_iff₀ (show 0<20*(d-3) by linarith)).2
    nlinarith only [hE,mul_nonneg hE.le (show 0≤154-d by linarith)]
  · apply (le_div_iff₀ (show 0<10*(d-2) by linarith)).2
    nlinarith only [hE,mul_nonneg hE.le (show 0≤154-d by linarith)]

private theorem face_floor (x a b : ℝ) (hx : 5≤x) (ha : 5≤a) (hb : 5≤b) :
    324≤linkQ x a b := by
  have hx2 : (5:ℝ)^2≤x^2 := pow_le_pow_left₀ (by norm_num) hx _
  have ha2 : (5:ℝ)^2≤a^2 := pow_le_pow_left₀ (by norm_num) ha _
  have hb2 : (5:ℝ)^2≤b^2 := pow_le_pow_left₀ (by norm_num) hb _
  have hxa : (5:ℝ)*5≤x*a := mul_le_mul hx ha (by norm_num) (by linarith)
  have hxab : (5:ℝ)*5*5≤x*a*b :=
    mul_le_mul hxa hb (by norm_num) (by positivity)
  unfold linkQ
  nlinarith only [hx2,ha2,hb2,hxab]

private theorem coefficient_bound (x a b d e : ℝ)
    (hx : 5≤x) (hX : x≤28) (ha : 5≤a) (hb : 5≤b) (hd : 5≤d) (he : 5≤e) :
    sineCoeffSq x a b d e≤783/(324:ℝ)^2 := by
  have hq1 := face_floor x a b hx ha hb
  have hq2 := face_floor x d e hx hd he
  have hprod : (324:ℝ)^2≤linkQ x a b*linkQ x d e := by
    simpa [pow_two] using mul_le_mul hq1 hq2 (by norm_num : (0:ℝ)≤324) (by linarith)
  have hqpos : 0<linkQ x a b*linkQ x d e := by nlinarith
  have hnum : x^2-1≤783 := by
    have h := pow_le_pow_left₀ (show 0≤x by linarith) hX 2
    linarith
  unfold sineCoeffSq
  calc
    _ ≤ 783/(linkQ x a b*linkQ x d e) := div_le_div_of_nonneg_right hnum hqpos.le
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hprod

private theorem selected_gram_bound (x o a b d e E : ℝ)
    (hx : 5≤x) (hX : x≤28) (ha : 5≤a) (hb : 5≤b) (hd : 5≤d) (he : 5≤e)
    (hG : 0<gramMinus x o a b d e)
    (hs : Real.sin (E/3040)^2≤
      Real.sin (Real.arccos (linP x o a b d e /
        Real.sqrt (linkQ x a b*linkQ x d e)))^2) :
    (324:ℝ)^2/783*Real.sin (E/3040)^2≤gramMinus x o a b d e := by
  rw [actual_selected_sine_square x o a b d e
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hG.le] at hs
  have hc := coefficient_bound x a b d e hx hX ha hb hd he
  have h := hs.trans (mul_le_mul_of_nonneg_right hc hG.le)
  nlinarith only [h]

/-- An actual genuine packet with one selected-error floor has a
uniform strictly positive actual Gram lower bound, in its canonical
or any other selected slot. This uses the exact previous sine identity
and the protected physical slot angles, not a numerical approximation. -/
theorem actual_uniform_genuine_gram_floor (v : Fin 6→ℝ) (w p : Fin 6)
    (hg : GenuinePacket v) (E : ℝ) (hE : 0<E) (hEpi : E≤Real.pi/4)
    (hlo : E/3040≤roleError v w p) (hhi : roleError v w p≤E) :
    0<(324:ℝ)^2/783*Real.sin (E/3040)^2 ∧
    (324:ℝ)^2/783*Real.sin (E/3040)^2≤
      gramMinus (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have hf0 : 0<E/3040 := by positivity
  have hfpi : E/3040<Real.pi := by linarith [Real.pi_pos]
  have hsin0 : 0<Real.sin (E/3040) := Real.sin_pos_of_pos_of_lt_pi hf0 hfpi
  refine ⟨by positivity,?_⟩
  have hepi : roleError v w p≤Real.pi/2 := by linarith [Real.pi_pos]
  have hsin : Real.sin (E/3040)≤Real.sin (roleError v w p) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hepi hlo
  have hsq : Real.sin (E/3040)^2≤Real.sin (roleError v w p)^2 :=
    pow_le_pow_left₀ hsin0.le hsin _
  have hse : Real.sin (roleError v w p)=Real.sin (slotAngle v p) := by
    unfold roleError
    split <;> simp [Real.sin_pi_sub]
  rw [hse] at hsq
  have hv := hg.1
  have hG := hg.2.1
  obtain ⟨hs1,hs2,hs3,hs4,hs5⟩ :=
    gram_swap_property (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  fin_cases p
  · exact selected_gram_bound (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) E
      (hv 0).1 (hv 0).2 (hv 2).1 (hv 3).1 (hv 4).1 (hv 5).1 hG hsq
  · rw [hs1]
    exact selected_gram_bound (v 1) (v 0) (v 2) (v 4) (v 3) (v 5) E
      (hv 1).1 (hv 1).2 (hv 2).1 (hv 4).1 (hv 3).1 (hv 5).1 (by rwa [←hs1]) hsq
  · rw [hs2]
    exact selected_gram_bound (v 2) (v 5) (v 0) (v 3) (v 4) (v 1) E
      (hv 2).1 (hv 2).2 (hv 0).1 (hv 3).1 (hv 4).1 (hv 1).1 (by rwa [←hs2]) hsq
  · rw [hs3]
    exact selected_gram_bound (v 3) (v 4) (v 0) (v 2) (v 5) (v 1) E
      (hv 3).1 (hv 3).2 (hv 0).1 (hv 2).1 (hv 5).1 (hv 1).1 (by rwa [←hs3]) hsq
  · rw [hs4]
    exact selected_gram_bound (v 4) (v 3) (v 0) (v 5) (v 2) (v 1) E
      (hv 4).1 (hv 4).2 (hv 0).1 (hv 5).1 (hv 2).1 (hv 1).1 (by rwa [←hs4]) hsq
  · rw [hs5]
    exact selected_gram_bound (v 5) (v 2) (v 0) (v 4) (v 3) (v 1) E
      (hv 5).1 (hv 5).2 (hv 0).1 (hv 4).1 (hv 3).1 (hv 1).1 (by rwa [←hs5]) hsq

/-- The actual Gram-zero collar boundaries give the rational slope
denominator bounds used in the smooth outward difference argument.
This proves the exact algebraic bounds, not the implicit function or
the infinite contraction assertion. -/
theorem actual_boundary_slope_bounds (x z y : ℝ)
    (hx : 5≤x) (hX : x≤28)
    (hz : 5<z) (hZ : z<28) (hy : 5<y) (hY : y<28)
    (hwide : gramMinus x 28 z z z z=0)
    (hnarrow : gramMinus 28 28 x y y y=0) :
    4*z^2=27*(x-1) ∧ 27/(8*z)≤27/40 ∧
    y<18 ∧ 0<57+x-2*y ∧ (y+1)/(57+x-2*y)≤19/26 := by
  have hwfac : gramMinus x 28 z z z z=(x+1)*29*(4*z^2-27*(x-1)) := by
    unfold gramMinus; ring
  have hw : 4*z^2=27*(x-1) := by
    rw [hwfac] at hwide
    have h0 := (mul_eq_zero.mp hwide).resolve_left
      (mul_pos (show 0<x+1 by linarith) (by norm_num : (0:ℝ)<29)).ne'
    linarith
  have hfac : gramMinus 28 28 x y y y =
      -(-28^2-56*y+x*y-x-y^2-y+1)*(-28^2+56*y+x*y+x-y^2+y+1) := by
    unfold gramMinus
    ring
  have hneg : -28^2-56*y+x*y-x-y^2-y+1<0 := by
    have h := mul_le_mul_of_nonneg_right hX (show 0≤y by linarith)
    nlinarith only [h,hx,hy,sq_nonneg y]
  have hb : -28^2+56*y+x*y+x-y^2+y+1=0 := by
    rw [hfac] at hnarrow
    exact (mul_eq_zero.mp hnarrow).resolve_left (neg_pos.mpr hneg).ne'
  have hy18 : y<18 := by
    by_contra! h
    have hprod : 0≤(y-18)*(57+x-y-18) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hb,hprod,hx]
  have hden : 0<57+x-2*y := by linarith
  refine ⟨hw,?_,hy18,hden,?_⟩
  · apply (div_le_iff₀ (show 0<8*z by linarith)).2
    linarith
  · apply (div_le_iff₀ hden).2
    linarith

#print axioms literal_selected_error_floor
#print axioms actual_uniform_genuine_gram_floor
#print axioms actual_boundary_slope_bounds
end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPUniformGenuineFloor
