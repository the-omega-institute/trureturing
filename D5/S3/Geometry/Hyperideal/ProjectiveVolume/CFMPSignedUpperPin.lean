/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSignedUpperPin
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSignedUpperPin
   mirror-E: none(waiver:signed-upper-metric-pinning)
   anchors: []
   utility: none
   digest: Actual selected upper interval monotonicity and signed comparison on literal owner rows. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSingletonTransversePin

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSignedUpperPin
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSingletonTransversePin
open D5.S3.Geometry.Hyperideal.ActualCornerTransport

private theorem decreasing_ratio (A B r s : ℝ) (hA : 0<A) (hB : 0<B)
    (hr : 1<r) (hrs : r<s) :
    (A+s*B)/(s^2-1) < (A+r*B)/(r^2-1) := by
  have hs : 1<s := lt_trans hr hrs
  have hrd : 0<r^2-1 := by nlinarith
  have hsd : 0<s^2-1 := by nlinarith
  apply (div_lt_div_iff₀ hsd hrd).2
  have h : 0<(s-r)*(A*(s+r)+B*(r*s+1)) := by positivity
  nlinarith [h]

private theorem scaled_D1 (r a d : ℝ) (hr : 1<r) :
    D1 r a d/(r^2-1)=1+(a^2+d^2+r*(2*a*d))/(r^2-1) := by
  have h : r^2-1≠0 := by nlinarith
  unfold D1
  field_simp [h]
  ring

private theorem normalized_sqrt_sq (r a b c d : ℝ) (hr : 1<r)
    (hD1 : 0<D1 r a d) (hD2 : 0<D2 r b c) :
    (Real.sqrt (D1 r a d*D2 r b c)/(r^2-1))^2 =
      (D1 r a d/(r^2-1))*(D2 r b c/(r^2-1)) := by
  rw [div_pow,Real.sq_sqrt (mul_pos hD1 hD2).le]
  have h : r^2-1≠0 := by nlinarith
  field_simp [h]

/-- The true selected upper endpoint strictly decreases in the other selected
opposite cosh, with the four positive transverse coshes fixed. -/
theorem upperOpp_selected_strictAnti (r s a b c d : ℝ)
    (hr : 1<r) (hrs : r<s) (ha : 1<a) (hb : 1<b) (hc : 1<c) (hd : 1<d) :
    upperOpp s a b c d < upperOpp r a b c d := by
  have hs : 1<s := lt_trans hr hrs
  have hrd : 0<r^2-1 := by nlinarith
  have hsd : 0<s^2-1 := by nlinarith
  obtain ⟨⟨hr1,hr2⟩,_,_⟩ := original_cosine_interface r a b 2 c d hr ha hb (by norm_num) hc hd
  obtain ⟨⟨hs1,hs2⟩,_,_⟩ := original_cosine_interface s a b 2 c d hs ha hb (by norm_num) hc hd
  have h1 : D1 s a d/(s^2-1) < D1 r a d/(r^2-1) := by
    rw [scaled_D1 s a d hs,scaled_D1 r a d hr]
    exact add_lt_add_right (decreasing_ratio (a^2+d^2) (2*a*d) r s (by positivity)
      (by positivity) hr hrs) 1
  have h2 : D2 s b c/(s^2-1) < D2 r b c/(r^2-1) := by
    change D1 s b c/(s^2-1) < D1 r b c/(r^2-1)
    rw [scaled_D1 s b c hs,scaled_D1 r b c hr]
    exact add_lt_add_right (decreasing_ratio (b^2+c^2) (2*b*c) r s (by positivity)
      (by positivity) hr hrs) 1
  have hprod := mul_lt_mul h1 h2.le (div_pos hs2 hsd) (div_pos hr1 hrd).le
  rw [←normalized_sqrt_sq s a b c d hs hs1 hs2,
      ←normalized_sqrt_sq r a b c d hr hr1 hr2] at hprod
  have hR : 0< Real.sqrt (D1 r a d*D2 r b c)/(r^2-1) :=
    div_pos (Real.sqrt_pos.2 (mul_pos hr1 hr2)) hrd
  have hS : 0< Real.sqrt (D1 s a d*D2 s b c)/(s^2-1) :=
    div_pos (Real.sqrt_pos.2 (mul_pos hs1 hs2)) hsd
  have hroot : Real.sqrt (D1 s a d*D2 s b c)/(s^2-1) <
      Real.sqrt (D1 r a d*D2 r b c)/(r^2-1) := by
    by_contra! h
    have := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hR.le hS.le)
    nlinarith
  have hlin := decreasing_ratio (a*b+c*d) (a*c+b*d) r s (by positivity)
    (by positivity) hr hrs
  unfold upperOpp
  rw [add_div,add_div]
  simp only [N,mul_zero,sub_zero] at *
  rw [show a*b+c*d+s*a*c+s*b*d=(a*b+c*d)+s*(a*c+b*d) by ring,
      show a*b+c*d+r*a*c+r*b*d=(a*b+c*d)+r*(a*c+b*d) by ring]
  linarith

/-- The actual positive selected upper endpoint is jointly nondecreasing in all
four transverse coshes. -/
theorem upperOpp_transverse_mono (r a b c d A B C D : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (hc : 1<c) (hd : 1<d)
    (hA : a≤A) (hB : b≤B) (hC : c≤C) (hD : d≤D) :
    upperOpp r a b c d ≤ upperOpp r A B C D := by
  have hAA : 1<A := lt_of_lt_of_le ha hA
  have hBB : 1<B := lt_of_lt_of_le hb hB
  have hCC : 1<C := lt_of_lt_of_le hc hC
  have hDD : 1<D := lt_of_lt_of_le hd hD
  have hrd : 0<r^2-1 := by nlinarith
  obtain ⟨⟨h1,h2⟩,_,_⟩ := original_cosine_interface r a b 2 c d hr ha hb (by norm_num) hc hd
  have hd1 : D1 r a d≤D1 r A D := by
    unfold D1
    gcongr
  have hd2 : D2 r b c≤D2 r B C := by
    unfold D2
    gcongr
  have hn : N r a b 0 c d≤N r A B 0 C D := by
    simp only [N,mul_zero,sub_zero]
    gcongr
  have hs := Real.sqrt_le_sqrt (mul_le_mul hd1 hd2 h2.le (le_trans h1.le hd1))
  unfold upperOpp
  exact div_le_div_of_nonneg_right (add_le_add hn hs) hrd.le

/-- Strict transverse movement of the literal first side; symmetry provides
the other three positions. -/
theorem upperOpp_transverse_first_strictMono (r a A b c d : ℝ)
    (hr : 1<r) (ha : 1<a) (hA : a<A) (hb : 1<b) (hc : 1<c) (hd : 1<d) :
    upperOpp r a b c d < upperOpp r A b c d := by
  have hAA : 1<A := lt_trans ha hA
  have hrd : 0<r^2-1 := by nlinarith
  obtain ⟨⟨h1,h2⟩,_,_⟩ := original_cosine_interface r a b 2 c d hr ha hb (by norm_num) hc hd
  have hd1 : D1 r a d≤D1 r A d := by
    unfold D1
    gcongr
  have hn : N r a b 0 c d<N r A b 0 c d := by
    simp only [N,mul_zero,sub_zero]
    have h := mul_pos (sub_pos.mpr hA) (show 0<b+r*c by positivity)
    nlinarith
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hd1 h2.le)
  unfold upperOpp
  exact (div_lt_div_iff_of_pos_right hrd).2 (add_lt_add_of_lt_of_le hn hs)

/-- Actual ordinary packet interval with five signed coordinate comparisons.
It provides the finite upper bound used by signed owner-level propagation. -/
theorem actual_signed_selected_bound {T : Type*} (q : Pairing T)
    (x : GlobalEdge q→ℝ) (t : T) (j : Fin 6) (hpos : ∀ e, 1<x e)
    (hord : 0<deltaVec (fun k=>x (P q (t,k))))
    (r a b c d : ℝ) (hr : 1<r)
    (hside : let y := ownerFrame q x t j
      r≤y 0 ∧ y 1≤a ∧ y 2≤b ∧ y 4≤c ∧ y 5≤d) :
    x (P q (t,j)) < upperOpp r a b c d := by
  let y := ownerFrame q x t j
  have hp (k : Fin 6) : 1<y k := hpos _
  have hi := (actual_frame_interval q x t j hpos hord).2
  change x (P q (t,j))<upperOpp (y 0) (y 1) (y 2) (y 4) (y 5) at hi
  change r≤y 0 ∧ y 1≤a ∧ y 2≤b ∧ y 4≤c ∧ y 5≤d at hside
  obtain ⟨h0,h1,h2,h4,h5⟩ := hside
  have hm : upperOpp (y 0) (y 1) (y 2) (y 4) (y 5)≤upperOpp r (y 1) (y 2) (y 4) (y 5) := by
    rcases h0.eq_or_lt with h|h
    · rw [h]
    · exact (upperOpp_selected_strictAnti r (y 0) _ _ _ _ hr h (hp 1) (hp 2) (hp 4) (hp 5)).le
  exact hi.trans_le (hm.trans (upperOpp_transverse_mono r _ _ _ _ a b c d hr (hp 1) (hp 2)
    (hp 4) (hp 5) h1 h2 h4 h5))


/-- Scaling the two transverse slots incident to the same endpoint of the
selected target edge is strictly subhomogeneous for the true upper interval. -/
theorem upperOpp_endpoint_subhomogeneous (r a b c d l : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (hc : 1<c) (hd : 1<d) (hl : 1<l) :
    upperOpp r (l*a) b c (l*d) < l*upperOpp r a b c d := by
  have hrd : 0<r^2-1 := by nlinarith
  have hla : 1<l*a := by nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr ha)]
  have hld : 1<l*d := by nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hd)]
  obtain ⟨⟨h1,h2⟩,_,_⟩ := original_cosine_interface r a b 2 c d hr ha hb (by norm_num) hc hd
  obtain ⟨⟨hL,_⟩,_,_⟩ := original_cosine_interface r (l*a) b 2 c (l*d) hr hla hb (by norm_num) hc hld
  have hD : D1 r (l*a) (l*d)<l^2*D1 r a d := by
    unfold D1
    have hll : 0<l^2-1 := by nlinarith
    nlinarith [mul_pos hll hrd]
  have hprod := mul_lt_mul_of_pos_right hD h2
  have hs1 : 0<Real.sqrt (D1 r (l*a) (l*d)*D2 r b c) := Real.sqrt_pos.2 (mul_pos hL h2)
  have hs2 : 0<Real.sqrt (D1 r a d*D2 r b c) := Real.sqrt_pos.2 (mul_pos h1 h2)
  have hsq1 := Real.sq_sqrt (mul_pos hL h2).le
  have hsq2 := Real.sq_sqrt (mul_pos h1 h2).le
  have hroot : Real.sqrt (D1 r (l*a) (l*d)*D2 r b c) <
      l*Real.sqrt (D1 r a d*D2 r b c) := by
    by_contra! he
    have h := mul_nonneg (sub_nonneg.mpr he) (show 0≤
      Real.sqrt (D1 r (l*a) (l*d)*D2 r b c) + l*Real.sqrt (D1 r a d*D2 r b c) by positivity)
    nlinarith [congrArg (fun y : ℝ=>l^2*y) hsq2]
  have hN : N r (l*a) b 0 c (l*d)=l*N r a b 0 c d := by simp [N]; ring
  unfold upperOpp
  rw [hN]
  calc
    _ < (l*(N r a b 0 c d+Real.sqrt (D1 r a d*D2 r b c)))/(r^2-1) := by
      apply (div_lt_div_iff_of_pos_right hrd).2
      linarith
    _ = _ := by ring

/-- The normalized selected endpoint is strictly decreasing under positive
common endpoint scaling once the scale is at least one. -/
theorem upperOpp_endpoint_normalized_strictAnti (r a b c d l m : ℝ)
    (hr : 1<r) (ha : 1<a) (hb : 1<b) (hc : 1<c) (hd : 1<d)
    (hl : 1≤l) (hlm : l<m) :
    upperOpp r (m*a) b c (m*d)/m < upperOpp r (l*a) b c (l*d)/l := by
  have hL : 0<l := by linarith
  have hM : 0<m := lt_trans hL hlm
  have hla : 1<l*a := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ha.le)]
  have hld : 1<l*d := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hd.le)]
  have hs : 1<m/l := (lt_div_iff₀ hL).2 (by linarith)
  have h := upperOpp_endpoint_subhomogeneous r (l*a) b c (l*d) (m/l) hr hla hb hc hld hs
  have he : m/l*(l*a)=m*a := by field_simp
  have he' : m/l*(l*d)=m*d := by field_simp
  rw [he,he'] at h
  apply (div_lt_div_iff₀ hM hL).2
  have hmul := mul_lt_mul_of_pos_right h hL
  have heq : (m/l)*upperOpp r (l*a) b c (l*d)*l =
      upperOpp r (l*a) b c (l*d)*m := by field_simp
  rw [heq] at hmul
  exact hmul

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSignedUpperPin
