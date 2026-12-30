/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersMinimalAnchorScale
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersMinimalAnchorScale
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual transported minimal-shape face forces a unique possible positive scale and strict other-shape product inequality. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersAnchorMomentTransport

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

namespace D5.S3.Quantum.FourierCircuit.Axial.KramersMinimalAnchorScale
open KramersTripleVandermonde KramersCommonPhaseAutocorrelation
open KramersAnchorShapeElimination KramersAnchorMomentTransport

def minimalShapeQuadratic (a b c R : ℝ) : ℝ :=
  let W := a+b+c
  let U := a*b+a*c+b*c
  36*(U-2*W*c)*R^2+96*(W*c^2+U*c)*R+128*(W-U*c^2)

private theorem minimal_root_rigid (a b c R : ℝ)
    (hc : 0<c) (hcube : c^3=2) (hca : c≤a) (hab : a≤b)
    (hR : 8*b/3<R) (hr : minimalShapeQuadratic a b c R=0) :
    (a-c)*(b-c)<3*c^2 ∧
      ∀ T : ℝ, 8*b/3<T → minimalShapeQuadratic a b c T=0 → T=R := by
  let W := a+b+c
  let U := a*b+a*c+b*c
  let L := 36*(U-2*W*c)
  let M := 96*(W*c^2+U*c)
  let N := 128*(W-U*c^2)
  let r0 := 8*b/3
  have ha : 0<a := hc.trans_le hca
  have hb : 0<b := ha.trans_le hab
  have hW : 0<W := add_pos (add_pos ha hb) hc
  have hU : 0<U := add_pos (add_pos (mul_pos ha hb) (mul_pos ha hc)) (mul_pos hb hc)
  have hM : 0<M := mul_pos (by norm_num)
    (add_pos (mul_pos hW (sq_pos_of_pos hc)) (mul_pos hU hc))
  have hr0 : 0<r0 := by dsimp [r0]; linarith
  have hR' : r0<R := hR
  have hRpos : 0<R := hr0.trans hR'
  change L*R^2+M*R+N=0 at hr
  have h0 : 0<L*r0^2+M*r0+N := by
    have he : L*r0^2+M*r0+N=128*(2*b^3*(a-c)+3*a*b*c^2-a+3*b+c) := by
      dsimp [L,M,N,r0,W,U]
      linear_combination (-128*a+128*b)*hcube
    rw [he]
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (pow_nonneg hb.le 3))
      (sub_nonneg.mpr hca)
    have h2 := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<3) ha) hb) (sq_pos_of_pos hc)
    linarith
  have hL : L<0 := by
    by_contra hn
    have hp := mul_nonneg (mul_nonneg (le_of_not_gt hn) (sub_nonneg.mpr hR'.le))
      (add_pos hRpos hr0).le
    have hq := mul_pos hM (sub_pos.mpr hR')
    have he : L*R^2+M*R+N-(L*r0^2+M*r0+N)=L*(R-r0)*(R+r0)+M*(R-r0) := by ring
    rw [hr] at he
    linarith
  constructor
  · change 36*(U-2*W*c)<0 at hL
    dsimp [U,W] at hL
    nlinarith
  · intro T hT ht
    change L*T^2+M*T+N=0 at ht
    by_contra hne
    have hz : (T-R)*(L*(T+R)+M)=0 := by linear_combination ht-hr
    have hsum := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
    have hprod : N=L*T*R := by linear_combination hr-R*hsum
    have hzero : L*r0^2+M*r0+N=L*(r0-T)*(r0-R) := by
      linear_combination r0*hsum+hprod
    have hn := mul_neg_of_neg_of_pos hL
      (mul_pos_of_neg_of_neg (sub_neg.mpr hT) (sub_neg.mpr hR'))
    rw [hzero] at h0
    have hcontr : L*(r0-T)*(r0-R)<0 := by
      simpa only [mul_assoc] using hn
    linarith

/-- The literal transported component data at a zero-skew first anchor
force the minimal-scale quadratic and its unique admissible candidate.
The positive full-support variance gap at the largest anchor remains an
explicit hypothesis, as does the normalization of the common parameter. -/
theorem actual_minimal_anchor_scale_rigid
    (a a' b b' c c' : Fin 3 → ℂ) (w : ℂ) (s h R : ℝ)
    (hw : w=⟨-1/2,s/2⟩) (hs : s^2=3)
    (ha : cross a a=0) (ha' : cross a' a'=0)
    (hb : cross b b=0) (hb' : cross b' b'=0)
    (hc : cross c c=0) (hc' : cross c' c'=0)
    (huA : ∀ i, Complex.normSq (a i)+Complex.normSq (a' i)=1)
    (huB : ∀ i, Complex.normSq (b i)+Complex.normSq (b' i)=1)
    (huC : ∀ i, Complex.normSq (c i)+Complex.normSq (c' i)=1)
    (hB0 : directedCubeCoefficient b w=conj (directedCubeCoefficient a (conj w)))
    (hB1 : directedCubeCoefficient b' w=conj (directedCubeCoefficient a w))
    (hB2 : directedCubeCoefficient b (conj w)=directedCubeCoefficient a' w)
    (hB3 : directedCubeCoefficient b' (conj w)=directedCubeCoefficient a' (conj w))
    (hC0 : directedCubeCoefficient c w=conj (directedCubeCoefficient a' w))
    (hC1 : directedCubeCoefficient c' w=directedCubeCoefficient a (conj w))
    (hC2 : directedCubeCoefficient c (conj w)=conj (directedCubeCoefficient a w))
    (hC3 : directedCubeCoefficient c' (conj w)=directedCubeCoefficient a' (conj w))
    (hh : 0<h) (hR : h*R=2-2*modeMassSum a a' w)
    (hd : h^3=(vandermonde (Complex.normSq (a 0)) (Complex.normSq (a 1))
      (Complex.normSq (a 2)))^2)
    (hzero : profileSkew a=0)
    (hab : profileVariance a/h < profileVariance b/h)
    (hbc : profileVariance b/h ≤ profileVariance c/h)
    (hgap : 0<1-(profileOffset c)^2-2*profileVariance c) :
    let x := profileVariance a/h
    let y := profileVariance b/h
    let z := profileVariance c/h
    x^3=2 ∧ 8*z/3<R ∧
    minimalShapeQuadratic y z x R=0 ∧ (y-x)*(z-x)<3*x^2 ∧
    ∀ T : ℝ, 8*z/3<T → minimalShapeQuadratic y z x T=0 → T=R := by
  let x := profileVariance a/h
  let y := profileVariance b/h
  let z := profileVariance c/h
  let W := x+y+z
  let U := x*y+x*z+y*z
  have hx : profileVariance a=h*x := by dsimp [x]; rw [mul_comm,div_mul_cancel₀ _ hh.ne']
  have hy : profileVariance b=h*y := by dsimp [y]; rw [mul_comm,div_mul_cancel₀ _ hh.ne']
  have hz : profileVariance c=h*z := by dsimp [z]; rw [mul_comm,div_mul_cancel₀ _ hh.ne']
  obtain ⟨hvA,_,hvC,hsA,_⟩ := actual_three_anchor_moment_transitions a a' b b' c c' w s
    hw hs ha ha' hb hb' hc hc' huA huB huC hB0 hB1 hB2 hB3 hC0 hC1 hC2 hC3
  obtain ⟨hScale,_⟩ := actual_transported_shape_quartic a a' b b' c c' w s h R
    hw hs ha ha' hb hb' hc hc' huA huB huC hB0 hB1 hB2 hB3 hC0 hC1 hC2 hC3
    hh hR hd hab.ne
  have hdisc : (vandermonde (Complex.normSq (a 0)) (Complex.normSq (a 1))
      (Complex.normSq (a 2)))^2=(profileVariance a)^3/2-27*(profileSkew a)^2 := by
    unfold vandermonde profileVariance profileSkew profileMean
    ring
  rw [←hd,hzero,hx] at hdisc
  have hxcube : x^3=2 := by
    have he : h^3*(x^3-2)=0 := by linear_combination -2*hdisc
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hh.ne'))
  have hxpos : 0<x := by
    by_contra hn
    have he := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (sq_nonneg x)
    nlinarith
  have hkA : (profileOffset a)^2=2*h*x/3-h*R+1 := by
    linear_combination -(2/3)*hvA+hR+(2/3)*hx
  have hkC : (profileOffset c)^2=2*h*z/3-h*R+1 := by
    linear_combination -(2/3)*hvC+hR+(2/3)*hz
  have hRpos : 8*z/3<R := by
    have he : h*(R-8*z/3)=1-(profileOffset c)^2-2*profileVariance c := by
      linear_combination hkC+2*hz
    have hp : 0<h*(R-8*z/3) := he ▸ hgap
    exact sub_pos.mp (pos_of_mul_pos_right hp hh.le)
  rw [hx,hy,hz,hkA,hzero] at hsA
  have hE : h*(4*x^2/3-R*x-3*R^2/8)+W=0 := by
    have he : h*(h*(4*x^2/3-R*x-3*R^2/8)+W)=0 := by
      dsimp [W]
      linear_combination hsA
    exact (mul_eq_zero.mp he).resolve_left hh.ne'
  have hquad : minimalShapeQuadratic y z x R=0 := by
    unfold minimalShapeQuadratic
    dsimp only
    change h*(4*x^2/3-R*x-3*R^2/8)+(x+y+z)=0 at hE
    change h*(128+27*R^3)=72*(x+y+z)*R-96*(x*y+x*z+y*z) at hScale
    linear_combination (128+27*R^3)*hE-(4*x^2/3-R*x-3*R^2/8)*hScale
  obtain ⟨hineq,huniq⟩ := minimal_root_rigid y z x R hxpos hxcube hab.le hbc hRpos hquad
  exact ⟨hxcube,hRpos,hquad,hineq,huniq⟩

#print axioms actual_minimal_anchor_scale_rigid
end D5.S3.Quantum.FourierCircuit.Axial.KramersMinimalAnchorScale
