/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorMomentTransport
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersAnchorMomentTransport
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual complementary Fourier components and cyclic anchor transports derive the mean and shape-sum constraints. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersAnchorShapeElimination

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

namespace D5.S3.Quantum.FourierCircuit.Axial.KramersAnchorMomentTransport
open KramersTripleVandermonde KramersCommonPhaseAutocorrelation KramersAnchorShapeElimination

private theorem two_modes_norms (u v t w : ℂ) (s : ℝ)
    (hw : w=⟨-1/2,s/2⟩) (hs : s^2=3) (hz : u+v+t=0) :
    let A := (u+v*conj w+t*w)/3
    let C := (u+v*w+t*conj w)/3
    Complex.normSq A+Complex.normSq C=(Complex.normSq u+Complex.normSq v+Complex.normSq t)/3 ∧
    (Complex.normSq A-Complex.normSq C)^2=
      (2*(Complex.normSq u*Complex.normSq v+Complex.normSq u*Complex.normSq t+
        Complex.normSq v*Complex.normSq t)-
        (Complex.normSq u)^2-(Complex.normSq v)^2-(Complex.normSq t)^2)/3 := by
  have ht : t = -u-v := by linear_combination hz
  subst t
  subst w
  dsimp only
  constructor
  · simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
    linear_combination (((u.re+2*v.re)^2+(u.im+2*v.im)^2)/18)*hs
  · have hd : Complex.normSq ((u+v*conj (⟨-1/2,s/2⟩:ℂ)+(-u-v)*(⟨-1/2,s/2⟩:ℂ))/3)-
        Complex.normSq ((u+v*(⟨-1/2,s/2⟩:ℂ)+(-u-v)*conj (⟨-1/2,s/2⟩:ℂ))/3)=
          2*s*(u.re*v.im-u.im*v.re)/3 := by
      simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
        Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
      ring
    rw [hd]
    simp [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
    linear_combination (4*(u.re*v.im-u.im*v.re)^2/9)*hs

private theorem component_moments (a : Fin 3 → ℂ) (w : ℂ) (s : ℝ)
    (hw : w=⟨-1/2,s/2⟩) (hs : s^2=3) (ha : cross a a=0) :
    let A := Complex.normSq (directedCubeCoefficient a w)
    let C := Complex.normSq (directedCubeCoefficient a (conj w))
    A+C=(profileMean a)^2-profileVariance a/6 ∧
    (A-C)^2=(profileMean a)^4-(profileMean a)^2*profileVariance a+
      4*profileMean a*profileSkew a-(profileVariance a)^2/12 := by
  let u := conj (a 1)*a 2
  let v := conj (a 2)*a 0
  let t := conj (a 0)*a 1
  have hz : u+v+t=0 := by
    have hh:=congrArg conj ha
    simp only [cross,map_add,map_mul,Complex.conj_conj,map_zero] at hh
    dsimp [u,v,t]; linear_combination hh
  obtain ⟨h1,h2⟩ := two_modes_norms u v t w s hw hs hz
  have hu : Complex.normSq u=Complex.normSq (a 1)*Complex.normSq (a 2) := by
    simp [u,Complex.normSq_mul,Complex.normSq_conj]
  have hv : Complex.normSq v=Complex.normSq (a 2)*Complex.normSq (a 0) := by
    simp [v,Complex.normSq_mul,Complex.normSq_conj]
  have ht : Complex.normSq t=Complex.normSq (a 0)*Complex.normSq (a 1) := by
    simp [t,Complex.normSq_mul,Complex.normSq_conj]
  dsimp only at h1 h2 ⊢
  have hA : (u+v*conj w+t*w)/3=directedCubeCoefficient a w := rfl
  have hC : (u+v*w+t*conj w)/3=directedCubeCoefficient a (conj w) := by
    simp [directedCubeCoefficient,u,v,t]
  rw [hA,hC,hu,hv,ht] at h1 h2
  constructor
  · unfold profileVariance profileMean
    linear_combination h1
  · unfold profileVariance profileSkew profileMean
    linear_combination h2

private theorem pair_moments (a b : Fin 3 → ℂ) (w : ℂ) (s : ℝ)
    (hw : w=⟨-1/2,s/2⟩) (hs : s^2=3)
    (ha : cross a a=0) (hb : cross b b=0)
    (hu : ∀ i, Complex.normSq (a i)+Complex.normSq (b i)=1) :
    let A := Complex.normSq (directedCubeCoefficient a w)
    let B := Complex.normSq (directedCubeCoefficient b w)
    let C := Complex.normSq (directedCubeCoefficient a (conj w))
    let D := Complex.normSq (directedCubeCoefficient b (conj w))
    profileOffset a=A+C-B-D ∧
    profileVariance a=3*(1-2*(A+B+C+D)+(profileOffset a)^2)/2 ∧
    (A-C)^2=(profileMean a)^4-(profileMean a)^2*profileVariance a+
      4*profileMean a*profileSkew a-(profileVariance a)^2/12 ∧
    (B-D)^2=(1-profileMean a)^4-(1-profileMean a)^2*profileVariance a-
      4*(1-profileMean a)*profileSkew a-(profileVariance a)^2/12 := by
  have h0 : Complex.normSq (b 0)=1-Complex.normSq (a 0) := by linarith [hu 0]
  have h1 : Complex.normSq (b 1)=1-Complex.normSq (a 1) := by linarith [hu 1]
  have h2 : Complex.normSq (b 2)=1-Complex.normSq (a 2) := by linarith [hu 2]
  have hm : profileMean b=1-profileMean a := by
    unfold profileMean; rw [h0,h1,h2]; ring
  have hv : profileVariance b=profileVariance a := by
    unfold profileVariance; rw [h0,h1,h2,hm]; ring
  have hsk : profileSkew b= -profileSkew a := by
    unfold profileSkew; rw [h0,h1,h2,hm]; ring
  obtain ⟨haa,had⟩ := component_moments a w s hw hs ha
  obtain ⟨hbb,hbd⟩ := component_moments b w s hw hs hb
  dsimp only at haa had hbb hbd ⊢
  rw [hm,hv,hsk] at hbd
  rw [hm,hv] at hbb
  refine ⟨?_,?_,had,?_⟩
  · unfold profileOffset
    linear_combination -haa+hbb
  · unfold profileOffset
    linear_combination 3*haa+3*hbb
  · linear_combination hbd

private theorem moment_sum (m k k1 k2 v v1 v2 mu t da db : ℝ)
    (hk : k=2*m-1)
    (hv : v=3*(1-2*t+k^2)/2)
    (hv1 : v1=3*(1-2*t+k1^2)/2)
    (hv2 : v2=3*(1-2*t+k2^2)/2)
    (hks : k1^2+k2^2=2*(da+db))
    (hda : da=m^4-m^2*v+4*m*mu-v^2/12)
    (hdb : db=(1-m)^4-(1-m)^2*v-4*(1-m)*mu-v^2/12) :
    v1+v2=3*(1-k^2)^2/8+(1-3*k^2)*v/2+12*k*mu-v^2/2 := by
  rw [hk] at hv ⊢
  linear_combination hv1+hv2-2*hv+(3/2)*hks+3*hda+3*hdb


/-- Sum of the four actual conjugate-cyclic mode squared norms at an anchor. -/
def modeMassSum (a b : Fin 3 → ℂ) (w : ℂ) : ℝ :=
  Complex.normSq (directedCubeCoefficient a w)+
  Complex.normSq (directedCubeCoefficient b w)+
  Complex.normSq (directedCubeCoefficient a (conj w))+
  Complex.normSq (directedCubeCoefficient b (conj w))

/-- The complete cyclic anchor transports on the literal component arrays
derive their common scalar moment normalization and the two shape-sum
transitions used by the normalized quartic. -/
theorem actual_three_anchor_moment_transitions
    (a a' b b' c c' : Fin 3 → ℂ) (w : ℂ) (s : ℝ)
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
    (hC3 : directedCubeCoefficient c' (conj w)=directedCubeCoefficient a' (conj w)) :
    let t := modeMassSum a a' w
    profileVariance a=3*(1-2*t+(profileOffset a)^2)/2 ∧
    profileVariance b=3*(1-2*t+(profileOffset b)^2)/2 ∧
    profileVariance c=3*(1-2*t+(profileOffset c)^2)/2 ∧
    profileVariance b+profileVariance c=
      3*(1-(profileOffset a)^2)^2/8+(1-3*(profileOffset a)^2)*profileVariance a/2+
      12*profileOffset a*profileSkew a-(profileVariance a)^2/2 ∧
    profileVariance a+profileVariance c=
      3*(1-(profileOffset b)^2)^2/8+(1-3*(profileOffset b)^2)*profileVariance b/2+
      12*profileOffset b*profileSkew b-(profileVariance b)^2/2 := by
  let A := Complex.normSq (directedCubeCoefficient a w)
  let B := Complex.normSq (directedCubeCoefficient a' w)
  let C := Complex.normSq (directedCubeCoefficient a (conj w))
  let D := Complex.normSq (directedCubeCoefficient a' (conj w))
  let t := modeMassSum a a' w
  obtain ⟨hkA,hvA,hdA,hdA'⟩ := pair_moments a a' w s hw hs ha ha' huA
  obtain ⟨hkB,hvB,hdB,hdB'⟩ := pair_moments b b' w s hw hs hb hb' huB
  obtain ⟨hkC,hvC,hdC,hdC'⟩ := pair_moments c c' w s hw hs hc hc' huC
  dsimp only at hkA hvA hdA hdA' hkB hvB hdB hdB' hkC hvC hdC hdC' ⊢
  simp only [hB0,hB1,hB2,hB3,Complex.normSq_conj] at hkB hvB hdB hdB'
  simp only [hC0,hC1,hC2,hC3,Complex.normSq_conj] at hkC hvC
  change profileOffset a=A+C-B-D at hkA
  change profileOffset b=C+B-A-D at hkB
  change profileOffset c=B+A-C-D at hkC
  change (A-C)^2=_ at hdA
  change (B-D)^2=_ at hdA'
  change (C-B)^2=_ at hdB
  change (A-D)^2=_ at hdB'
  have hVA : profileVariance a=3*(1-2*t+(profileOffset a)^2)/2 := hvA
  have hVB : profileVariance b=3*(1-2*t+(profileOffset b)^2)/2 := by
    change profileVariance b=3*(1-2*(C+A+B+D)+(profileOffset b)^2)/2 at hvB
    change profileVariance b=3*(1-2*(A+B+C+D)+(profileOffset b)^2)/2
    linear_combination hvB
  have hVC : profileVariance c=3*(1-2*t+(profileOffset c)^2)/2 := by
    change profileVariance c=3*(1-2*(B+C+A+D)+(profileOffset c)^2)/2 at hvC
    change profileVariance c=3*(1-2*(A+B+C+D)+(profileOffset c)^2)/2
    linear_combination hvC
  have hkSumA : (profileOffset b)^2+(profileOffset c)^2=2*((A-C)^2+(B-D)^2) := by
    rw [hkB,hkC]; ring
  have hkSumB : (profileOffset a)^2+(profileOffset c)^2=2*((C-B)^2+(A-D)^2) := by
    rw [hkA,hkC]; ring
  exact ⟨hVA,hVB,hVC,
    moment_sum (profileMean a) (profileOffset a) (profileOffset b) (profileOffset c)
      (profileVariance a) (profileVariance b) (profileVariance c) (profileSkew a) t
      ((A-C)^2) ((B-D)^2) rfl hVA hVB hVC hkSumA hdA hdA',
    moment_sum (profileMean b) (profileOffset b) (profileOffset a) (profileOffset c)
      (profileVariance b) (profileVariance a) (profileVariance c) (profileSkew b) t
      ((C-B)^2) ((A-D)^2) rfl hVB hVA hVC hkSumB hdB hdB'⟩

/-- The actual complete component transport implies the normalized shape
quartic without separately assuming either offset or shape-sum moment equation. -/
theorem actual_transported_shape_quartic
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
    (hab : profileVariance a/h ≠ profileVariance b/h) :
    let x := profileVariance a/h
    let y := profileVariance b/h
    let z := profileVariance c/h
    h*(128+27*R^3)=72*(x+y+z)*R-96*(x*y+x*z+y*z) ∧
      shapeQuartic (x+y+z) (x*y+x*z+y*z) (x*y*z) R=0 := by
  obtain ⟨hvA,hvB,_,hsA,hsB⟩ := actual_three_anchor_moment_transitions a a' b b' c c' w s
    hw hs ha ha' hb hb' hc hc' huA huB huC hB0 hB1 hB2 hB3 hC0 hC1 hC2 hC3
  have hkA : (profileOffset a)^2=2*profileVariance a/3-h*R+1 := by
    linear_combination -(2/3)*hvA+hR
  have hkB : (profileOffset b)^2=2*profileVariance b/3-h*R+1 := by
    linear_combination -(2/3)*hvB+hR
  exact actual_three_anchor_shape_quartic a b c w s h R hw hs ha hb hc hB0 hC2
    hh hd hab hkA hkB hsA hsB

#print axioms actual_three_anchor_moment_transitions
#print axioms actual_transported_shape_quartic

end D5.S3.Quantum.FourierCircuit.Axial.KramersAnchorMomentTransport
