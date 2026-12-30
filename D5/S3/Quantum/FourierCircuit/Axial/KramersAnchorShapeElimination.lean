/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact cubic and quartic eliminants on transported three-anchor component moments. -/
import D5.S3.Quantum.FourierCircuit.KramersTripleVandermonde

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

namespace D5.S3.Quantum.FourierCircuit.Axial.KramersAnchorShapeElimination
open KramersTripleVandermonde KramersCommonPhaseAutocorrelation

def profileMean (a : Fin 3 → ℂ) : ℝ :=
  (Complex.normSq (a 0)+Complex.normSq (a 1)+Complex.normSq (a 2))/3

def profileVariance (a : Fin 3 → ℂ) : ℝ :=
  (Complex.normSq (a 0)-profileMean a)^2+
  (Complex.normSq (a 1)-profileMean a)^2+
  (Complex.normSq (a 2)-profileMean a)^2

def profileSkew (a : Fin 3 → ℂ) : ℝ :=
  (Complex.normSq (a 0)-profileMean a)*
  (Complex.normSq (a 1)-profileMean a)*
  (Complex.normSq (a 2)-profileMean a)

def profileOffset (a : Fin 3 → ℂ) : ℝ := 2*profileMean a-1

def shapeQuartic (W U V R : ℝ) : ℝ :=
  (81*U^2-324*V*W+648*W)*R^4+
  (432*U*V-864*U-1728*W^2)*R^3+5184*U*W*R^2+
  (-3072*U^2-1536*V*W+3072*W)*R+2048*U*V-4096*U+1024*W^2

private theorem profile_discriminant (a : Fin 3 → ℂ) :
    (vandermonde (Complex.normSq (a 0)) (Complex.normSq (a 1))
      (Complex.normSq (a 2)))^2 = (profileVariance a)^3/2-27*(profileSkew a)^2 := by
  unfold vandermonde profileVariance profileSkew profileMean
  ring

private theorem anchor_root (x k m v h q W : ℝ)
    (hv : v=h*x)
    (hk : k^2=2*h*x/3-q+1)
    (hm : 27*m^2=h^3*(x^3/2-1))
    (hs : h*W-v = 3*(1-k^2)^2/8+(1-3*k^2)*v/2+12*k*m-v^2/2) :
    (4*h^2*x^2/3-q*h*x+W*h-3*q^2/8)^2-
      (16/3)*h^3*(2*h*x/3-q+1)*(x^3/2-1)=0 := by
  rw [hv,hk] at hs
  have hE : 4*h^2*x^2/3-q*h*x+W*h-3*q^2/8=12*k*m := by
    linear_combination hs
  rw [hE,←hk]
  linear_combination (16/3)*k^2*hm

private theorem cubic_remainder (x h q a b c : ℝ)
    (hx : x=a ∨ x=b ∨ x=c)
    (hroot : (4*h^2*x^2/3-q*h*x+(a+b+c)*h-3*q^2/8)^2-
      (16/3)*h^3*(2*h*x/3-q+1)*(x^3/2-1)=0) :
    (h*(-72*(a+b+c)*h*q+128*h^3+27*q^3)/36+
      8*h^3*(a*b+a*c+b*c)/3)*x+
    ((a+b+c)^2*h^2-3*(a+b+c)*h*q^2/4-16*h^3*q/3+
      16*h^3/3+9*q^4/64-8*h^3*(a*b*c)/3)=0 := by
  rcases hx with rfl|rfl|rfl <;> linear_combination hroot

private theorem quartic_from_cubic (a b c h R : ℝ)
    (hh : 0<h) (hab : a≠b)
    (ha : (4*h^2*a^2/3-(h*R)*h*a+(a+b+c)*h-3*(h*R)^2/8)^2-
      (16/3)*h^3*(2*h*a/3-h*R+1)*(a^3/2-1)=0)
    (hb : (4*h^2*b^2/3-(h*R)*h*b+(a+b+c)*h-3*(h*R)^2/8)^2-
      (16/3)*h^3*(2*h*b/3-h*R+1)*(b^3/2-1)=0) :
    h*(128+27*R^3)=72*(a+b+c)*R-96*(a*b+a*c+b*c) ∧
      shapeQuartic (a+b+c) (a*b+a*c+b*c) (a*b*c) R=0 := by
  let W := a+b+c
  let U := a*b+a*c+b*c
  let V := a*b*c
  let L := h*(-72*W*h*(h*R)+128*h^3+27*(h*R)^3)/36+8*h^3*U/3
  let M := W^2*h^2-3*W*h*(h*R)^2/4-16*h^3*(h*R)/3+16*h^3/3+
    9*(h*R)^4/64-8*h^3*V/3
  have h1 : L*a+M=0 := cubic_remainder a h (h*R) a b c (Or.inl rfl) ha
  have h2 : L*b+M=0 := cubic_remainder b h (h*R) a b c (Or.inr (Or.inl rfl)) hb
  have hL : L=0 := by
    have he : L*(a-b)=0 := by linear_combination h1-h2
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hab)
  have hM : M=0 := by simpa [hL] using h1
  let D := 128+27*R^3
  let N := 72*W*R-96*U
  let A := 9*R^4/64-16*R/3
  let B := -3*W*R^2/4-8*V/3+16/3
  have hH : h*D-N=0 := by
    have he : h^3*(h*D-N)=0 := by
      dsimp [D,N,L] at *
      linear_combination 36*hL
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hh.ne')
  have hG : A*h^2+B*h+W^2=0 := by
    have he : h^2*(A*h^2+B*h+W^2)=0 := by
      dsimp [A,B,M] at *
      linear_combination hM
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hh.ne')
  have hP : shapeQuartic W U V R=0 := by
    have hp : 16*shapeQuartic W U V R=0 := by
      unfold shapeQuartic
      dsimp [D,N,A,B] at hH hG
      linear_combination (128+27*R^3)^2*hG-
        ((9*R^4/64-16*R/3)*((128+27*R^3)*h+(72*W*R-96*U))+
          (-3*W*R^2/4-8*V/3+16/3)*(128+27*R^3))*hH
    linarith
  exact ⟨sub_eq_zero.mp hH,hP⟩

/-- The actual transported discriminants and literal moment identities
force the same exact quartic for a normalized face. The sum-transition and
offset equations are explicit hypotheses; no complex-lift existence follows. -/
theorem actual_three_anchor_shape_quartic
    (a b c : Fin 3 → ℂ) (w : ℂ) (s h R : ℝ)
    (hw : w=⟨-1/2,s/2⟩) (hs : s^2=3)
    (ha : cross a a=0) (hb : cross b b=0) (hc : cross c c=0)
    (hB : directedCubeCoefficient b w=conj (directedCubeCoefficient a (conj w)))
    (hC : directedCubeCoefficient c (conj w)=conj (directedCubeCoefficient a w))
    (hh : 0<h)
    (hd : h^3=(vandermonde (Complex.normSq (a 0)) (Complex.normSq (a 1))
      (Complex.normSq (a 2)))^2)
    (hab : profileVariance a/h ≠ profileVariance b/h)
    (hkA : (profileOffset a)^2=2*profileVariance a/3-h*R+1)
    (hkB : (profileOffset b)^2=2*profileVariance b/3-h*R+1)
    (hsA : profileVariance b+profileVariance c=
      3*(1-(profileOffset a)^2)^2/8+(1-3*(profileOffset a)^2)*profileVariance a/2+
        12*profileOffset a*profileSkew a-(profileVariance a)^2/2)
    (hsB : profileVariance a+profileVariance c=
      3*(1-(profileOffset b)^2)^2/8+(1-3*(profileOffset b)^2)*profileVariance b/2+
        12*profileOffset b*profileSkew b-(profileVariance b)^2/2) :
    let x := profileVariance a/h
    let y := profileVariance b/h
    let z := profileVariance c/h
    h*(128+27*R^3)=72*(x+y+z)*R-96*(x*y+x*z+y*z) ∧
      shapeQuartic (x+y+z) (x*y+x*z+y*z) (x*y*z) R=0 := by
  let x := profileVariance a/h
  let y := profileVariance b/h
  let z := profileVariance c/h
  have hx : profileVariance a=h*x := by dsimp [x]; rw [mul_comm,div_mul_cancel₀ _ hh.ne']
  have hy : profileVariance b=h*y := by dsimp [y]; rw [mul_comm,div_mul_cancel₀ _ hh.ne']
  have hz : profileVariance c=h*z := by dsimp [z]; rw [mul_comm,div_mul_cancel₀ _ hh.ne']
  have hv := three_anchor_vandermonde a b c w s hw hs ha hb hc hB hC
  have hda := profile_discriminant a
  have hdb := profile_discriminant b
  rw [←hd,hx] at hda
  rw [←hv.1,←hd,hy] at hdb
  have hmA : 27*(profileSkew a)^2=h^3*(x^3/2-1) := by linear_combination hda
  have hmB : 27*(profileSkew b)^2=h^3*(y^3/2-1) := by linear_combination hdb
  have hma : (profileOffset a)^2=2*h*x/3-h*R+1 := by linear_combination hkA+(2/3)*hx
  have hmb : (profileOffset b)^2=2*h*y/3-h*R+1 := by linear_combination hkB+(2/3)*hy
  have hsa : h*(x+y+z)-profileVariance a=
      3*(1-(profileOffset a)^2)^2/8+(1-3*(profileOffset a)^2)*profileVariance a/2+
        12*profileOffset a*profileSkew a-(profileVariance a)^2/2 := by
    linear_combination hsA-hx-hy-hz
  have hsb : h*(x+y+z)-profileVariance b=
      3*(1-(profileOffset b)^2)^2/8+(1-3*(profileOffset b)^2)*profileVariance b/2+
        12*profileOffset b*profileSkew b-(profileVariance b)^2/2 := by
    linear_combination hsB-hx-hy-hz
  exact quartic_from_cubic x y z h R hh hab
    (anchor_root x (profileOffset a) (profileSkew a) (profileVariance a)
      h (h*R) (x+y+z) hx hma hmA hsa)
    (anchor_root y (profileOffset b) (profileSkew b) (profileVariance b)
      h (h*R) (x+y+z) hy hmb hmB hsb)


private theorem positive_quartic_three_roots (A B C D E p q r : ℝ)
    (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (hD : 0<D) (hE : 0<E)
    (h1 : A*p^4+B*p^3+C*p^2+D*p+E=0)
    (h2 : A*q^4+B*q^3+C*q^2+D*q+E=0)
    (h3 : A*r^4+B*r^3+C*r^2+D*r+E=0) : 0<B ∧ C<0 := by
  let S := p+q+r
  let P := p*q+p*r+q*r
  let Q := p*q*r
  let L := B+A*S
  let J := C-A*P+L*S
  let K := D-L*P+A*Q
  let T := E+L*Q
  have hJ1 : J*p^2+K*p+T=0 := by
    dsimp [J,K,T,L,S,P,Q]; linear_combination h1
  have hJ2 : J*q^2+K*q+T=0 := by
    dsimp [J,K,T,L,S,P,Q]; linear_combination h2
  have hJ3 : J*r^2+K*r+T=0 := by
    dsimp [J,K,T,L,S,P,Q]; linear_combination h3
  have hf1 : (p-q)*(J*(p+q)+K)=0 := by linear_combination hJ1-hJ2
  have hf2 : (p-r)*(J*(p+r)+K)=0 := by linear_combination hJ1-hJ3
  have hf1' := (mul_eq_zero.mp hf1).resolve_left (sub_ne_zero.mpr hpq)
  have hf2' := (mul_eq_zero.mp hf2).resolve_left (sub_ne_zero.mpr hpr)
  have hJ : J=0 := by
    have hz : J*(q-r)=0 := by linear_combination hf1'-hf2'
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hqr)
  have hK : K=0 := by simpa [hJ] using hf1'
  have hT : T=0 := by simpa [hJ,hK] using hJ1
  have hS : 0<S := add_pos (add_pos hp hq) hr
  have hP : 0<P := add_pos (add_pos (mul_pos hp hq) (mul_pos hp hr)) (mul_pos hq hr)
  have hQ : 0<Q := mul_pos (mul_pos hp hq) hr
  have hL : L<0 := by
    by_contra hn
    have hh := mul_nonneg (le_of_not_gt hn) hQ.le
    change E+L*Q=0 at hT
    linarith
  have hA : A<0 := by
    by_contra hn
    have hh := mul_nonneg (le_of_not_gt hn) hQ.le
    have hh' := mul_neg_of_neg_of_pos hL hP
    change D-L*P+A*Q=0 at hK
    linarith
  have hPS : Q<P*S := by
    dsimp [P,S,Q]
    nlinarith [mul_pos (sq_pos_of_pos hp) hq,mul_pos (sq_pos_of_pos hp) hr,
      mul_pos hp (sq_pos_of_pos hq),mul_pos (mul_pos hp hq) hr,
      mul_pos hp (sq_pos_of_pos hr),mul_pos (sq_pos_of_pos hq) hr,
      mul_pos hq (sq_pos_of_pos hr)]
  have hPP : Q*S<P^2 := by
    dsimp [P,Q,S]
    nlinarith [mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos hq),
      mul_pos (sq_pos_of_pos hp) (mul_pos hq hr),
      mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos hr),
      mul_pos (mul_pos hp (sq_pos_of_pos hq)) hr,
      mul_pos (mul_pos hp hq) (sq_pos_of_pos hr),
      mul_pos (sq_pos_of_pos hq) (sq_pos_of_pos hr)]
  have hBp : 0<B*P := by
    have hd : B*P=D-A*(P*S-Q) := by
      change D-L*P+A*Q=0 at hK
      dsimp [L] at hK
      linear_combination -hK
    rw [hd]
    have hh := mul_neg_of_neg_of_pos hA (sub_pos.mpr hPS)
    linarith
  have hCp : C*P<0 := by
    have he : C*P=A*(P^2-Q*S)-D*S := by
      change C-A*P+L*S=0 at hJ
      change D-L*P+A*Q=0 at hK
      linear_combination P*hJ+S*hK
    rw [he]
    have hh := mul_neg_of_neg_of_pos hA (sub_pos.mpr hPP)
    have hh' := mul_pos hD hS
    linarith
  exact ⟨pos_of_mul_pos_left hBp hP.le,neg_of_mul_neg_left hCp hP.le⟩

/-- The normalized shape quartic has at most two distinct roots in its
positive-scale interval. A direct factor argument excludes a third root,
including leading-coefficient drops, without numerical root isolation. -/
theorem shape_quartic_no_three_scales (a b c R T Z : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hV : 2≤a*b*c)
    (hRT : R≠T) (hRZ : R≠Z) (hTZ : T≠Z)
    (hR : 4*(a*b+a*c+b*c)<3*(a+b+c)*R)
    (hT : 4*(a*b+a*c+b*c)<3*(a+b+c)*T)
    (hZ : 4*(a*b+a*c+b*c)<3*(a+b+c)*Z)
    (hr : shapeQuartic (a+b+c) (a*b+a*c+b*c) (a*b*c) R=0)
    (ht : shapeQuartic (a+b+c) (a*b+a*c+b*c) (a*b*c) T=0)
    (hz : shapeQuartic (a+b+c) (a*b+a*c+b*c) (a*b*c) Z=0) : False := by
  let W := a+b+c
  let U := a*b+a*c+b*c
  let V := a*b*c
  let A := 81*(U^2-4*V*W+8*W)
  let AA := U^3-3*U*V*W+6*U*W-4*W^3
  let BB := U^3-2*U*V*W+4*U*W-2*W^3
  let B := 1296*AA
  let C := 7776*U*BB
  let D := 20736*(U^3+2*W^3)*(U^2-V*W+2*W)
  let E := 20736*(U^3+2*W^3)^2
  let p := 3*W*R-4*U
  let q := 3*W*T-4*U
  let r := 3*W*Z-4*U
  have hW : 0<W := add_pos (add_pos ha hb) hc
  have hU : 0<U := add_pos (add_pos (mul_pos ha hb) (mul_pos ha hc)) (mul_pos hb hc)
  have hUW : 0<U^3+2*W^3 := add_pos (pow_pos hU _) (mul_pos (by norm_num) (pow_pos hW _))
  have hUV : 0<U^2-V*W+2*W := by
    dsimp [U,V,W]
    nlinarith [sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (b*c),
      mul_pos (mul_pos ha hb) (sq_pos_of_pos hc),
      mul_pos (mul_pos ha hc) (sq_pos_of_pos hb),
      mul_pos (mul_pos hb hc) (sq_pos_of_pos ha)]
  have hD : 0<D := mul_pos (mul_pos (by norm_num) hUW) hUV
  have hE : 0<E := mul_pos (by norm_num) (sq_pos_of_pos hUW)
  have hp : 0<p := sub_pos.mpr hR
  have hq : 0<q := sub_pos.mpr hT
  have hhrr : 0<r := sub_pos.mpr hZ
  have inj (x y : ℝ) (hne : x≠y) : 3*W*x-4*U≠3*W*y-4*U := by
    intro he
    have he' : (3*W)*(x-y)=0 := by linear_combination he
    exact (sub_ne_zero.mpr hne) ((mul_eq_zero.mp he').resolve_left
      (mul_ne_zero (by norm_num) hW.ne'))
  have hshift (x : ℝ) :
      A*(3*W*x-4*U)^4+B*(3*W*x-4*U)^3+C*(3*W*x-4*U)^2+
        D*(3*W*x-4*U)+E=(3*W)^4*shapeQuartic W U V x := by
    unfold shapeQuartic
    dsimp [A,B,C,D,E,AA,BB]
    ring
  have h1 : A*p^4+B*p^3+C*p^2+D*p+E=0 := by
    dsimp [p]; rw [hshift]; change _*shapeQuartic (a+b+c) (a*b+a*c+b*c) (a*b*c) R=0
    rw [hr,mul_zero]
  have h2 : A*q^4+B*q^3+C*q^2+D*q+E=0 := by
    dsimp [q]; rw [hshift]; change _*shapeQuartic (a+b+c) (a*b+a*c+b*c) (a*b*c) T=0
    rw [ht,mul_zero]
  have h3 : A*r^4+B*r^3+C*r^2+D*r+E=0 := by
    dsimp [r]; rw [hshift]; change _*shapeQuartic (a+b+c) (a*b+a*c+b*c) (a*b*c) Z=0
    rw [hz,mul_zero]
  obtain ⟨hB,hC⟩ := positive_quartic_three_roots A B C D E p q r hp hq hhrr
    (inj R T hRT) (inj R Z hRZ) (inj T Z hTZ) hD hE h1 h2 h3
  have hAA : 0<AA := by
    change 0<1296*AA at hB
    linarith
  have hBB : AA<BB := by
    have hd : BB-AA=U*W*(V-2)+2*W^3 := by dsimp [AA,BB]; ring
    have he : 0≤U*W*(V-2) := mul_nonneg (mul_pos hU hW).le (sub_nonneg.mpr hV)
    have hf := pow_pos hW 3
    linarith
  have hhCC : 0<C := mul_pos (mul_pos (by norm_num) hU) (hAA.trans hBB)
  exact (not_lt_of_ge hhCC.le) hC

#print axioms shape_quartic_no_three_scales

#print axioms actual_three_anchor_shape_quartic
end D5.S3.Quantum.FourierCircuit.Axial.KramersAnchorShapeElimination
