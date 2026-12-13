/- GID: D5/S3/Quantum/FourierCircuit/MUBConstantOrientation
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MUBConstantOrientation
   mirror-E: none(waiver:supplied-signed-reciprocal-chart)
   anchors: []
   utility: none
   digest: Ordered harmonic and Born profile consequences in the constant crossing transport branch. -/
import D5.S3.Quantum.FourierCircuit.BipartiteResidualElimination

namespace D5.S3.Quantum.FourierCircuit.MUBConstantOrientation
open D5.S3.Quantum.FourierCircuit.BipartiteResidualElimination
private theorem third_neg (a b c A B C : ℝ)
    (hc : c ≠ 0)
    (sumA : a+b+c=0) (sumB : A+B+C=0)
    (prodA : 0<a*b*c) (flip0 : a*A<0) (flip1 : b*B<0)
    (same2 : 0<c*C) : c<0 ∧ C<0 := by
  have hcn : c < 0 := by
    by_contra! hn
    have hcp : 0 < c := lt_of_le_of_ne hn (Ne.symm hc)
    have hab : 0 < a*b := pos_of_mul_pos_left prodA hcp.le
    rcases (mul_pos_iff.mp hab) with h|h
    · linarith [h.1,h.2]
    · have hAp : 0 < A := pos_of_mul_neg_left (by simpa [mul_comm] using flip0) h.1.le
      have hBp : 0 < B := pos_of_mul_neg_left (by simpa [mul_comm] using flip1) h.2.le
      have hCp : 0 < C := pos_of_mul_pos_right same2 hcp.le
      linarith
  exact ⟨hcn, neg_of_mul_pos_right same2 hcn.le⟩

theorem majority_alignment
    (a b c A B C : ℝ)
    (hc : c ≠ 0)
    (sumA : a+b+c=0) (sumB : A+B+C=0)
    (prodA : 0<a*b*c)
    (flip0 : a*A<0) (flip1 : b*B<0) (same2 : 0<c*C) :
    c<0 ∧ C<0 ∧ ((0<a ∧ b<0 ∧ A<0 ∧ 0<B) ∨
      (a<0 ∧ 0<b ∧ 0<A ∧ B<0)) := by
  obtain ⟨hc',hC'⟩ := third_neg a b c A B C hc sumA sumB prodA flip0 flip1 same2
  have ab : a*b<0 := neg_of_mul_pos_left prodA hc'.le
  refine ⟨hc',hC',?_⟩
  rcases mul_neg_iff.mp ab with h|h
  · exact Or.inl ⟨h.1,h.2,neg_of_mul_neg_right flip0 h.1.le,pos_of_mul_neg_left (by simpa [mul_comm] using flip1) h.2.le⟩
  · exact Or.inr ⟨h.1,h.2,pos_of_mul_neg_left (by simpa [mul_comm] using flip0) h.1.le,neg_of_mul_neg_right flip1 h.2.le⟩

private theorem harmonic (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : 1/a=1/b+1/c) : a = c*(b/c)/(1+b/c) := by
  have hd : 0<1+b/c := by positivity
  have e := h
  field_simp [ha.ne',hb.ne',hc.ne'] at e
  apply (eq_div_iff hd.ne').2
  field_simp [hc.ne']
  exact e.symm

/-- From two collinear reciprocal sums with distinct majority peaks and
the literal signed cross-shift products, reconstruct the one-parameter chart. -/
theorem born_profile_supplier (a b c A B C m : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hm : m=1 ∨ m=(-1))
    (hs : 1/a=1/b+1/c) (hS : 1/B=1/A+1/C)
    (hf : a^2+b^2+c^2=3/2) (hF : A^2+B^2+C^2=3/2)
    (flux : m*(a*A)+m*(b*B)-m*(c*C)=0) :
    ∃ r : ℝ, 0<r ∧ a=c*(r/(1+r)) ∧ b=c*r ∧
      A=c ∧ B=c*(r/(1+r)) ∧ C=c*r ∧
      c^2*(1+r^2+(r/(r+1))^2)=3/2 := by
  let r := b/c
  let q := A/C
  have hr : 0<r := div_pos hb hc
  have hq : 0<q := div_pos hA hC
  have ha' : a=c*r/(1+r) := harmonic a b c ha hb hc hs
  have hB' : B=C*q/(1+q) := harmonic B A C hB hA hC (by simpa [add_comm] using hS)
  have hb' : b=c*r := by dsimp [r]; field_simp
  have hA' : A=C*q := by dsimp [q]; field_simp
  have mc : m*(c*C) ≠ 0 := by
    have hmn : m≠0 := by rcases hm with e|e <;> rw [e] <;> norm_num
    exact mul_ne_zero hmn (mul_ne_zero hc.ne' hC.ne')
  have fl : r*q/(1+r)+r*q/(1+q)=1 := by
    apply mul_left_cancel₀ mc
    calc
      _ = m*(a*A)+m*(b*B) := by rw [ha',hB',hb',hA']; ring
      _ = m*(c*C)*1 := by linarith only [flux]
  have fa : (c*r/(1+r))^2+(c*r)^2+c^2=3/2 := by rwa [←ha',←hb']
  have fb : (C*q)^2+(C*q/(1+q))^2+C^2=3/2 := by rwa [←hB',←hA']
  obtain ⟨_,eC,eA,eB,eF⟩ := reciprocal_scaled_profiles c C r q hc hC hr hq fl fa fb
  exact ⟨r,hr,ha'.trans (mul_div_assoc c r (1+r)),hb',hA'.trans eA,
    hB'.trans (eB.trans (mul_div_assoc c r (1+r))),eC,eF⟩


private theorem pos_inv_of_signed_sq (a x : ℝ) (ha : 0<a) (hx : 0<x)
    (hq : (a*x)^2=1) : x=1/a := by
  have h : (a*x-1)*(a*x+1)=0 := by nlinarith only [hq]
  have he := (mul_eq_zero.mp h).resolve_right (by positivity : a*x+1≠0)
  apply (eq_div_iff ha.ne').2
  linarith only [he]

private theorem neg_inv_of_signed_sq (a x : ℝ) (ha : 0<a) (hx : x<0)
    (hq : (a*x)^2=1) : x=-(1/a) := by
  have h := pos_inv_of_signed_sq a (-x) ha (by linarith only [hx])
    (by nlinarith only [hq])
  linarith only [h]

/-- The actual signed reciprocal scalars order the harmonic slots; no
harmonic equality or common parametrization is passed to this adapter. -/
theorem signed_harmonics (a b c A B C x y z X Y Z : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hx : (a*x)^2=1) (hy : (b*y)^2=1) (hz : (c*z)^2=1)
    (hX : (A*X)^2=1) (hY : (B*Y)^2=1) (hZ : (C*Z)^2=1)
    (s : x+y+z=0) (S : X+Y+Z=0) (ori : 0<x*y*z)
    (p : x*X<0) (q : y*Y<0) (r : 0<z*Z) :
    (1/a=1/b+1/c ∧ 1/B=1/A+1/C) ∨
      (1/b=1/a+1/c ∧ 1/A=1/B+1/C) := by
  have hn : z≠0 := by intro e; simp [e] at hz
  obtain ⟨n,N,h|h⟩ := majority_alignment x y z X Y Z hn s S ori p q r
  · have en := neg_inv_of_signed_sq c z hc n hz
    have eN := neg_inv_of_signed_sq C Z hC N hZ
    obtain ⟨px,ny,nX,pY⟩ := h
    have ex := pos_inv_of_signed_sq a x ha px hx
    have ey := neg_inv_of_signed_sq b y hb ny hy
    have eX := neg_inv_of_signed_sq A X hA nX hX
    have eY := pos_inv_of_signed_sq B Y hB pY hY
    exact Or.inl ⟨by linarith only [s,ex,ey,en],by linarith only [S,eX,eY,eN]⟩
  · obtain ⟨nx,py,pX,nY⟩ := h
    have ex := neg_inv_of_signed_sq a x ha nx hx
    have ey := pos_inv_of_signed_sq b y hb py hy
    have eX := pos_inv_of_signed_sq A X hA pX hX
    have eY := neg_inv_of_signed_sq B Y hB nY hY
    have en := neg_inv_of_signed_sq c z hc n hz
    have eN := neg_inv_of_signed_sq C Z hC N hZ
    exact Or.inr ⟨by linarith only [s,ex,ey,en],by linarith only [S,eX,eY,eN]⟩

#print axioms majority_alignment
#print axioms signed_harmonics
#print axioms born_profile_supplier
open D5.S3.Quantum.FourierCircuit.BipartiteResidualElimination.LiteralTransportField

private theorem born_normal_re (t : ℂ) (a k : ℝ) (ha : 0<a)
    (h : t.re=(a^2+k)/2) :
    (normalize t (a*((1+k)/2))).re=(a+k/a)/(1+k) := by
  change t.re/(a*((1+k)/2))=_
  rw [h]
  by_cases hK : 1+k=0
  · rw [hK]; simp
  · field_simp [ha.ne',hK]

/-- Oriented scalar constant-chart endpoint. The genuine triangles still
supply their harmonic sums and unnormalized cyclic reality. -/
theorem constant_physical_loop_exclusion
    (a b c A B C m : ℝ) (T₀ T₁ T₂ : ℂ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hm : m=1 ∨ m=(-1))
    (hs : 1/a=1/b+1/c) (hS : 1/B=1/A+1/C)
    (hf : a^2+b^2+c^2=3/2) (hF : A^2+B^2+C^2=3/2)
    (flux : m*(a*A)+m*(b*B)-m*(c*C)=0)
    (g₀ : 0<1+m*(a*A)) (g₁ : 0<1+m*(b*B)) (g₂ : 0<1-m*(c*C))
    (h₀ : T₀.re=(a^2+m*(a*A))/2) (h₁ : T₁.re=(b^2+m*(b*B))/2)
    (h₂ : T₂.re=(c^2-(m*(c*C)))/2)
    (e₀ : Complex.normSq T₀=(a*((1+m*(a*A))/2))^2)
    (e₁ : Complex.normSq T₁=(b*((1+m*(b*B))/2))^2)
    (e₂ : Complex.normSq T₂=(c*((1-m*(c*C))/2))^2)
    (l₀ : ((T₁*T₂)*(starRingEnd ℂ T₀)^2).im=0)
    (l₁ : ((T₀*T₂)*(starRingEnd ℂ T₁)^2).im=0)
    (l₂ : ((T₀*T₁)*(starRingEnd ℂ T₂)^2).im=0) : False := by
  obtain ⟨r,hr,ra,rb,rA,rB,rC,rF⟩ :=
    born_profile_supplier a b c A B C m ha hb hc hA hB hC hm hs hS hf hF flux
  let d₀ := a*((1+m*(a*A))/2)
  let d₁ := b*((1+m*(b*B))/2)
  let d₂ := c*((1-m*(c*C))/2)
  have p₀ : 0<d₀ := by dsimp [d₀]; positivity
  have p₁ : 0<d₁ := by dsimp [d₁]; positivity
  have p₂ : 0<d₂ := by dsimp [d₂]; positivity
  let u₀ := normalize T₀ d₀
  let u₁ := normalize T₁ d₁
  let u₂ := normalize T₂ d₂
  have q₀ : m*(a*A)=m*c^2*r/(1+r) := by rw [ra,rA]; ring
  have q₁ : m*(b*B)=m*c^2*r^2/(1+r) := by rw [rb,rB]; ring
  have q₂ : m*(c*C)=m*c^2*r := by rw [rC]; ring
  have v₀ : u₀.re=(c*(r/(r+1))+m*c)/(1+m*c^2*r/(r+1)) := by
    have e := born_normal_re T₀ a (m*(a*A)) ha h₀
    change u₀.re=_ at e
    have t : m*(a*A)/a=m*A := by field_simp [ha.ne']
    rw [t,q₀,ra,rA,add_comm 1 r] at e
    exact e
  have v₁ : u₁.re=(c*r+m*c*(r/(r+1)))/(1+m*c^2*r^2/(r+1)) := by
    have e := born_normal_re T₁ b (m*(b*B)) hb h₁
    change u₁.re=_ at e
    have t : m*(b*B)/b=m*B := by field_simp [hb.ne']
    rw [t,q₁,rb,rB,add_comm 1 r] at e
    convert e using 2
    ring
  have v₂ : u₂.re=(c-m*c*r)/(1-m*c^2*r) := by
    have e := born_normal_re T₂ c (-(m*(c*C))) hc (by simpa [sub_eq_add_neg] using h₂)
    change u₂.re=_ at e
    have t : -(m*(c*C))/c=-(m*C) := by field_simp [hc.ne']
    rw [t,q₂,rC] at e
    convert e using 2
    ring
  rw [q₀,add_comm 1 r] at g₀
  rw [q₁,add_comm 1 r] at g₁
  rw [q₂] at g₂
  refine real_loops_exclude_strict_residual m r c u₀ u₁ u₂ hm hr rF g₀.ne' g₁.ne' g₂.ne'
    (normalized_unit T₀ p₀ e₀) (normalized_unit T₁ p₁ e₁) (normalized_unit T₂ p₂ e₂)
    v₀ v₁ v₂ ?_ ?_ ?_
  · exact (cyclic_normalize_real p₁ p₀ p₂).2 l₀
  · exact (cyclic_normalize_real p₀ p₁ p₂).2 l₁
  · exact (cyclic_normalize_real p₀ p₂ p₁).2 l₂




/-- Two raw cyclic reality equalities force the third, without fixing any
of the three arbitrary positive Gram scales. -/
theorem two_cyclic_reality (u v w : ℂ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h₀ : ((v*w)*(starRingEnd ℂ u)^2).im=0)
    (h₁ : ((u*w)*(starRingEnd ℂ v)^2).im=0) :
    ((u*v)*(starRingEnd ℂ w)^2).im=0 := by
  let U := (v*w)*(starRingEnd ℂ u)^2
  let V := (u*w)*(starRingEnd ℂ v)^2
  let W := (u*v)*(starRingEnd ℂ w)^2
  have e : U*V*W = (u*starRingEnd ℂ u)^2*(v*starRingEnd ℂ v)^2*(w*starRingEnd ℂ w)^2 := by
    dsimp [U,V,W]
    ring
  have zero (z : ℂ) : (z*starRingEnd ℂ z).im=0 := by
    simp [Complex.mul_im]
    ring
  have square (z : ℂ) (h : z.im=0) : (z^2).im=0 := by
    rw [pow_two, Complex.mul_im, h]
    ring
  have e₀ : (U*V).im=0 := by
    rw [Complex.mul_im, h₀, h₁]
    ring
  have e₁ : (U*V).re ≠ 0 := by
    have e₁' : U*V ≠ 0 := by
      dsimp [U,V]
      simp [hu,hv,hw]
    intro h
    apply e₁'
    exact Complex.ext (by simpa using h) (by simpa using e₀)
  have hi : (U*V*W).im=0 := by
    rw [e]
    simp only [Complex.mul_im, square _ (zero _), mul_zero, zero_mul, add_zero]
  rw [Complex.mul_im, e₀, zero_mul, add_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left e₁
#print axioms two_cyclic_reality
/-- Both possible majority-slot orders of the oriented scalar constant
chart are covered. The input signed equations and physical Gram data are
still hypotheses; this does not extract them from common-C3. -/
theorem signed_constant_physical_loop_exclusion
    (a b c A B C m x y z X Y Z : ℝ) (T₀ T₁ T₂ : ℂ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hm : m=1 ∨ m=(-1))
    (hx : (a*x)^2=1) (hy : (b*y)^2=1) (hz : (c*z)^2=1)
    (hX : (A*X)^2=1) (hY : (B*Y)^2=1) (hZ : (C*Z)^2=1)
    (s : x+y+z=0) (S : X+Y+Z=0) (ori : 0<x*y*z)
    (p : x*X<0) (q : y*Y<0) (r : 0<z*Z)
    (hf : a^2+b^2+c^2=3/2) (hF : A^2+B^2+C^2=3/2)
    (flux : m*(a*A)+m*(b*B)-m*(c*C)=0)
    (g₀ : 0<1+m*(a*A)) (g₁ : 0<1+m*(b*B)) (g₂ : 0<1-m*(c*C))
    (h₀ : T₀.re=(a^2+m*(a*A))/2) (h₁ : T₁.re=(b^2+m*(b*B))/2)
    (h₂ : T₂.re=(c^2-(m*(c*C)))/2)
    (e₀ : Complex.normSq T₀=(a*((1+m*(a*A))/2))^2)
    (e₁ : Complex.normSq T₁=(b*((1+m*(b*B))/2))^2)
    (e₂ : Complex.normSq T₂=(c*((1-m*(c*C))/2))^2)
    (l₀ : ((T₁*T₂)*(starRingEnd ℂ T₀)^2).im=0)
    (l₁ : ((T₀*T₂)*(starRingEnd ℂ T₁)^2).im=0) : False := by
  have hp₀ : 0 < (a*((1+m*(a*A))/2))^2 := by positivity
  have hp₁ : 0 < (b*((1+m*(b*B))/2))^2 := by positivity
  have hp₂ : 0 < (c*((1-m*(c*C))/2))^2 := by positivity
  have nz₀ : T₀ ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at e₀; linarith only [e₀,hp₀]
  have nz₁ : T₁ ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at e₁; linarith only [e₁,hp₁]
  have nz₂ : T₂ ≠ 0 := by intro h; rw [h, Complex.normSq_zero] at e₂; linarith only [e₂,hp₂]
  have l₂ := two_cyclic_reality T₀ T₁ T₂ nz₀ nz₁ nz₂ l₀ l₁
  obtain ⟨hs,hS⟩|⟨hs,hS⟩ := signed_harmonics a b c A B C x y z X Y Z
    ha hb hc hA hB hC hx hy hz hX hY hZ s S ori p q r
  · exact constant_physical_loop_exclusion a b c A B C m T₀ T₁ T₂
      ha hb hc hA hB hC hm hs hS hf hF flux g₀ g₁ g₂ h₀ h₁ h₂ e₀ e₁ e₂ l₀ l₁ l₂
  · exact constant_physical_loop_exclusion b a c B A C m T₁ T₀ T₂
      hb ha hc hB hA hC hm hs hS (by linarith only [hf])
      (by linarith only [hF]) (by linarith only [flux]) g₁ g₀ g₂ h₁ h₀ h₂ e₁ e₀ e₂
      l₁ l₀ (by rwa [mul_comm T₁ T₀])
#print axioms signed_constant_physical_loop_exclusion


open D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch
open D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ActualBipartiteClosure

/-- Exact rank equality is sufficient for a strictly interior local Bloch block.
Different sectors can realize their data independently in a fixed frame. -/
theorem bloch_block_realization_of_rank
    {a b c : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb' : b ≤ 1) (hr : c^2 = a*b) :
    ∃ A A' B B' : V, BlochBlock a b c A A' B B' := by
  let p := Real.sqrt a
  let q := c/p
  let x := Real.sqrt (1-a)
  let y := Real.sqrt (1-b)
  have hp : p^2=a := Real.sq_sqrt ha.le
  have hpn : p≠0 := (Real.sqrt_pos.2 ha).ne'
  have hq : q^2=b := by
    dsimp [q]
    rw [div_pow, hr, hp]
    exact mul_div_cancel_left₀ b ha.ne'
  have hx : x^2=1-a := Real.sq_sqrt (by linarith)
  have hy : y^2=1-b := Real.sq_sqrt (by linarith)
  have hpq : p*q=c := by dsimp [q]; field_simp
  refine ⟨![x,0,p], ![-x,0,p], ![0,y,q], ![0,-y,q], ?_⟩
  constructor <;> simp [dot] <;> nlinarith only [hp,hq,hx,hy,hpq]

private theorem bad_equal_slots {x y z : ℝ}
    (hx : ((Real.sqrt (3/8))*x)^2=1) (hy : ((Real.sqrt (3/8))*y)^2=1)
    (hz : ((Real.sqrt (3/4))*z)^2=1) (s : x+y+z=0) : False := by
  have h1 : (Real.sqrt (3/8))^2=3/8 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt (3/4))^2=3/4 := Real.sq_sqrt (by norm_num)
  rw [mul_pow,h1] at hx hy
  rw [mul_pow,h2] at hz
  have hf : (x-y)*(x+y)=0 := by nlinarith only [hx,hy]
  rcases mul_eq_zero.mp hf with h|h
  · have hz' : z = -2*x := by linarith only [s,h]
    rw [hz'] at hz
    nlinarith only [hx,hz]
  · have hz' : z=0 := by linarith only [s,h]
    norm_num [hz'] at hz

/-- Two equal crossing Born slots admit an explicit closed overlap triple
whenever the third Born slot is at least one quarter as large. -/
noncomputable def equal_born_cross (x z : ℝ) (hx : 0 ≤ x) (hz : x/4 ≤ z) :
    BornCross x x z := by
  let a := Real.sqrt x
  let b := Real.sqrt (z-x/4)
  have ha : a^2=x := Real.sq_sqrt hx
  have hb : b^2=z-x/4 := Real.sq_sqrt (by linarith)
  refine ⟨(a : ℂ), (a : ℂ), ⟨a*(-1/2),b⟩, ?_, ?_, ?_, ?_⟩
  · simpa [Complex.normSq_apply, pow_two] using ha
  · simpa [Complex.normSq_apply, pow_two] using ha
  · simp only [Complex.normSq_apply]
    nlinarith only [ha,hb]
  · apply Complex.ext <;> simp [crossC,Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring

/-- Local strict 2+2 qubit Gram realizability, the literal rank equalities,
both flatness sums and crossing flux do not imply a signed harmonic
profile. This claims no common-C3 cross-sector phase compatibility. -/
theorem strict_three_sector_gram_not_reciprocal :
    ∃ (a b c : Fin 3 → ℝ),
    (∀ j, 0<a j ∧ a j<1 ∧ 0<b j ∧ b j<1 ∧ c j≠0 ∧ c j^2=a j*b j ∧
      ∃ A A' B B' : V, BlochBlock (a j) (b j) (c j) A A' B B') ∧
    (∑ j, a j)=3/2 ∧ (∑ j, b j)=3/2 ∧ (∑ j, c j)=0 ∧
    Nonempty (BornCross ((1+c 0)/2) ((1+c 1)/2) ((1+c 2)/2)) ∧
    ¬ (∃ u : Fin 3 → ℝ, (∀ j, (Real.sqrt (a j)*u j)^2=1) ∧ (∑ j, u j)=0) := by
  let a : Fin 3 → ℝ := ![3/8,3/8,3/4]
  let c : Fin 3 → ℝ := ![-3/8,-3/8,3/4]
  refine ⟨a,a,c,?_,?_,?_,?_,?_,?_⟩
  · intro j
    have hj : 0<a j ∧ a j<1 ∧ c j≠0 ∧ c j^2=a j*a j := by
      fin_cases j <;> norm_num [a,c]
    exact ⟨hj.1,hj.2.1,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2,
      bloch_block_realization_of_rank hj.1 hj.2.1.le hj.2.1.le hj.2.2.2⟩
  · norm_num [a,Fin.sum_univ_three]
  · norm_num [a,Fin.sum_univ_three]
  · norm_num [c,Fin.sum_univ_three]
  · refine ⟨?_⟩
    convert equal_born_cross (5/16) (7/8) (by norm_num) (by norm_num) using 1 <;> norm_num [c]
  · rintro ⟨u,hu,hs⟩
    exact bad_equal_slots (by simpa [a] using hu 0) (by simpa [a] using hu 1)
      (by simpa [a] using hu 2) (by simpa [Fin.sum_univ_three,add_assoc] using hs)

#print axioms bloch_block_realization_of_rank
#print axioms strict_three_sector_gram_not_reciprocal

end D5.S3.Quantum.FourierCircuit.MUBConstantOrientation
