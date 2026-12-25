/- GID: D5/S3/Quantum/FourierCircuit/MUBConstantOrientation
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MUBConstantOrientation
   mirror-E: none(waiver:supplied-signed-reciprocal-chart)
   anchors: []
   utility: none
   digest: Ordered harmonic and Born profile consequences in the constant crossing transport branch. -/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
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
  · apply Complex.ext <;> simp [crossC,Complex.mul_re,Complex.mul_im] <;> ring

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


/-- Multiplication by the squared positive denominators removes all radicals:
the signed harmonic can exist only on the Heron zero locus. -/
theorem signed_reciprocal_heron_zero (a b c x y z : ℝ)
    (hx : a*x^2=1) (hy : b*y^2=1) (hz : c*z^2=1)
    (hs : x+y+z=0) :
    4*a*b*c*(a+b+c)-(a*b+b*c+c*a)^2=0 := by
  have ha : a*b*c*x^2 = b*c := by linear_combination b*c*hx
  have hb : a*b*c*y^2 = c*a := by linear_combination c*a*hy
  have hc : a*b*c*z^2 = a*b := by linear_combination a*b*hz
  have he : b*c+c*a-a*b = -(2*(a*b*c)*(x*y)) := by
    calc
      _ = a*b*c*x^2 + a*b*c*y^2 - a*b*c*z^2 := by rw [ha,hb,hc]
      _ = _ := by rw [show z = -(x+y) by linarith]; ring
  have he' : (b*c+c*a-a*b)^2 = 4*(b*c)*(c*a) := by
    calc
      _ = (-(2*(a*b*c)*(x*y)))^2 := congrArg (fun t : ℝ => t^2) he
      _ = 4*((a*b*c)*x^2)*((a*b*c)*y^2) := by ring
      _ = _ := by rw [ha,hb]
  linear_combination -he'

/-- For unequal interior slots, the Born margin stays strictly positive and
the distinct harmonic Heron margin also stays strictly positive. -/
theorem unequal_born_and_reciprocal_margins (a b : ℝ)
    (ha : 1/4 ≤ a) (ha' : a ≤ 1/2) (hb : a+b=3/4) :
    23/256 ≤ 4*a*b*(3/4)*(a+b+3/4)-(a*b+b*(3/4)+(3/4)*a)^2 ∧
    335/4096 ≤
      4*((1-a)/2)*((1-b)/2)*(7/8)*((1-a)/2+(1-b)/2+7/8) -
      (((1-a)/2)*((1-b)/2)+((1-b)/2)*(7/8)+(7/8)*((1-a)/2))^2 := by
  let t := a*b
  have hb' : b=3/4-a := by linarith
  have ht₀ : 1/8 ≤ t := by
    dsimp [t]
    rw [hb']
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')]
  have ht₁ : t ≤ 9/64 := by
    dsimp [t]
    rw [hb']
    nlinarith [sq_nonneg (a-3/8)]
  have hh : 23/256 ≤ (9/2)*t-(t+9/16)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₀) (show 0 ≤ 13/4-t by linarith)]
  have hq : 335/4096 ≤ (21/4)*((1+4*t)/16)-((1+4*t)/16+35/64)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht₀) (show 0 ≤ 16-t by linarith)]
  constructor
  · convert hh using 1
    dsimp [t]
    rw [hb']
    ring
  · convert hq using 1
    dsimp [t]
    rw [hb']
    ring

theorem unequal_slots_no_signed_reciprocal (a b x y z : ℝ)
    (ha : 1/4 ≤ a) (ha' : a ≤ 1/2) (hb : a+b=3/4)
    (hx : a*x^2=1) (hy : b*y^2=1) (hz : (3/4)*z^2=1) :
    x+y+z ≠ 0 := by
  intro hs
  have h := signed_reciprocal_heron_zero a b (3/4) x y z hx hy hz hs
  have hp := (unequal_born_and_reciprocal_margins a b ha ha' hb).1
  linarith

#print axioms signed_reciprocal_heron_zero
#print axioms unequal_born_and_reciprocal_margins
#print axioms unequal_slots_no_signed_reciprocal


private theorem equal_norm_rotate_three (P : ℂ) :
    ∃ L : ℂ, Complex.normSq L = 1 ∧ L^3 * P = (‖P‖ : ℂ) := by
  let w : ℂ := (Complex.arg P : ℂ)*Complex.I
  let L := Complex.exp (-w/3)
  have hpow : L^3 = Complex.exp (-w) := by
    dsimp [L]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ⟨L,?_,?_⟩
  · rw [Complex.normSq_eq_norm_sq]
    have hre : (-w/3).re = 0 := by simp [w,div_eq_mul_inv,Complex.mul_re]
    simp [L,Complex.norm_exp,hre]
  · rw [hpow,← Complex.norm_mul_exp_arg_mul_I P, ← mul_assoc]
    rw [mul_comm (Complex.exp (-w)) ↑‖P‖, mul_assoc]
    change (↑‖P‖ : ℂ)* (Complex.exp (-w)*Complex.exp w) = _
    rw [← Complex.exp_add]
    simp

private theorem born_from_edge_product (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (A B C : ℂ) (ha : Complex.normSq A=x*y) (hb : Complex.normSq B=y*z)
    (hc : Complex.normSq C=z*x) (hclose : A+B+C=0) (hprod : A*B*C = ((x*y*z : ℝ):ℂ)) :
    Nonempty (BornCross x y z) := by
  let u : ℂ := (Real.sqrt x : ℂ)
  let v : ℂ := star A/u
  let w : ℂ := C/u
  have hu : Complex.normSq u = x := by simpa [u,Complex.normSq_apply,pow_two] using Real.sq_sqrt hx.le
  have hun : u ≠ 0 := by
    have hr : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    dsimp [u]
    exact_mod_cast hr
  have huS : star u = u := by simp [u]
  have hsq : u^2 = (x : ℂ) := by
    dsimp [u]
    exact_mod_cast Real.sq_sqrt hx.le
  have hcrossA : crossC u v = A := by
    rw [crossC,show star v = A/u by simp [v,huS]]
    field_simp
  have hcrossC : crossC w u = C := by
    rw [crossC,huS]
    dsimp [w]
    field_simp
  have hcrossB : crossC v w = B := by
    have hnorm : B * star B = ((y*z : ℝ):ℂ) := by
      simpa [Complex.star_def,hb] using B.mul_conj
    have hstarn : star B ≠ 0 := by
      intro h
      have hc' : (y*z : ℂ) = 0 := by simpa [h] using hnorm.symm
      exact (mul_pos hy hz).ne' (by exact_mod_cast hc')
    have he' : (star A * star C) * star B = ((x*y*z : ℝ):ℂ) := by
      have ht := congrArg (star : ℂ → ℂ) hprod
      simpa [Complex.star_def,mul_comm,mul_left_comm,mul_assoc] using ht
    have he : star A * star C = (x : ℂ)*B := by
      apply mul_right_cancel₀ hstarn
      rw [he',mul_assoc (x : ℂ) B,hnorm]
      push_cast
      ring
    rw [crossC,show star w = star C/u by simp [w,huS]]
    dsimp [v]
    rw [div_mul_div_comm,← pow_two, hsq]
    change (star A * star C)/(x : ℂ) = B
    rw [he]
    have hxn : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp
  refine ⟨⟨u,v,w,hu,?_,?_,?_⟩⟩
  · simp [v,ha,hu,hx.ne']
  · simp [w,hc,hu,hx.ne']
  · rw [show Closed u v w = (crossC u v + crossC v w + crossC w u = 0) by rfl,
      hcrossA,hcrossB,hcrossC]
    exact hclose

/-- Positive crossing squared norms with nonnegative Heron determinant have an actual
closed Born crossing in the literal directed-edge convention. -/
theorem born_cross_of_nonneg_heron (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (h : 0 ≤ 4*x*y*z*(x+y+z)-(x*y+y*z+z*x)^2) :
    Nonempty (BornCross x y z) := by
  let a := Real.sqrt (x*y)
  have ha : a^2=x*y := Real.sq_sqrt (mul_pos hx hy).le
  have hap : 0<a := Real.sqrt_pos.2 (mul_pos hx hy)
  let t := (z*x-x*y-y*z)/(2*a)
  have ht : 2*a*t = z*x-x*y-y*z := by dsimp [t]; field_simp
  have hs : 0 ≤ y*z-t^2 := by
    apply nonneg_of_mul_nonneg_left ?_ (show 0<4*a^2 by positivity)
    nlinarith only [h, show 4*a^2*(y*z-t^2) =
      4*x*y*z*(x+y+z)-(x*y+y*z+z*x)^2 by
        linear_combination (4*y*z)*ha - (2*a*t+(z*x-x*y-y*z))*ht]
  let b := Real.sqrt (y*z-t^2)
  have hb : b^2=y*z-t^2 := Real.sq_sqrt hs
  let A : ℂ := a
  let B : ℂ := ⟨t,b⟩
  let C : ℂ := -A-B
  have hA : Complex.normSq A=x*y := by simpa [A,Complex.normSq_apply,pow_two] using ha
  have hB : Complex.normSq B=y*z := by dsimp [B,Complex.normSq_apply]; nlinarith [hb]
  have hC : Complex.normSq C=z*x := by
    simp only [C,A,B,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
    nlinarith only [ha,hb,ht]
  obtain ⟨L,hLn,hL⟩ := equal_norm_rotate_three (A*B*C)
  have hp : ‖A*B*C‖ = x*y*z := by
    have hn := show Complex.normSq (A*B*C) = (x*y*z)^2 by
      rw [Complex.normSq_mul,Complex.normSq_mul,hA,hB,hC]
      ring
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith only [hn,norm_nonneg (A*B*C),mul_pos (mul_pos hx hy) hz,
      mul_pos (show 0<‖A*B*C‖+x*y*z by positivity) (show 0<x*y*z by positivity)]
  apply born_from_edge_product x y z hx hy hz (L*A) (L*B) (L*C)
  · simp [Complex.normSq_mul,hLn,hA]
  · simp [Complex.normSq_mul,hLn,hB]
  · simp [Complex.normSq_mul,hLn,hC]
  · dsimp [C]; ring
  · rw [show (L*A)*(L*B)*(L*C) = L^3*(A*B*C) by ring,hL,hp]

#print axioms born_cross_of_nonneg_heron


theorem born_cross_iff_nonneg_heron (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    Nonempty (BornCross x y z) ↔ 0 ≤ 4*x*y*z*(x+y+z)-(x*y+y*z+z*x)^2 := by
  constructor
  · rintro ⟨B⟩
    have hb := B.f₀_norm
    unfold H at hb
    nlinarith only [hb,sq_nonneg B.f₀.im]
  · exact born_cross_of_nonneg_heron x y z hx hy hz

theorem unequal_slots_have_born_not_signed_reciprocal (a b : ℝ)
    (ha : 1/4 ≤ a) (ha' : a ≤ 1/2) (hb : a+b=3/4) :
    Nonempty (BornCross ((1-a)/2) ((1-b)/2) (7/8)) ∧
      ¬ ∃ x y z : ℝ, a*x^2=1 ∧ b*y^2=1 ∧ (3/4)*z^2=1 ∧ x+y+z=0 := by
  constructor
  · apply born_cross_of_nonneg_heron _ _ _ (by linarith) (by linarith) (by norm_num)
    have h := (unequal_born_and_reciprocal_margins a b ha ha' hb).2
    linarith only [h]
  · rintro ⟨x,y,z,hx,hy,hz,hs⟩
    exact unequal_slots_no_signed_reciprocal a b x y z ha ha' hb hx hy hz hs

#print axioms born_cross_iff_nonneg_heron
#print axioms unequal_slots_have_born_not_signed_reciprocal

end D5.S3.Quantum.FourierCircuit.MUBConstantOrientation

namespace D5.S3.Quantum.FourierCircuit.MUBConstantOrientation
open D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch
open D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ActualBipartiteClosure

private theorem gauge_unit_star (L : ℂ) (h : Complex.normSq L=1) : L*star L=1 := by
  simpa [Complex.star_def,h] using L.mul_conj

private theorem gauge_edge_norm (a b : ℂ) : Complex.normSq (crossC a b) =
    Complex.normSq a * Complex.normSq b := by
  simp [crossC,Complex.normSq_mul]

private theorem gauge_edge_product (u v w : ℂ) :
    crossC u v * crossC v w * crossC w u =
      ((Complex.normSq u * Complex.normSq v * Complex.normSq w : ℝ) : ℂ) := by
  unfold crossC
  rw [show u * star v * (v * star w) * (w * star u) =
      (u * star u) * (v * star v) * (w * star w) by ring]
  simp only [Complex.star_def,Complex.mul_conj,Complex.ofReal_mul]

/-- For a positive ordered profile the oriented Bargmann coordinate fixes
all three crossing edges up to the same cube-root clock. -/
theorem born_cross_same_orientation_clock {x y z : ℝ} (P Q : BornCross x y z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hf : P.f₀.im=Q.f₀.im) :
    ∃ L : ℂ, Complex.normSq L=1 ∧ L^3=1 ∧
      crossC Q.u Q.v = L*crossC P.u P.v ∧
      crossC Q.v Q.w = L*crossC P.v P.w ∧
      crossC Q.w Q.u = L*crossC P.w P.u := by
  let a := crossC P.u P.v
  let b := crossC P.v P.w
  let c := crossC P.w P.u
  let A := crossC Q.u Q.v
  let B := crossC Q.v Q.w
  let C := crossC Q.w Q.u
  have aN : Complex.normSq a=x*y := by dsimp [a]; rw [gauge_edge_norm,P.nx,P.ny]
  have AN : Complex.normSq A=x*y := by dsimp [A]; rw [gauge_edge_norm,Q.nx,Q.ny]
  have an : a ≠ 0 := by intro e; rw [e,Complex.normSq_zero] at aN; exact (mul_pos hx hy).ne' aN.symm
  let L := A/a
  have Lnorm : Complex.normSq L=1 := by dsimp [L]; rw [Complex.normSq_div,AN,aN]; exact div_self (mul_pos hx hy).ne'
  have la : A=L*a := by dsimp [L]; field_simp
  have hD : a*star b=A*star B := by
    change P.f₀=Q.f₀
    rw [P.f₀_eq,Q.f₀_eq,hf]
  have hb : star b=L*star B := by
    apply mul_left_cancel₀ an
    rw [hD,la]
    ring
  have lb : B=L*b := by
    have hs := congrArg (star : ℂ → ℂ) hb
    simp only [star_star,star_mul] at hs
    calc
      B = (L*star L)*B := by rw [gauge_unit_star L Lnorm,one_mul]
      _ = L*(B*star L) := by ring
      _ = L*b := by rw [← hs]
  have hp : a+b+c=0 := P.closure
  have hq : A+B+C=0 := Q.closure
  have lc : C=L*c := by linear_combination hq-la-lb-L*hp
  have pprod : a*b*c=((x*y*z:ℝ):ℂ) := by dsimp [a,b,c]; rw [gauge_edge_product,P.nx,P.ny,P.nz]
  have qprod : A*B*C=((x*y*z:ℝ):ℂ) := by dsimp [A,B,C]; rw [gauge_edge_product,Q.nx,Q.ny,Q.nz]
  have pn : ((x*y*z:ℝ):ℂ) ≠ 0 := by exact_mod_cast (mul_pos (mul_pos hx hy) hz).ne'
  have lpow : L^3=1 := by
    apply mul_right_cancel₀ pn
    calc
      L^3*((x*y*z:ℝ):ℂ) = (L*a)*(L*b)*(L*c) := by rw [← pprod]; ring
      _ = ((x*y*z:ℝ):ℂ) := by rw [← la,← lb,← lc,qprod]
      _ = 1*((x*y*z:ℝ):ℂ) := by simp
  exact ⟨L,Lnorm,lpow,la,lb,lc⟩

/-- The same ordered, oriented crossing is a common phase and a cubic
clock away from the original overlap triple. -/
theorem born_cross_same_orientation_gauge {x y z : ℝ} (P Q : BornCross x y z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hf : P.f₀.im=Q.f₀.im) :
    ∃ D L : ℂ, Complex.normSq D=1 ∧ Complex.normSq L=1 ∧ L^3=1 ∧
      Q.u=D*P.u ∧ Q.v=D*star L*P.v ∧ Q.w=D*L*P.w := by
  obtain ⟨L,hL,hpow,ha,_,hc⟩ := born_cross_same_orientation_clock P Q hx hy hz hf
  have hun : P.u ≠ 0 := by
    intro he
    have hp := P.nx
    rw [he,Complex.normSq_zero] at hp
    exact hx.ne' hp.symm
  have hus : star P.u ≠ 0 := by
    intro h
    apply hun
    simpa using congrArg (star : ℂ → ℂ) h
  let D := Q.u/P.u
  have hD : Complex.normSq D = 1 := by dsimp [D]; rw [Complex.normSq_div,Q.nx,P.nx]; exact div_self hx.ne'
  have hDu : Q.u=D*P.u := by dsimp [D]; field_simp
  have hvs : D*star Q.v=L*star P.v := by
    apply mul_left_cancel₀ hun
    unfold crossC at ha
    rw [hDu] at ha
    calc
      P.u*(D*star Q.v) = (D*P.u)*star Q.v := by ring
      _ = L*(P.u*star P.v) := ha
      _ = P.u*(L*star P.v) := by ring
  have hv := congrArg (star : ℂ → ℂ) hvs
  simp only [star_mul,star_star] at hv
  have hw : Q.w*star D=L*P.w := by
    apply mul_right_cancel₀ hus
    unfold crossC at hc
    rw [hDu,star_mul] at hc
    calc
      (Q.w*star D)*star P.u = Q.w*(star P.u*star D) := by ring
      _ = L*(P.w*star P.u) := hc
      _ = (L*P.w)*star P.u := by ring
  refine ⟨D,L,hD,hL,hpow,hDu,?_,?_⟩
  · calc
      Q.v=(D*star D)*Q.v := by rw [gauge_unit_star _ hD,one_mul]
      _ = D*(Q.v*star D) := by ring
      _ = D*star L*P.v := by rw [hv]; ring
  · calc
      Q.w = (Q.w*star D)*D := by rw [mul_assoc, mul_comm (star D),gauge_unit_star _ hD,mul_one]
      _ = D*L*P.w := by rw [hw]; ring

/-- Conjugation reverses the directed orientation, but preserves the Born profile. -/
def bornCrossConj {x y z : ℝ} (P : BornCross x y z) : BornCross x y z where
  u := star P.u
  v := star P.v
  w := star P.w
  nx := by simpa using P.nx
  ny := by simpa using P.ny
  nz := by simpa using P.nz
  closure := by
    have h := congrArg (star : ℂ → ℂ) P.closure
    simpa [Closed,crossC,mul_comm] using h

theorem bornCrossConj_orientation {x y z : ℝ} (P : BornCross x y z) :
    (bornCrossConj P).f₀.im = -P.f₀.im := by
  change (crossD (star P.u) (star P.v) (star P.w)).im = _
  rw [crossD_reverse]
  rfl

/-- The normalization is complete: the only remaining ambiguity is complex
conjugation, a common phase, and one common cubic clock. -/
theorem born_cross_gauge_or_conj {x y z : ℝ} (P Q : BornCross x y z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    ∃ R : BornCross x y z, (R=P ∨ R=bornCrossConj P) ∧
      ∃ D L : ℂ, Complex.normSq D=1 ∧ Complex.normSq L=1 ∧ L^3=1 ∧
      Q.u=D*R.u ∧ Q.v=D*star L*R.v ∧ Q.w=D*L*R.w := by
  have h : (P.f₀.im-Q.f₀.im)*(P.f₀.im+Q.f₀.im)=0 := by
    nlinarith only [P.f₀_norm,Q.f₀_norm]
  rcases mul_eq_zero.mp h with h|h
  · exact ⟨P,Or.inl rfl,born_cross_same_orientation_gauge P Q hx hy hz (sub_eq_zero.mp h)⟩
  · refine ⟨bornCrossConj P,Or.inr rfl,born_cross_same_orientation_gauge _ Q hx hy hz ?_⟩
    rw [bornCrossConj_orientation]
    linarith only [h]

/-- Fixing a single nonzero observed crossing edge kills the clock once
the orientation is fixed. -/
theorem born_cross_fixed_edge_phase {x y z : ℝ} (P Q : BornCross x y z)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hf : P.f₀.im=Q.f₀.im)
    (ha : crossC P.u P.v=crossC Q.u Q.v) :
    ∃ D : ℂ, Complex.normSq D=1 ∧ Q.u=D*P.u ∧ Q.v=D*P.v ∧ Q.w=D*P.w := by
  obtain ⟨D,L,hD,hL,_,hu,hv,hw⟩ := born_cross_same_orientation_gauge P Q hx hy hz hf
  have hn : crossC P.u P.v ≠ 0 := by
    have h := gauge_edge_norm P.u P.v
    rw [P.nx,P.ny] at h
    intro e
    rw [e,Complex.normSq_zero] at h
    exact (mul_pos hx hy).ne' h.symm
  have he : crossC Q.u Q.v=L*crossC P.u P.v := by
    rw [hu,hv,crossC,crossC]
    simp only [star_mul,star_star]
    calc
      D*P.u*(star P.v*(L*star D)) = (D*star D)*(L*(P.u*star P.v)) := by ring
      _ = _ := by rw [gauge_unit_star _ hD,one_mul]
  have hclock : L=1 := by
    apply mul_right_cancel₀ hn
    rw [← he,one_mul,ha]
  exact ⟨D,hD,hu,by simpa [hclock] using hv,by simpa [hclock] using hw⟩

#print axioms born_cross_gauge_or_conj
#print axioms born_cross_fixed_edge_phase
#print axioms born_cross_same_orientation_gauge
#print axioms born_cross_same_orientation_clock
end D5.S3.Quantum.FourierCircuit.MUBConstantOrientation
namespace D5.S3.Quantum.FourierCircuit.MUBConstantOrientation
open D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch
open D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ActualBipartiteClosure

private theorem no_harmonic_of_nonzero_heron (a : Fin 3 → ℝ)
    (h : 4*a 0*a 1*a 2*(a 0+a 1+a 2)-(a 0*a 1+a 1*a 2+a 2*a 0)^2 ≠ 0) :
    ¬ ∃ v : Fin 3 → ℝ, (∀ j, a j*(v j)^2=1) ∧ (∑ j, v j)=0 := by
  rintro ⟨v,hv,hs⟩
  exact h (signed_reciprocal_heron_zero _ _ _ _ _ _ (hv 0) (hv 1) (hv 2)
    (by simpa [Fin.sum_univ_three,add_assoc] using hs))

/-- Concrete strictly unequal marginals do not repair the local signed-harmonic
supplier. This fixture does not assemble one common cross-sector frame. -/
theorem unequal_sector_profiles_born_not_reciprocal :
    ∃ a b c : Fin 3 → ℝ,
    (∀ j, 0<a j ∧ a j<1 ∧ 0<b j ∧ b j<1 ∧ a j≠b j ∧ c j^2=a j*b j ∧
      ∃ A A' B B' : V, BlochBlock (a j) (b j) (c j) A A' B B') ∧
    (∑ j, a j)=3/2 ∧ (∑ j, b j)=3/2 ∧ (∑ j, c j)=0 ∧
    (a 0<a 1 ∧ a 1<a 2) ∧ (b 0<b 1 ∧ b 1<b 2) ∧ (c 1<c 0 ∧ c 0<c 2) ∧
    Nonempty (BornCross ((1+c 0)/2) ((1+c 1)/2) ((1+c 2)/2)) ∧
    (∀ d ∈ ({a,b,fun j => |c j|} : Finset (Fin 3 → ℝ)),
      ¬∃ v : Fin 3 → ℝ, (∀ j, d j*(v j)^2=1) ∧ (∑ j, v j)=0) := by
  classical
  let a : Fin 3 → ℝ := ![1/4,1/2,3/4]
  let b : Fin 3 → ℝ := ![(479:ℝ)^2/(4*577^2),2*623^2/(4*577^2),3*575^2/(4*577^2)]
  let c : Fin 3 → ℝ := ![-479/2308,-1246/2308,1725/2308]
  refine ⟨a,b,c,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    have hj : 0<a j ∧ a j<1 ∧ 0<b j ∧ b j<1 ∧ a j≠b j ∧ c j^2=a j*b j := by
      fin_cases j <;> norm_num [a,b,c]
    exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2.1,hj.2.2.2.2.2,
      bloch_block_realization_of_rank hj.1 hj.2.1.le hj.2.2.2.1.le hj.2.2.2.2.2⟩
  · norm_num [a,Fin.sum_univ_three]
  · norm_num [b,Fin.sum_univ_three]
  · norm_num [c,Fin.sum_univ_three]
  · norm_num [a]
  · norm_num [b]
  · norm_num [c]
  · apply born_cross_of_nonneg_heron <;> norm_num [c]
  · intro d h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> apply no_harmonic_of_nonzero_heron <;> norm_num [a,b,c]

#print axioms unequal_sector_profiles_born_not_reciprocal
end D5.S3.Quantum.FourierCircuit.MUBConstantOrientation
