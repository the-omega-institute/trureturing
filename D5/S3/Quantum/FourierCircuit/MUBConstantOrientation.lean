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
end D5.S3.Quantum.FourierCircuit.MUBConstantOrientation
