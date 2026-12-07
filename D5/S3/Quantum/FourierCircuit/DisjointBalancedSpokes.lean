/- GID: D5/S3/Quantum/FourierCircuit/DisjointBalancedSpokes
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/DisjointBalancedSpokes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three actual bipartite singular maps cannot satisfy the common-axis Bell caps. -/

import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MUB.DisjointBalanced
open scoped ComplexConjugate

private theorem opposite_real {a b : ℂ} (ha : Complex.normSq a=1)
    (hb : Complex.normSq b=1) (h : a.re+b.re=0) :
    a = -b ∨ a = -conj b := by
  simp only [Complex.normSq_apply] at ha hb
  have hr : a.re = -b.re := by linarith
  have hi : a.im^2=b.im^2 := by
    rw [hr] at ha
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hh|hh
  · right
    apply Complex.ext <;> simp [hr,hh,Complex.neg_re,Complex.neg_im,
      Complex.conj_re,Complex.conj_im]
  · left
    apply Complex.ext <;> simp [hr,hh,Complex.neg_re,Complex.neg_im]

private theorem third_diameter {a c : ℂ} (ha : Complex.normSq a=1) (hc : Complex.normSq c=1)
    (p q r : ℝ) (hr : r≠0)
    (h : (p:ℂ)*a+(q:ℂ)*(-a)+(r:ℂ)*c=0) :
      c=a ∨ c= -a := by
  have aa : a*conj a=1 := by rw [Complex.mul_conj,ha]; norm_num
  have he : (r:ℂ)*(c*conj a)=(q:ℂ)-(p:ℂ) := by
    calc
      _ = ((p:ℂ)*a+(q:ℂ)*(-a)+(r:ℂ)*c)*conj a +
          ((q:ℂ)-(p:ℂ))*(a*conj a) := by ring
      _ = _ := by rw [h,aa,zero_mul,zero_add,mul_one]
  have hi := congrArg Complex.im he
  simp [Complex.mul_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im] at hi
  have hci : (c*conj a).im=0 := by
    simpa [Complex.mul_im,Complex.conj_re,Complex.conj_im] using hi.resolve_left hr
  have hn : Complex.normSq (c*conj a)=1 := by
    simp [Complex.normSq_mul,ha,hc]
  have hn' : (c*conj a).re^2=1^2 := by
    rw [Complex.normSq_apply,hci] at hn
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn' with e|e
  · left
    have ea : c*conj a=1 :=
      Complex.ext (by simpa using e) (by simpa using hci)
    have astar : conj a ≠ 0 := by intro h0; rw [h0,mul_zero] at aa; norm_num at aa
    exact mul_right_cancel₀ astar (ea.trans aa.symm)
  · right
    have ea : c*conj a= -1 :=
      Complex.ext (by simpa using e) (by simpa using hci)
    have astar : conj a ≠ 0 := by intro h0; rw [h0,mul_zero] at aa; norm_num at aa
    have en : (-a)*conj a= -1 := by rw [neg_mul,aa]
    exact mul_right_cancel₀ astar (ea.trans en.symm)

private theorem unit_ne_zero {z : ℂ} (hz : Complex.normSq z=1) : z ≠ 0 := by
  rintro rfl
  norm_num at hz

private theorem a_diameter {a b c : ℂ}
    (ha : Complex.normSq a=1) (hb : Complex.normSq b=1) (hc : Complex.normSq c=1)
    (p q r : ℝ) (hp : p≠0) (hq : q≠0) (hr : r≠0)
    (hs : (p:ℂ)*a+(q:ℂ)*b+(r:ℂ)*c=0)
    (hant : b = -a ∨ c = -a ∨ c = -b) :
    (b=a ∨ b= -a) ∧ (c=a ∨ c= -a) := by
  rcases hant with e|e|e
  · refine ⟨Or.inr e, third_diameter ha hc p q r hr (by simpa only [e] using hs)⟩
  · refine ⟨third_diameter ha hb p r q hq ?_, Or.inr e⟩
    rw [e] at hs
    simpa only [add_right_comm] using hs
  · have hs' : (q:ℂ)*b+(r:ℂ)*(-b)+(p:ℂ)*a=0 := by
      rw [e] at hs
      simpa only [add_comm ( (p:ℂ)*a ),add_assoc] using hs
    rcases third_diameter hb ha q r p hp hs' with hh|hh
    · exact ⟨Or.inl hh.symm, Or.inr (e.trans (congrArg Neg.neg hh.symm))⟩
    · have hh' : b = -a := by rw [hh,neg_neg]
      exact ⟨Or.inr hh', Or.inl (by rw [e,hh',neg_neg])⟩

/-- Both real-linear mode channels collapse to fixed diameters, given the
three antipodal pair alternatives and their nonzero weighted closures. -/
theorem two_channel_diameter
    (a b c x y z : ℂ)
    (ha : Complex.normSq a=1) (hb : Complex.normSq b=1) (hc : Complex.normSq c=1)
    (hx : Complex.normSq x=1) (hy : Complex.normSq y=1) (hz : Complex.normSq z=1)
    (p q r P Q R : ℝ)
    (hp : p≠0) (hq : q≠0) (hr : r≠0) (hP : P≠0) (hQ : Q≠0) (hR : R≠0)
    (hs : (p:ℂ)*a+(q:ℂ)*b+(r:ℂ)*c=0)
    (ht : (P:ℂ)*x+(Q:ℂ)*y+(R:ℂ)*z=0)
    (h01 : b = -a ∨ y = -x) (h02 : c = -a ∨ z = -x)
    (h12 : c = -b ∨ z = -y) :
    ((b=a ∨ b= -a) ∧ (c=a ∨ c= -a)) ∧
    ((y=x ∨ y= -x) ∧ (z=x ∨ z= -x)) := by
  have l : b = -a ∨ c = -a ∨ c = -b := by
    by_contra! hn
    obtain ⟨h1,h2,h3⟩ := hn
    have e1 := h01.resolve_left h1
    have e2 := h02.resolve_left h2
    have e3 := h12.resolve_left h3
    rw [e1,e2,neg_neg] at e3
    exact unit_ne_zero hx (by linear_combination (-1/2:ℂ)*e3)
  have s : y = -x ∨ z = -x ∨ z = -y := by
    by_contra! hn
    obtain ⟨h1,h2,h3⟩ := hn
    have e1 := h01.resolve_right h1
    have e2 := h02.resolve_right h2
    have e3 := h12.resolve_right h3
    rw [e1,e2,neg_neg] at e3
    exact unit_ne_zero ha (by linear_combination (-1/2:ℂ)*e3)
  exact ⟨a_diameter ha hb hc p q r hp hq hr hs l, a_diameter hx hy hz P Q R hP hQ hR ht s⟩


private theorem unit_cancel (x : ℂ) (hx : Complex.normSq x=1) :
    x*conj x=1 := by rw [Complex.mul_conj,hx]; norm_num

private theorem actual_antipodal (l r m n : ℂ)
    (hl : Complex.normSq l=1) (hr : Complex.normSq r=1)
    (hm : Complex.normSq m=1) (hn : Complex.normSq n=1)
    (ho : (m*conj l).re+(n*conj r).re=0) :
    m*conj n= -(l*conj r) ∨ m*n= -(l*r) := by
  rcases opposite_real (by simp [Complex.normSq_mul,hm,hl])
      (by simp [Complex.normSq_mul,hn,hr]) ho with h|h
  · left
    calc
      _ = (m*conj l)*(l*conj n) := by
        have hh := unit_cancel l hl
        calc
          _ = (m*conj n)*(l*conj l) := by rw [hh,mul_one]
          _ = _ := by ring
      _ = _ := by
        rw [h]
        have hh := unit_cancel n hn
        calc
          _ = -(l*conj r)*(n*conj n) := by ring
          _ = _ := by rw [hh,mul_one]
  · right
    calc
      _ = (m*conj l)*(l*n) := by
        have hh := unit_cancel l hl
        calc
          _ = (m*n)*(l*conj l) := by rw [hh,mul_one]
          _ = _ := by ring
      _ = _ := by
        rw [h,map_mul,starRingEnd_self_apply]
        have hh := unit_cancel n hn
        calc
          _ = -(l*r)*(n*conj n) := by ring
          _ = _ := by rw [hh,mul_one]

/-- Real-linear map of the literal oriented two-dimensional singular chart.
The Euclidean inner product is the real part of the complex scalar product. -/
def singularMap (l r : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  l * ((conj r*z).re : ℂ) +
  (t:ℂ)*(Complex.I*l)*((conj (Complex.I*r)*z).re : ℂ)

private theorem split_map (l r : ℂ) (t : ℝ) (z : ℂ) :
    singularMap l r t z =
    (((1+t)/2:ℝ):ℂ)*(l*conj r)*z+
    (((1-t)/2:ℝ):ℂ)*(l*r)*conj z := by
  apply Complex.ext <;>
    simp only [singularMap,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring

private theorem cancel_modes (l r m n p q : ℂ) (t u v : ℝ)
    (h₁ : singularMap l r t 1+singularMap m n u 1+singularMap p q v 1=0)
    (h₂ : singularMap l r t Complex.I+singularMap m n u Complex.I+
      singularMap p q v Complex.I=0) :
    ((((1+t)/2:ℝ):ℂ)*(l*conj r)+(((1+u)/2:ℝ):ℂ)*(m*conj n)+
      (((1+v)/2:ℝ):ℂ)*(p*conj q)=0) ∧
    ((((1-t)/2:ℝ):ℂ)*(l*r)+(((1-u)/2:ℝ):ℂ)*(m*n)+
      (((1-v)/2:ℝ):ℂ)*(p*q)=0) := by
  simp only [split_map,map_one,mul_one] at h₁
  simp only [split_map,Complex.conj_I] at h₂
  have e : Complex.I ≠ 0 := Complex.I_ne_zero
  have h₂' :
      (((1+t)/2:ℝ):ℂ)*(l*conj r)-(((1-t)/2:ℝ):ℂ)*(l*r)+
      ((((1+u)/2:ℝ):ℂ)*(m*conj n)-(((1-u)/2:ℝ):ℂ)*(m*n))+
      ((((1+v)/2:ℝ):ℂ)*(p*conj q)-(((1-v)/2:ℝ):ℂ)*(p*q))=0 := by
    apply mul_right_cancel₀ e
    rw [zero_mul]
    convert h₂ using 1
    ring
  constructor
  · linear_combination (h₁+h₂')/2
  · linear_combination (h₁-h₂')/2

/-- Three actual real-linear singular maps of a bipartite real Gram family:
zero sum and orthogonal normalized kernel vectors force both singular
mode channels to share diameters. This uses the true row/column singular
vectors of the 2×2 maps, not abstract independent scalar ranges. -/
private theorem actual_three_singular_maps_rigidity (l r m n p q : ℂ) (t u v : ℝ)
    (hl : Complex.normSq l=1) (hr : Complex.normSq r=1)
    (hm : Complex.normSq m=1) (hn : Complex.normSq n=1)
    (hp : Complex.normSq p=1) (hq : Complex.normSq q=1)
    (ht : -1<t ∧ t<1) (hu : -1<u ∧ u<1) (hv : -1<v ∧ v<1)
    (h01 : (m*conj l).re+(n*conj r).re=0)
    (h02 : (p*conj l).re+(q*conj r).re=0)
    (h12 : (p*conj m).re+(q*conj n).re=0)
    (h₁ : singularMap l r t 1+singularMap m n u 1+singularMap p q v 1=0)
    (h₂ : singularMap l r t Complex.I+singularMap m n u Complex.I+
      singularMap p q v Complex.I=0) :
    ((m*conj n=l*conj r ∨ m*conj n= -(l*conj r)) ∧
     (p*conj q=l*conj r ∨ p*conj q= -(l*conj r))) ∧
    ((m*n=l*r ∨ m*n= -(l*r)) ∧ (p*q=l*r ∨ p*q= -(l*r))) := by
  obtain ⟨e,f⟩ := cancel_modes l r m n p q t u v h₁ h₂
  apply two_channel_diameter _ _ _ _ _ _
    (by simp [Complex.normSq_mul,hl,hr]) (by simp [Complex.normSq_mul,hm,hn])
    (by simp [Complex.normSq_mul,hp,hq]) (by simp [Complex.normSq_mul,hl,hr])
    (by simp [Complex.normSq_mul,hm,hn]) (by simp [Complex.normSq_mul,hp,hq])
    ((1+t)/2) ((1+u)/2) ((1+v)/2) ((1-t)/2) ((1-u)/2) ((1-v)/2)
    (by linarith [ht.1]) (by linarith [hu.1]) (by linarith [hv.1])
    (by linarith [ht.2]) (by linarith [hu.2]) (by linarith [hv.2])
    e f (actual_antipodal l r m n hl hr hm hn h01)
    (actual_antipodal l r p q hl hr hp hq h02)
    (actual_antipodal m n p q hm hn hp hq h12)


/-- Real-linear diagonal map in the shared oriented row and column frames. -/
def diagonalMap (l r : ℂ) (x y : ℝ) (z : ℂ) : ℂ :=
  (x:ℂ)*l*((conj r*z).re : ℂ) +
  (y:ℂ)*(Complex.I*l)*((conj (Complex.I*r)*z).re : ℂ)

private theorem diagonal_modes (l r : ℂ) (x y : ℝ) (z : ℂ) :
    diagonalMap l r x y z =
    (((x+y)/2:ℝ):ℂ)*(l*conj r)*z+
    (((x-y)/2:ℝ):ℂ)*(l*r)*conj z := by
  apply Complex.ext <;>
    simp only [diagonalMap,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring

/-- Strict residual PSD obstruction for the two Bell pairs after rejection
of disjoint balanced edges. The arguments are shared-axis Gram eigenvalues;
the paired raw squared singular spectra are (2,2a) and (2,2b). -/
private theorem bell_shared_axis_conflict (a b : ℝ)
    (h : a+b=1) (ha : 2+2*a ≤ 4) (hb : 2+2*b ≤ 4)
    (hA : 16*a ≤ (4-(2+2*a))^2) (hB : 16*b ≤ (4-(2+2*b))^2) : False := by
  have ea (x : ℝ) (hx : x≤1) (hlo : 1/2≤x) : (4-(2+2*x))^2 ≤ 1 := by
    have nn : 0≤ (2-2*x) := by linarith
    have nl : 2-2*x ≤ 1 := by linarith
    nlinarith [mul_nonneg nn (sub_nonneg.mpr nl)]
  by_cases la : 1/2≤a
  · have e := ea a (by linarith) la
    linarith
  · have e := ea b (by linarith) (by linarith)
    linarith


def Fsum (x y u v : ℝ) : ℝ :=
  (1+x)*(1+u)+(1-x)*(1-u)+(1+y)*(1+v)+(1-y)*(1-v)

def Jsum (x y u v : ℝ) : ℝ :=
  let e := (1+x)*(1+u)
  let f := (1-x)*(1-u)
  let g := (1+y)*(1+v)
  let h := (1-y)*(1-v)
  e*f+e*g+e*h+f*g+f*h+g*h

/-- Bell cap on the true common-diagonal Bloch pair's squared spectrum.
Distinct coordinate kernel axes erase exactly two of the four products. -/
def diagonalBellCap (x y u v : ℝ) : Prop :=
  Fsum x y u v ≤ 4 ∧ 4*Jsum x y u v ≤ (4-Fsum x y u v)^2

private theorem swap_cap (x y u v : ℝ) :
    diagonalBellCap x y u v → diagonalBellCap y x v u := by
  have hF : Fsum y x v u=Fsum x y u v := by unfold Fsum; ring
  have hJ : Jsum y x v u=Jsum x y u v := by unfold Jsum; ring
  intro h
  simpa only [diagonalBellCap,hF,hJ] using h

private theorem swap_sector_cap (x y u v : ℝ) :
    diagonalBellCap x y u v → diagonalBellCap u v x y := by
  have hF : Fsum u v x y=Fsum x y u v := by unfold Fsum; ring
  have hJ : Jsum u v x y=Jsum x y u v := by unfold Jsum; ring
  intro h
  simpa only [diagonalBellCap,hF,hJ] using h

private theorem spectrum_at_axis (x y v : ℝ) (hx : x=1 ∨ x= -1) (hv : v=1 ∨ v= -1) :
    Fsum x y 0 v=2+2*(1+y*v) ∧ Jsum x y 0 v=4*(1+y*v) := by
  rcases hx with rfl|rfl <;> rcases hv with rfl|rfl <;> constructor <;>
    simp only [Fsum,Jsum] <;> ring

private theorem same_saturated_axis_conflict (x y r p q : ℝ)
    (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) (hr : r=1 ∨ r= -1)
    (h : p+q+r=0) (c1 : diagonalBellCap x p 0 r) (c2 : diagonalBellCap y q 0 r) : False := by
  obtain ⟨fa,ja⟩ := spectrum_at_axis x p r hx hr
  obtain ⟨fb,jb⟩ := spectrum_at_axis y q r hy hr
  have hsum : (1+p*r)+(1+q*r)=1 := by
    rcases hr with rfl|rfl <;> linarith
  unfold diagonalBellCap at c1 c2
  rw [fa,ja] at c1
  rw [fb,jb] at c2
  exact bell_shared_axis_conflict _ _ hsum c1.1 c2.1
    (by linarith [c1.2]) (by linarith [c2.2])

private def singleSat (x y : ℝ) : Prop :=
  (((x=1 ∨ x= -1) ∧ -1<y ∧ y<1) ∨ ((y=1 ∨ y= -1) ∧ -1<x ∧ x<1))

private theorem sat_zero_aux (x y : ℝ) (h : singleSat x y) (hx : x=0) :
    y=1 ∨ y= -1 := by
  simp only [singleSat,hx] at h
  rcases h with hleft|hright
  · rcases hleft.1 with h₁|h₁ <;> norm_num at h₁
  · exact hright.1

/-- The simultaneous diagonal spectrum certified by the bipartite sector
rigidity cannot meet all true Bell PSD bounds. The equality of a saturated
sign would mean equality of two actual kernel axes, excluded here as
explicit pairwise hypotheses, without imposing equal shared norms. -/
private theorem diagonal_bipartite_bell_conflict (t x y z w : ℝ)
    (hx : singleSat x y) (hz : singleSat z w)
    (sum0 : 1+x+z=0) (sum1 : t+y+w=0)
    (k01 : x≠1) (k02 : z≠1)
    (k12y : (y=1 ∧ w=1) → False)
    (k12ny : (y= -1 ∧ w= -1) → False)
    (c01 : diagonalBellCap 1 t x y)
    (c02 : diagonalBellCap 1 t z w)
    (c12 : diagonalBellCap x y z w) : False := by
  rcases hx with ⟨hxs,_⟩|⟨hys,_⟩
  · have xm := hxs.resolve_left k01
    have z0 : z=0 := by linarith
    have ws := sat_zero_aux _ _ hz z0
    rw [z0] at c02 c12
    exact same_saturated_axis_conflict 1 x w t y (Or.inl rfl) hxs ws sum1 c02 c12
  · rcases hz with ⟨hzs,_⟩|⟨hws,_⟩
    · have zm := hzs.resolve_left k02
      have x0 : x=0 := by linarith
      rw [x0] at c01 c12
      exact same_saturated_axis_conflict 1 z y t w (Or.inl rfl) hzs hys
        (by linarith) c01 (swap_sector_cap _ _ _ _ c12)
    · have t0 : t=0 := by
        rcases hys with ey|ey <;> rcases hws with ew|ew
        · exact False.elim (k12y ⟨ey,ew⟩)
        · linarith
        · linarith
        · exact False.elim (k12ny ⟨ey,ew⟩)
      have c10 := swap_cap _ _ _ _ (swap_sector_cap _ _ _ _ c01)
      have c20 := swap_cap _ _ _ _ (swap_sector_cap _ _ _ _ c02)
      rw [t0] at c10 c20
      exact same_saturated_axis_conflict y w 1 x z hys hws (Or.inl rfl)
        (by linarith) c10 c20


private theorem mode_sign_exists (x y : ℂ) (h : x=y ∨ x= -y) :
    ∃ a : ℝ, (a=1 ∨ a= -1) ∧ x=(a:ℂ)*y := by
  rcases h with h|h
  · exact ⟨1,Or.inl rfl,by simpa using h⟩
  · exact ⟨-1,Or.inr rfl,by simpa using h⟩

private noncomputable def scX (t e f : ℝ) := (1+t)/2*e+(1-t)/2*f
private noncomputable def scY (t e f : ℝ) := (1+t)/2*e-(1-t)/2*f

private theorem coords_named (l r m n : ℂ) (t e f : ℝ)
    (he : m*conj n=(e:ℂ)*(l*conj r)) (hf : m*n=(f:ℂ)*(l*r)) :
    ∀ z, singularMap m n t z=diagonalMap l r (scX t e f) (scY t e f) z := by
  intro z
  rw [split_map,diagonal_modes,he,hf]
  unfold scX scY
  push_cast
  ring

private theorem named_single (t e f : ℝ) (ht : -1<t ∧ t<1)
    (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1) :
    singleSat (scX t e f) (scY t e f) := by
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> unfold singleSat
  · left
    exact ⟨Or.inl (by unfold scX; ring), by unfold scY; constructor <;> linarith [ht.1,ht.2]⟩
  · right
    exact ⟨Or.inl (by unfold scY; ring), by unfold scX; constructor <;> linarith [ht.1,ht.2]⟩
  · right
    exact ⟨Or.inr (by unfold scY; ring), by unfold scX; constructor <;> linarith [ht.1,ht.2]⟩
  · left
    exact ⟨Or.inr (by unfold scX; ring), by unfold scY; constructor <;> linarith [ht.1,ht.2]⟩

private theorem charx (t e f : ℝ) (ht : -1<t ∧ t<1)
    (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1) (h : scX t e f=1) :
    e=1 ∧ f=1 := by
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
    unfold scX at h <;> constructor <;> norm_num <;> linarith [ht.1,ht.2]

private theorem chary (t e f : ℝ) (ht : -1<t ∧ t<1)
    (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1) (h : scY t e f=1) :
    e=1 ∧ f= -1 := by
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
    unfold scY at h <;> constructor <;> norm_num <;> linarith [ht.1,ht.2]

private theorem charny (t e f : ℝ) (ht : -1<t ∧ t<1)
    (he : e=1 ∨ e= -1) (hf : f=1 ∨ f= -1) (h : scY t e f= -1) :
    e= -1 ∧ f=1 := by
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;>
    unfold scY at h <;> constructor <;> norm_num <;> linarith [ht.1,ht.2]

private theorem different_signs (ζ η ζ₁ η₁ ζ₂ η₂ : ℂ) (e f g h : ℝ)
    (hn : ζ₁≠0) (hm : η₁≠0)
    (he : ζ₁=(e:ℂ)*ζ) (hf : η₁=(f:ℂ)*η)
    (hg : ζ₂=(g:ℂ)*ζ) (hh : η₂=(h:ℂ)*η)
    (hd : ζ₂= -ζ₁ ∨ η₂= -η₁) :
    ¬ (e=g ∧ f=h) := by
  rintro ⟨re,rf⟩
  rw [← re,← he] at hg
  rw [← rf,← hf] at hh
  rcases hd with e₁|e₂
  · rw [hg] at e₁
    exact hn (by linear_combination (1/2:ℂ)*e₁)
  · rw [hh] at e₂
    exact hm (by linear_combination (1/2:ℂ)*e₂)

/-- For three actual zero-summing bipartite singular maps with orthogonal
kernel representatives, the true Bell cap cannot hold in all three pairs.
The spectral premise is evaluated only on common axes actually realized by
the map equalities, not on supplied axes. Recovering these singular-map and
spectral presentations from the ambient rank-four complement is separate. -/
theorem disjoint_balanced_singular_chart_conflict (l r m n p q : ℂ) (t u v : ℝ)
    (hl : Complex.normSq l=1) (hr : Complex.normSq r=1)
    (hm : Complex.normSq m=1) (hn : Complex.normSq n=1)
    (hp : Complex.normSq p=1) (hq : Complex.normSq q=1)
    (ht : -1<t ∧ t<1) (hu : -1<u ∧ u<1) (hv : -1<v ∧ v<1)
    (h01 : (m*conj l).re+(n*conj r).re=0)
    (h02 : (p*conj l).re+(q*conj r).re=0)
    (h12 : (p*conj m).re+(q*conj n).re=0)
    (h₁ : singularMap l r t 1+singularMap m n u 1+singularMap p q v 1=0)
    (h₂ : singularMap l r t Complex.I+singularMap m n u Complex.I+
      singularMap p q v Complex.I=0)
    (hPSD : ∀ x y z w,
      (∀ a, singularMap m n u a=diagonalMap l r x y a) →
      (∀ a, singularMap p q v a=diagonalMap l r z w a) →
      diagonalBellCap 1 t x y ∧ diagonalBellCap 1 t z w ∧ diagonalBellCap x y z w) :
    False := by
  obtain ⟨⟨xa,ya⟩,⟨xb,yb⟩⟩ := actual_three_singular_maps_rigidity l r m n p q t u v
    hl hr hm hn hp hq ht hu hv h01 h02 h12 h₁ h₂
  obtain ⟨e,es,he⟩ := mode_sign_exists _ _ xa
  obtain ⟨f,fs,hf⟩ := mode_sign_exists _ _ xb
  obtain ⟨g,gs,hg⟩ := mode_sign_exists _ _ ya
  obtain ⟨h,hs,hh⟩ := mode_sign_exists _ _ yb
  have mr : m*conj n≠0 := unit_ne_zero (by simp [Complex.normSq_mul,hm,hn])
  have mn : m*n≠0 := unit_ne_zero (by simp [Complex.normSq_mul,hm,hn])
  have lr : l*conj r≠0 := unit_ne_zero (by simp [Complex.normSq_mul,hl,hr])
  have ll : l*r≠0 := unit_ne_zero (by simp [Complex.normSq_mul,hl,hr])
  have d01 := different_signs _ _ _ _ _ _ 1 1 e f lr ll
    (by simp) (by simp) he hf (actual_antipodal l r m n hl hr hm hn h01)
  have d02 := different_signs _ _ _ _ _ _ 1 1 g h lr ll
    (by simp) (by simp) hg hh (actual_antipodal l r p q hl hr hp hq h02)
  have d12 := different_signs _ _ _ _ _ _ e f g h mr mn he hf hg hh
    (actual_antipodal m n p q hm hn hp hq h12)
  obtain ⟨em1,em2⟩ := cancel_modes l r m n p q t u v h₁ h₂
  rw [he,hg] at em1
  rw [hf,hh] at em2
  have sumpos : (1+t)/2+(1+u)/2*e+(1+v)/2*g=0 := by
    have hZ : (((((1+t)/2+(1+u)/2*e+(1+v)/2*g):ℝ):ℂ))*(l*conj r)=0 := by
      push_cast at em1 ⊢
      linear_combination em1
    have hzr := (mul_eq_zero.mp hZ).resolve_right lr
    exact_mod_cast hzr
  have sumneg : (1-t)/2+(1-u)/2*f+(1-v)/2*h=0 := by
    have hZ : (((((1-t)/2+(1-u)/2*f+(1-v)/2*h):ℝ):ℂ))*(l*r)=0 := by
      push_cast at em2 ⊢
      linear_combination em2
    have hzr := (mul_eq_zero.mp hZ).resolve_right ll
    exact_mod_cast hzr
  obtain ⟨c01,c02,c12⟩ := hPSD _ _ _ _
    (coords_named l r m n u e f he hf) (coords_named l r p q v g h hg hh)
  apply diagonal_bipartite_bell_conflict t _ _ _ _
    (named_single u e f hu es fs) (named_single v g h hv gs hs) _ _ _ _ _ _ c01 c02 c12
  · unfold scX; linarith
  · unfold scY; linarith
  · intro heq
    obtain ⟨k,l⟩ := charx u e f hu es fs heq
    exact d01 ⟨k.symm,l.symm⟩
  · intro heq
    obtain ⟨k,l⟩ := charx v g h hv gs hs heq
    exact d02 ⟨k.symm,l.symm⟩
  · rintro ⟨a,b⟩
    obtain ⟨c,d⟩ := chary u e f hu es fs a
    obtain ⟨j,k⟩ := chary v g h hv gs hs b
    exact d12 ⟨c.trans j.symm,d.trans k.symm⟩
  · rintro ⟨a,b⟩
    obtain ⟨c,d⟩ := charny u e f hu es fs a
    obtain ⟨j,k⟩ := charny v g h hv gs hs b
    exact d12 ⟨c.trans j.symm,d.trans k.symm⟩

end MUB.DisjointBalanced
