/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeRankTwoCubic
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: An exact rank-two companion has cubic upper loss near balance. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic

abbrev F := Fin 4
abbrev Mat := F → F → ℂ
local notation "cc" => starRingEnd ℂ

noncomputable section
def phase : F → ℂ := ![1,Complex.I,-1,-Complex.I]
def source (b : ℝ) (i j : F) : ℂ := ((1-b:ℝ):ℂ)+(b:ℂ)*phase i*cc (phase j)
def comp (a d : F → ℂ) (i j : F) : ℂ := cc (a i)*(a j)+cc (d i)*(d j)
def calibrated (b t : ℝ) (C : Mat) (i j : F) : ℂ :=
  2*source b i j^2*C i j - (if i=j then 1 else 0) - ((1-t:ℝ):ℂ)
def test (A : Mat) (z : F → ℂ) : ℂ :=
  ∑ i:F, ∑ j:F, cc (z i)*A i j*z j
def Positive (A : Mat) : Prop := ∀ z, 0 ≤ (test A z).re

def physical (b t : ℝ) : Prop :=
  ∃ a d : F → ℂ, (∀ i,comp a d i i=1) ∧ Positive (calibrated b t (comp a d))

def w0 : F → ℂ := fun _ => 1
def w1 : F → ℂ := fun i => cc (phase i)
def w2 : F → ℂ := fun i => phase i^2
def w3 : F → ℂ := phase

def spinA (a c : ℝ) (i : F) : ℂ := (a:ℂ)*w0 i-(c:ℂ)*w2 i
def spinD (e f : ℝ) (i : F) : ℂ := (e:ℂ)*w1 i+(f:ℂ)*w3 i

def kernel (x y : F → ℂ) (i j : F) : ℂ := cc (x i)*y j
def form (z w : F → ℂ) : ℂ := ∑ i : F, z i*w i

private theorem test_kernel (x y z : F → ℂ) :
    test (kernel x y) z = cc (form z x)*form z y := by
  simp only [test, form, kernel, map_sum, map_mul, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem physical_diag (a c e f : ℝ)
    (h : a^2+c^2+e^2+f^2=1) (hx : a*c=e*f) (i : F) :
    comp (spinA a c) (spinD e f) i i=1 := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [comp,spinA,spinD,w0,w1,w2,w3,phase,map_sub,map_add,map_mul,map_pow,
      Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,Complex.I_sq] <;>
    nlinarith only [h,hx]

private def delta (b : ℝ) (i j : F) : ℝ :=
  let x : ℝ := 4*(2*b-1)^2
  (![![-4,0,x,0],![0,4,0,-x],![x,0,-4,0],![0,-x,0,4]] : F → F → ℝ) i j

set_option maxHeartbeats 2500000 in
private theorem raw_matrix_modes (b t a c e f : ℝ) (i j : F) :
    let A : ℝ := 2*b^2
    let B : ℝ := 2*(1-b)^2
    let q : ℝ := 4*b*(1-b)
    let c0 : ℝ := B*a^2+q*f^2+A*c^2-5/4+t
    let c1 : ℝ := B*e^2+q*a^2+A*f^2-1/4
    let c2 : ℝ := B*c^2+q*e^2+A*a^2-1/4
    let c3 : ℝ := B*f^2+q*c^2+A*e^2-1/4
    let d : ℝ := (B+A-q)*a*c
    calibrated b t (comp (spinA a c) (spinD e f)) i j =
      (c0:ℂ)*kernel w0 w0 i j+(c1:ℂ)*kernel w1 w1 i j+
      (c2:ℂ)*kernel w2 w2 i j+(c3:ℂ)*kernel w3 w3 i j
       -(d:ℂ)*(kernel w0 w2 i j+kernel w2 w0 i j)
       +(d:ℂ)*(kernel w1 w3 i j+kernel w3 w1 i j) + ((delta b i j * (a*c-e*f):ℝ):ℂ) := by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [delta,calibrated,source,comp,spinA,spinD,kernel,w0,w1,w2,w3,phase,
      Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.add_im,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,Complex.I_sq,
      Complex.ofReal_re,Complex.ofReal_im,pow_two] <;> ring

private theorem matrix_modes (b t a c e f : ℝ) (hx : a*c=e*f) (i j : F) :
    let A : ℝ := 2*b^2
    let B : ℝ := 2*(1-b)^2
    let q : ℝ := 4*b*(1-b)
    let c0 : ℝ := B*a^2+q*f^2+A*c^2-5/4+t
    let c1 : ℝ := B*e^2+q*a^2+A*f^2-1/4
    let c2 : ℝ := B*c^2+q*e^2+A*a^2-1/4
    let c3 : ℝ := B*f^2+q*c^2+A*e^2-1/4
    let d : ℝ := (B+A-q)*a*c
    calibrated b t (comp (spinA a c) (spinD e f)) i j =
      (c0:ℂ)*kernel w0 w0 i j+(c1:ℂ)*kernel w1 w1 i j+
      (c2:ℂ)*kernel w2 w2 i j+(c3:ℂ)*kernel w3 w3 i j
       -(d:ℂ)*(kernel w0 w2 i j+kernel w2 w0 i j)
       +(d:ℂ)*(kernel w1 w3 i j+kernel w3 w1 i j) := by
  have H := raw_matrix_modes b t a c e f i j
  dsimp only at H ⊢
  simpa [hx] using H

def block (c0 c1 c2 c3 d : ℝ) (i j : F) : ℂ :=
      (c0:ℂ)*kernel w0 w0 i j+(c1:ℂ)*kernel w1 w1 i j+
      (c2:ℂ)*kernel w2 w2 i j+(c3:ℂ)*kernel w3 w3 i j
       -(d:ℂ)*(kernel w0 w2 i j+kernel w2 w0 i j)
       +(d:ℂ)*(kernel w1 w3 i j+kernel w3 w1 i j)

private theorem power_pair (x y : ℂ) :
    -(x.re^2+x.im^2+y.re^2+y.im^2) ≤ 2*(cc x*y).re ∧
    2*(cc x*y).re ≤ x.re^2+x.im^2+y.re^2+y.im^2 := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  exact ⟨by nlinarith only [sq_nonneg (x.re+y.re),sq_nonneg (x.im+y.im)],
    by nlinarith only [sq_nonneg (x.re-y.re),sq_nonneg (x.im-y.im)]⟩

private theorem block_psd (c0 c1 c2 c3 d : ℝ) (hd : 0≤d)
    (h0 : d≤c0) (h1 : d≤c1) (h2 : d≤c2) (h3 : d≤c3) :
    Positive (block c0 c1 c2 c3 d) := by
  intro z
  let x0 := form z w0
  let x1 := form z w1
  let x2 := form z w2
  let x3 := form z w3
  have H : test (block c0 c1 c2 c3 d) z =
      (c0:ℂ)*(cc x0*x0)+(c1:ℂ)*(cc x1*x1)+(c2:ℂ)*(cc x2*x2)+(c3:ℂ)*(cc x3*x3)
      -(d:ℂ)*(cc x0*x2+cc x2*x0)+(d:ℂ)*(cc x1*x3+cc x3*x1) := by
    simp only [x0,x1,x2,x3, ← test_kernel]
    simp only [test, block, Finset.mul_sum, ←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [H]
  have p0 := mul_nonneg (sub_nonneg.mpr h0) (add_nonneg (sq_nonneg x0.re) (sq_nonneg x0.im))
  have p1 := mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (sq_nonneg x1.re) (sq_nonneg x1.im))
  have p2 := mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (sq_nonneg x2.re) (sq_nonneg x2.im))
  have p3 := mul_nonneg (sub_nonneg.mpr h3) (add_nonneg (sq_nonneg x3.re) (sq_nonneg x3.im))
  have p02 := mul_le_mul_of_nonneg_left (power_pair x0 x2).2 hd
  have p13 := mul_le_mul_of_nonneg_left (power_pair x1 x3).1 hd
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,sub_zero] at p02 p13 ⊢
  nlinarith only [p0,p1,p2,p3,p02,p13]

private theorem scalar_margins (s : ℝ) (hs : 0≤s) (hs' : s≤1/32) :
    let u := 1/2+s
    let v := 3/2*s^2+12*s^3
    let A : ℝ := (1-s)^2/2
    let B : ℝ := (1+s)^2/2
    let q : ℝ := 1-s^2
    let e0 := u*(1-v)
    let e1 := u*v
    let e2 := (1-u)*v
    let e3 := (1-u)*(1-v)
    (2*s^3 ≤ B*e0+q*e3+A*e2-5/4+(1/2+12*s^3)) ∧
    (2*s^3 ≤ B*e1+q*e0+A*e3-1/4) ∧
    (2*s^3 ≤ B*e2+q*e1+A*e0-1/4) ∧
    (2*s^3 ≤ B*e3+q*e2+A*e1-1/4) := by
  dsimp
  have h3 : 0≤s^3 := by positivity
  have h4 : 0≤s^4 := by positivity
  have h5 : 0≤s^5 := by positivity
  have h6 : 0≤s^6 := by positivity
  have hs1 : s≤1 := by linarith
  have up4 : s^4≤s^3/32 := by nlinarith only [mul_le_mul_of_nonneg_left hs' h3]
  have up5 : s^5≤s^3/32 := by
    have z : s^5≤s^4 := by nlinarith only [mul_le_mul_of_nonneg_left hs1 h4]
    exact z.trans up4
  have up6 : s^6≤s^3/32 := by
    have z : s^6≤s^5 := by nlinarith only [mul_le_mul_of_nonneg_left hs1 h5]
    exact z.trans up5
  have up3 : s^3≤1/32 := by
    have z : s^2≤s := by nlinarith only [mul_le_mul_of_nonneg_left hs1 hs]
    have y : s^3≤s^2 := by nlinarith only [mul_le_mul_of_nonneg_left hs1 (sq_nonneg s)]
    exact y.trans (z.trans hs')
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [h3,h5,up4,up6]
  · nlinarith only [up3,h4,h5,h6]
  · nlinarith only [h3,h4,up5,up6]
  · nlinarith only [h3,h6,up5,up4]

/-- Actual two-spinor companion for the lower-latitude side. The coefficients on
    all four Fourier modes are positive off balance, but the Fourier Gram has
    rank two by a parity block construction. No averaging is used. -/
theorem rank_two_cubic_feasible (s : ℝ) (hs : 0≤s) (hs' : s≤1/32) :
    physical ((1-s)/2) (1/2+12*s^3) := by
  let u : ℝ := 1/2+s
  let v : ℝ := 3/2*s^2+12*s^3
  let a := Real.sqrt u*Real.sqrt (1-v)
  let c := Real.sqrt (1-u)*Real.sqrt v
  let e := Real.sqrt u*Real.sqrt v
  let f := Real.sqrt (1-u)*Real.sqrt (1-v)
  have hu0 : 0≤u := by dsimp [u]; linarith
  have hu1 : 0≤1-u := by dsimp [u]; linarith
  have hv0 : 0≤v := by dsimp [v]; positivity
  have hvsmall : v≤2*s^2 := by
    dsimp [v]
    nlinarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg s),sq_nonneg s]
  have hv1 : 0≤1-v := by
    have hs2 : s^2≤s := by
      nlinarith only [mul_le_mul_of_nonneg_left (show s≤1 by linarith) hs]
    linarith
  have aa : a^2=u*(1-v) := by dsimp [a]; rw [mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hv1]
  have ca : c^2=(1-u)*v := by dsimp [c]; rw [mul_pow, Real.sq_sqrt hu1, Real.sq_sqrt hv0]
  have ea : e^2=u*v := by dsimp [e]; rw [mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hv0]
  have fa : f^2=(1-u)*(1-v) := by
    dsimp [f]; rw [mul_pow, Real.sq_sqrt hu1, Real.sq_sqrt hv1]
  have cross : a*c=e*f := by dsimp [a,c,e,f]; ring
  have sum : a^2+c^2+e^2+f^2=1 := by rw [aa,ca,ea,fa]; ring
  have a0 : 0≤a := by dsimp [a]; positivity
  have c0 : 0≤c := by dsimp [c]; positivity
  have a1 : a≤1 := by
    have h := mul_le_mul_of_nonneg_left (show 1-v≤1 by linarith) hu0
    have h' : a^2≤1 := by rw [aa]; linarith
    nlinarith only [h', sq_nonneg (a-1)]
  have cs : c≤s := by
    have h := mul_le_mul_of_nonneg_right (show 1-u≤1/2 by dsimp [u]; linarith) hv0
    have h' : c^2≤s^2 := by rw [ca]; linarith
    by_contra! hc
    have hc' := mul_pos (sub_pos.mpr hc) (show 0<c+s by linarith)
    nlinarith only [h',hc']
  have ac : a*c≤s := (mul_le_mul_of_nonneg_right a1 c0).trans (by simpa using cs)
  have hdn : 0≤2*s^2*a*c := by positivity
  have hd : 2*s^2*a*c≤2*s^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left ac (sq_nonneg s)]
  refine ⟨spinA a c,spinD e f,physical_diag a c e f sum cross,?_⟩
  let b := (1-s)/2
  let t := 1/2+12*s^3
  let A := (1-s)^2/2
  let B := (1+s)^2/2
  let q := 1-s^2
  have hA : 2*b^2=A := by dsimp [A,b]; ring
  have hB : 2*(1-b)^2=B := by dsimp [B,b]; ring
  have hq : 4*b*(1-b)=q := by dsimp [b,q]; ring
  have heq : (B+A-q)*a*c=2*s^2*a*c := by dsimp [A,B,q]; ring
  have eq : calibrated b t (comp (spinA a c) (spinD e f)) =
      block (B*a^2+q*f^2+A*c^2-5/4+t) (B*e^2+q*a^2+A*f^2-1/4)
        (B*c^2+q*e^2+A*a^2-1/4) (B*f^2+q*c^2+A*e^2-1/4) (2*s^2*a*c) := by
    funext i j
    have H := matrix_modes b t a c e f cross i j
    dsimp only at H
    rw [hA,hB,hq,heq] at H
    exact H
  change Positive (calibrated b t (comp (spinA a c) (spinD e f)))
  rw [eq,aa,ca,ea,fa]
  obtain ⟨h0,h1,h2,h3⟩ := scalar_margins s hs hs'
  exact block_psd _ _ _ _ _ hdn (hd.trans h0) (hd.trans h1) (hd.trans h2) (hd.trans h3)

private theorem half_cubic_scalar_margins (s : ℝ) (hs : 0≤s) (hs' : s≤1/4096) :
    let u := 1/2+s-19/4*s^3
    let v := 3/2*s^2+13/4*s^3
    let A : ℝ := (1-s)^2/2
    let B : ℝ := (1+s)^2/2
    let q : ℝ := 1-s^2
    let e0 := u*(1-v)
    let e1 := u*v
    let e2 := (1-u)*v
    let e3 := (1-u)*(1-v)
    (99/80*s^3 ≤ B*e0+q*e3+A*e2-5/4+(1/2+s^3/2)) ∧
    (99/80*s^3 ≤ B*e1+q*e0+A*e3-1/4) ∧
    (99/80*s^3 ≤ B*e2+q*e1+A*e0-1/4) ∧
    (99/80*s^3 ≤ B*e3+q*e2+A*e1-1/4) := by
  dsimp
  have p3 : 0≤s^3 := by positivity
  have p4 : 0≤s^4 := by positivity
  have p5 : 0≤s^5 := by positivity
  have p6 : 0≤s^6 := by positivity
  have p7 : 0≤s^7 := by positivity
  have p8 : 0≤s^8 := by positivity
  have h1 : s≤1 := by linarith
  have d4 : s^4≤s^3/4096 := by nlinarith only [mul_le_mul_of_nonneg_left hs' p3]
  have d5 : s^5≤s^3/4096 := (show s^5≤s^4 by nlinarith only [mul_le_mul_of_nonneg_left h1 p4]).trans d4
  have d6 : s^6≤s^3/4096 := (show s^6≤s^5 by nlinarith only [mul_le_mul_of_nonneg_left h1 p5]).trans d5
  have d7 : s^7≤s^3/4096 := (show s^7≤s^6 by nlinarith only [mul_le_mul_of_nonneg_left h1 p6]).trans d6
  have d8 : s^8≤s^3/4096 := (show s^8≤s^7 by nlinarith only [mul_le_mul_of_nonneg_left h1 p7]).trans d7
  have d3 : s^3≤1/4096 := by
    have b2 : s^2≤s := by nlinarith only [mul_le_mul_of_nonneg_left h1 hs]
    have b3 : s^3≤s^2 := by nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg s)]
    exact b3.trans (b2.trans hs')
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [p3,p7,p8,d4,d5,d6]
  · nlinarith only [d3,d4,p5,p6,d7,d8]
  · nlinarith only [p3,p4,d5,d6,p7,p8]
  · nlinarith only [p3,p4,p5,p6,d7,d8]

/-- Actual two-spinor companion for the lower-latitude side. The coefficients on
    all four Fourier modes are positive off balance, but the Fourier Gram has
    rank two by a parity block construction. No averaging is used. -/
theorem rank_two_half_cubic_feasible (s : ℝ) (hs : 0≤s) (hs' : s≤1/4096) :
    physical ((1-s)/2) (1/2+s^3/2) := by
  let u : ℝ := 1/2+s-19/4*s^3
  let v : ℝ := 3/2*s^2+13/4*s^3
  let a := Real.sqrt u*Real.sqrt (1-v)
  let c := Real.sqrt (1-u)*Real.sqrt v
  let e := Real.sqrt u*Real.sqrt v
  let f := Real.sqrt (1-u)*Real.sqrt (1-v)
  have hs2 : s^2≤s := by
    nlinarith only [mul_le_mul_of_nonneg_left (show s≤1 by linarith) hs]
  have hs3 : s^3≤s^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show s≤1 by linarith) (sq_nonneg s)]
  have hu0 : 0≤u := by dsimp [u]; nlinarith only [hs3,hs2,hs']
  have hu1 : 0≤1-u := by dsimp [u]; nlinarith only [hs',show 0≤s^3 by positivity]
  have hv0 : 0≤v := by dsimp [v]; positivity
  have hvsmall : v≤(99/80*s)^2 := by
    dsimp [v]
    nlinarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg s),sq_nonneg s]
  have hv1 : 0≤1-v := by
    have h : (99/80*s)^2≤(99/80)^2 * s := by nlinarith only [hs2]
    linarith
  have aa : a^2=u*(1-v) := by dsimp [a]; rw [mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hv1]
  have ca : c^2=(1-u)*v := by dsimp [c]; rw [mul_pow, Real.sq_sqrt hu1, Real.sq_sqrt hv0]
  have ea : e^2=u*v := by dsimp [e]; rw [mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hv0]
  have fa : f^2=(1-u)*(1-v) := by
    dsimp [f]; rw [mul_pow, Real.sq_sqrt hu1, Real.sq_sqrt hv1]
  have cross : a*c=e*f := by dsimp [a,c,e,f]; ring
  have sum : a^2+c^2+e^2+f^2=1 := by rw [aa,ca,ea,fa]; ring
  have hac0 : 0≤a*c := by positivity
  have hprod : u*(1-u)≤1/4 := by nlinarith only [sq_nonneg (u-1/2)]
  have hvu : v*(1-v)≤v := by nlinarith only [sq_nonneg v]
  have hsq : (a*c)^2≤(99/160*s)^2 := by
    rw [mul_pow,aa,ca]
    have hA := mul_le_mul_of_nonneg_right hprod (mul_nonneg hv0 hv1)
    nlinarith only [hA,hvu,hvsmall]
  have ac : a*c≤99/160*s := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<a*c+99/160*s by linarith)
    nlinarith only [hh,hsq]
  have hdn : 0≤2*s^2*a*c := by positivity
  have hd : 2*s^2*a*c≤99/80*s^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left ac (sq_nonneg s)]
  refine ⟨spinA a c,spinD e f,physical_diag a c e f sum cross,?_⟩
  let b := (1-s)/2
  let t := 1/2+s^3/2
  let A := (1-s)^2/2
  let B := (1+s)^2/2
  let q := 1-s^2
  have hA : 2*b^2=A := by dsimp [A,b]; ring
  have hB : 2*(1-b)^2=B := by dsimp [B,b]; ring
  have hq : 4*b*(1-b)=q := by dsimp [b,q]; ring
  have heq : (B+A-q)*a*c=2*s^2*a*c := by dsimp [A,B,q]; ring
  have eq : calibrated b t (comp (spinA a c) (spinD e f)) =
      block (B*a^2+q*f^2+A*c^2-5/4+t) (B*e^2+q*a^2+A*f^2-1/4)
        (B*c^2+q*e^2+A*a^2-1/4) (B*f^2+q*c^2+A*e^2-1/4) (2*s^2*a*c) := by
    funext i j
    have H := matrix_modes b t a c e f cross i j
    dsimp only at H
    rw [hA,hB,hq,heq] at H
    exact H
  change Positive (calibrated b t (comp (spinA a c) (spinD e f)))
  rw [eq,aa,ca,ea,fa]
  obtain ⟨h0,h1,h2,h3⟩ := half_cubic_scalar_margins s hs hs'
  exact block_psd _ _ _ _ _ hdn (hd.trans h0) (hd.trans h1) (hd.trans h2) (hd.trans h3)


end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.rank_two_cubic_feasible
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.rank_two_half_cubic_feasible

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticMargins
noncomputable section
def eval (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => c + x * eval x cs

def bound (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => |c| + x * bound x cs

theorem bound_nonneg {r : ℝ} (hr : 0 ≤ r) (cs : List ℝ) :
    0 ≤ bound r cs := by
  induction cs with
  | nil => simp [bound]
  | cons c cs ih => simp only [bound]; positivity

theorem eval_abs_le {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (cs : List ℝ) :
    |eval x cs| ≤ bound r cs := by
  induction cs with
  | nil => simp [eval,bound]
  | cons c cs ih =>
    simp only [eval,bound]
    calc
      |c + x * eval x cs| ≤ |c| + |x * eval x cs| := abs_add_le _ _
      _ = |c| + x * |eval x cs| := by rw [abs_mul,abs_of_nonneg hx]
      _ ≤ |c| + r * bound r cs := by
        exact add_le_add_right (mul_le_mul hxr ih (abs_nonneg _) (hx.trans hxr)) _

theorem eval_pos {x r c : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r)
    (cs : List ℝ) (h : r * bound r cs < c) : 0 < eval x (c::cs) := by
  unfold eval
  have ha := eval_abs_le hx hxr cs
  have hb := bound_nonneg (hx.trans hxr) cs
  have hc : -(bound r cs) ≤ eval x cs := (abs_le.mp ha).1
  have hd := mul_le_mul_of_nonneg_left hc hx
  have he := mul_le_mul_of_nonneg_right hxr hb
  nlinarith only [hd,he,h]

def normalizer (s : ℝ) : ℝ := (3284585/262144) * s^8 + (45373/4096) * s^6 + (1) * s^0
theorem normalizer_pos (s : ℝ) (hs : 0 < s) (hr : s ≤ 1/256) :
    0 < normalizer s := by
  have h := eval_pos hs.le hr ([0, 0, 0, 0, 0, 45373/4096, 0, 3284585/262144] : List ℝ) (c := (1 : ℝ)) (by norm_num [bound, abs_of_nonneg, abs_of_nonpos])
  have he : normalizer s = s^0 * eval s ((1 : ℝ) :: [0, 0, 0, 0, 0, 45373/4096, 0, 3284585/262144]) := by
    unfold normalizer
    simp only [eval]
    ring
  rw [he]
  exact mul_pos (pow_pos hs _) h

#print axioms normalizer_pos

def highDiag (s : ℝ) : ℝ := (275633/65536) * s^10 + ((-3328529/524288)) * s^9 + (4030313/1048576) * s^8 + (27683/16384) * s^7 + (55357/16384) * s^6 + ((-1451/1024)) * s^5 + (5/8) * s^4 + ((-15/8)) * s^3 + (1/4) * s^0
theorem highDiag_pos (s : ℝ) (hs : 0 < s) (hr : s ≤ 1/256) :
    0 < highDiag s := by
  have h := eval_pos hs.le hr ([0, 0, (-15/8), 5/8, (-1451/1024), 55357/16384, 27683/16384, 4030313/1048576, (-3328529/524288), 275633/65536] : List ℝ) (c := (1/4 : ℝ)) (by norm_num [bound, abs_of_nonneg, abs_of_nonpos])
  have he : highDiag s = s^0 * eval s ((1/4 : ℝ) :: [0, 0, (-15/8), 5/8, (-1451/1024), 55357/16384, 27683/16384, 4030313/1048576, (-3328529/524288), 275633/65536]) := by
    unfold highDiag
    simp only [eval]
    ring
  rw [he]
  exact mul_pos (pow_pos hs _) h

#print axioms highDiag_pos

def highDet (s : ℝ) : ℝ := (18283863386943/1099511627776) * s^20 + ((-17653969075505/549755813888)) * s^18 + ((-5460247984635/68719476736)) * s^16 + ((-276325717931/4294967296)) * s^14 + (15934867/67108864) * s^12 + (2597879/4194304) * s^10 + ((-417691/262144)) * s^8 + (9601/16384) * s^6 + ((-101/256)) * s^4 + (5/16) * s^2
theorem highDet_pos (s : ℝ) (hs : 0 < s) (hr : s ≤ 1/256) :
    0 < highDet s := by
  have h := eval_pos hs.le hr ([0, (-101/256), 0, 9601/16384, 0, (-417691/262144), 0, 2597879/4194304, 0, 15934867/67108864, 0, (-276325717931/4294967296), 0, (-5460247984635/68719476736), 0, (-17653969075505/549755813888), 0, 18283863386943/1099511627776] : List ℝ) (c := (5/16 : ℝ)) (by norm_num [bound, abs_of_nonneg, abs_of_nonpos])
  have he : highDet s = s^2 * eval s ((5/16 : ℝ) :: [0, (-101/256), 0, 9601/16384, 0, (-417691/262144), 0, 2597879/4194304, 0, 15934867/67108864, 0, (-276325717931/4294967296), 0, (-5460247984635/68719476736), 0, (-17653969075505/549755813888), 0, 18283863386943/1099511627776]) := by
    unfold highDet
    simp only [eval]
    ring
  rw [he]
  exact mul_pos (pow_pos hs _) h

#print axioms highDet_pos

def scaledSchurDiag (s : ℝ) : ℝ := (1020933358187636952135/2305843009213693952) * s^32 + ((-89433566687376678865/144115188075855872)) * s^30 + ((-1497075600526680929695/576460752303423488)) * s^28 + ((-102470950759249929967/36028797018963968)) * s^26 + ((-6094290573742586175/9007199254740992)) * s^24 + (185378548508268313/281474976710656) * s^22 + ((-660599096180395/35184372088832)) * s^20 + ((-23014606281735/549755813888)) * s^18 + (269775638477/17179869184) * s^16 + ((-2198616123/134217728)) * s^14 + (2092590513/134217728) * s^12 + ((-6412131/2097152)) * s^10 + ((-24059/131072)) * s^8 + (21/4096) * s^6
theorem scaledSchurDiag_pos (s : ℝ) (hs : 0 < s) (hr : s ≤ 1/256) :
    0 < scaledSchurDiag s := by
  have h := eval_pos hs.le hr ([0, (-24059/131072), 0, (-6412131/2097152), 0, 2092590513/134217728, 0, (-2198616123/134217728), 0, 269775638477/17179869184, 0, (-23014606281735/549755813888), 0, (-660599096180395/35184372088832), 0, 185378548508268313/281474976710656, 0, (-6094290573742586175/9007199254740992), 0, (-102470950759249929967/36028797018963968), 0, (-1497075600526680929695/576460752303423488), 0, (-89433566687376678865/144115188075855872), 0, 1020933358187636952135/2305843009213693952] : List ℝ) (c := (21/4096 : ℝ)) (by norm_num [bound, abs_of_nonneg, abs_of_nonpos])
  have he : scaledSchurDiag s = s^6 * eval s ((21/4096 : ℝ) :: [0, (-24059/131072), 0, (-6412131/2097152), 0, 2092590513/134217728, 0, (-2198616123/134217728), 0, 269775638477/17179869184, 0, (-23014606281735/549755813888), 0, (-660599096180395/35184372088832), 0, 185378548508268313/281474976710656, 0, (-6094290573742586175/9007199254740992), 0, (-102470950759249929967/36028797018963968), 0, (-1497075600526680929695/576460752303423488), 0, (-89433566687376678865/144115188075855872), 0, 1020933358187636952135/2305843009213693952]) := by
    unfold scaledSchurDiag
    simp only [eval]
    ring
  rw [he]
  exact mul_pos (pow_pos hs _) h

#print axioms scaledSchurDiag_pos

def scaledSchurOtherDiag (s : ℝ) : ℝ := (19737814487336094303/1152921504606846976) * s^30 + ((-16154133438151041389/576460752303423488)) * s^28 + ((-1638459914774664061/36028797018963968)) * s^26 + ((-1990309709178178625/9007199254740992)) * s^24 + ((-83915964911552537/281474976710656)) * s^22 + ((-7049854862921685/35184372088832)) * s^20 + ((-30119752025803/549755813888)) * s^18 + ((-187456433215/17179869184)) * s^16 + ((-16003236745/1073741824)) * s^14 + ((-1203392857/134217728)) * s^12 + (6762001/2097152) * s^10 + ((-74529/131072)) * s^8 + (5/2048) * s^6
theorem scaledSchurOtherDiag_pos (s : ℝ) (hs : 0 < s) (hr : s ≤ 1/256) :
    0 < scaledSchurOtherDiag s := by
  have h := eval_pos hs.le hr ([0, (-74529/131072), 0, 6762001/2097152, 0, (-1203392857/134217728), 0, (-16003236745/1073741824), 0, (-187456433215/17179869184), 0, (-30119752025803/549755813888), 0, (-7049854862921685/35184372088832), 0, (-83915964911552537/281474976710656), 0, (-1990309709178178625/9007199254740992), 0, (-1638459914774664061/36028797018963968), 0, (-16154133438151041389/576460752303423488), 0, 19737814487336094303/1152921504606846976] : List ℝ) (c := (5/2048 : ℝ)) (by norm_num [bound, abs_of_nonneg, abs_of_nonpos])
  have he : scaledSchurOtherDiag s = s^6 * eval s ((5/2048 : ℝ) :: [0, (-74529/131072), 0, 6762001/2097152, 0, (-1203392857/134217728), 0, (-16003236745/1073741824), 0, (-187456433215/17179869184), 0, (-30119752025803/549755813888), 0, (-7049854862921685/35184372088832), 0, (-83915964911552537/281474976710656), 0, (-1990309709178178625/9007199254740992), 0, (-1638459914774664061/36028797018963968), 0, (-16154133438151041389/576460752303423488), 0, 19737814487336094303/1152921504606846976]) := by
    unfold scaledSchurOtherDiag
    simp only [eval]
    ring
  rw [he]
  exact mul_pos (pow_pos hs _) h

#print axioms scaledSchurOtherDiag_pos

def scaledSchurDet (s : ℝ) : ℝ := (20150993227840630583576251764389857186905/2658455991569831745807614120560689152) * s^62 + ((-30614078885352677354290637006300892964275/1329227995784915872903807060280344576)) * s^60 + ((-40996992576197384030579073613055737934963/664613997892457936451903530140172288)) * s^58 + (4512636281400576599215702797576047107575/332306998946228968225951765070086144) * s^56 + (22564702125444849836686658535990441781975/83076749736557242056487941267521536) * s^54 + (3190879795773904916224714326624478913975/5192296858534827628530496329220096) * s^52 + (1288996186242988678920530710811850093315/1298074214633706907132624082305024) * s^50 + (96654025924986039975097840308539707697/81129638414606681695789005144064) * s^48 + (4865250135233327363717564454625409115/5070602400912917605986812821504) * s^46 + (65018871612960630920354081597255387/158456325028528675187087900672) * s^44 + (20337727147371576260037505450113/2475880078570760549798248448) * s^42 + ((-56362645087412584622948615826441/1237940039285380274899124224)) * s^40 + (306375066292187202061598306267/19342813113834066795298816) * s^38 + (11112137555183940072157923475/604462909807314587353088) * s^36 + ((-518554553685572904689890977/37778931862957161709568)) * s^34 + (1078843443623435740286659/2361183241434822606848) * s^32 + (49181441448399614917211/73786976294838206464) * s^30 + ((-2362504146774640500915/2305843009213693952)) * s^28 + (46452376606448250233/72057594037927936) * s^26 + ((-4301806756732611065/18014398509481984)) * s^24 + (14351177453671777/281474976710656) * s^22 + (71840309126809/8796093022208) * s^20 + ((-5114427781359/549755813888)) * s^18 + (69539824953/17179869184) * s^16 + ((-431343749/536870912)) * s^14 + (105/8388608) * s^12
theorem scaledSchurDet_pos (s : ℝ) (hs : 0 < s) (hr : s ≤ 1/256) :
    0 < scaledSchurDet s := by
  have h := eval_pos hs.le hr ([0, (-431343749/536870912), 0, 69539824953/17179869184, 0, (-5114427781359/549755813888), 0, 71840309126809/8796093022208, 0, 14351177453671777/281474976710656, 0, (-4301806756732611065/18014398509481984), 0, 46452376606448250233/72057594037927936, 0, (-2362504146774640500915/2305843009213693952), 0, 49181441448399614917211/73786976294838206464, 0, 1078843443623435740286659/2361183241434822606848, 0, (-518554553685572904689890977/37778931862957161709568), 0, 11112137555183940072157923475/604462909807314587353088, 0, 306375066292187202061598306267/19342813113834066795298816, 0, (-56362645087412584622948615826441/1237940039285380274899124224), 0, 20337727147371576260037505450113/2475880078570760549798248448, 0, 65018871612960630920354081597255387/158456325028528675187087900672, 0, 4865250135233327363717564454625409115/5070602400912917605986812821504, 0, 96654025924986039975097840308539707697/81129638414606681695789005144064, 0, 1288996186242988678920530710811850093315/1298074214633706907132624082305024, 0, 3190879795773904916224714326624478913975/5192296858534827628530496329220096, 0, 22564702125444849836686658535990441781975/83076749736557242056487941267521536, 0, 4512636281400576599215702797576047107575/332306998946228968225951765070086144, 0, (-40996992576197384030579073613055737934963/664613997892457936451903530140172288), 0, (-30614078885352677354290637006300892964275/1329227995784915872903807060280344576), 0, 20150993227840630583576251764389857186905/2658455991569831745807614120560689152] : List ℝ) (c := (105/8388608 : ℝ)) (by norm_num [bound, abs_of_nonneg, abs_of_nonpos])
  have he : scaledSchurDet s = s^12 * eval s ((105/8388608 : ℝ) :: [0, (-431343749/536870912), 0, 69539824953/17179869184, 0, (-5114427781359/549755813888), 0, 71840309126809/8796093022208, 0, 14351177453671777/281474976710656, 0, (-4301806756732611065/18014398509481984), 0, 46452376606448250233/72057594037927936, 0, (-2362504146774640500915/2305843009213693952), 0, 49181441448399614917211/73786976294838206464, 0, 1078843443623435740286659/2361183241434822606848, 0, (-518554553685572904689890977/37778931862957161709568), 0, 11112137555183940072157923475/604462909807314587353088, 0, 306375066292187202061598306267/19342813113834066795298816, 0, (-56362645087412584622948615826441/1237940039285380274899124224), 0, 20337727147371576260037505450113/2475880078570760549798248448, 0, 65018871612960630920354081597255387/158456325028528675187087900672, 0, 4865250135233327363717564454625409115/5070602400912917605986812821504, 0, 96654025924986039975097840308539707697/81129638414606681695789005144064, 0, 1288996186242988678920530710811850093315/1298074214633706907132624082305024, 0, 3190879795773904916224714326624478913975/5192296858534827628530496329220096, 0, 22564702125444849836686658535990441781975/83076749736557242056487941267521536, 0, 4512636281400576599215702797576047107575/332306998946228968225951765070086144, 0, (-40996992576197384030579073613055737934963/664613997892457936451903530140172288), 0, (-30614078885352677354290637006300892964275/1329227995784915872903807060280344576), 0, 20150993227840630583576251764389857186905/2658455991569831745807614120560689152]) := by
    unfold scaledSchurDet
    simp only [eval]
    ring
  rw [he]
  exact mul_pos (pow_pos hs _) h

#print axioms scaledSchurDet_pos

/-- Exact numerators before dividing by the total Fourier norm. -/
def A (s : ℝ) := (1-s)^2/2
def B (s : ℝ) := (1+s)^2/2
def q (s : ℝ) := 1-s^2
def E : ℝ := 3/4
def e : ℝ := E^2
def C : ℝ := 1/128
def a (s : ℝ) := 1/2-3*e*s^2/2+(C-9*e^2/4+7*e/2-1/4)*s^4
def f (s : ℝ) := s+(1-9*e)*s^3
def h (s : ℝ) := 1+(e-1)*s^2+(-2*C-e^2/2+12*e-2)*s^4
def t (s : ℝ) := 1/2+(17/8)*s^4
def e₀ (s : ℝ) := (a s+f s/2)^2+e*s^2/2
def e₁ (s : ℝ) := e*s^2+(f s)^2/2
def e₂ (s : ℝ) := (a s-f s/2)^2+e*s^2/2
def e₃ (s : ℝ) := (h s)^2/2
def Q (s : ℝ) := e₀ s+e₁ s+e₂ s+e₃ s
def d₀ (s : ℝ) := B s*e₀ s+q s*e₃ s+A s*e₂ s-Q s*(5/4-t s)
def d₁ (s : ℝ) := B s*e₁ s+q s*e₀ s+A s*e₃ s-Q s/4
def d₂ (s : ℝ) := B s*e₂ s+q s*e₁ s+A s*e₀ s-Q s/4
def d₃ (s : ℝ) := B s*e₃ s+q s*e₂ s+A s*e₁ s-Q s/4
def z (s : ℝ) := (a s)^2-(f s)^2/4-e*s^2/2
def w (s : ℝ) := f s*h s/2
def r (s : ℝ) := 2*s*w s+q s*z s
def p (s : ℝ) := 2*s*z s-q s*w s
def x₀ (s : ℝ) := E*s*a s
def x₂ (s : ℝ) := E*s*h s/2
def y₀ (s : ℝ) := B s*x₀ s-q s*x₂ s+A s*x₂ s
def y₁ (s : ℝ) := -B s*x₀ s+q s*x₀ s-A s*x₂ s
def y₂ (s : ℝ) := B s*x₂ s-q s*x₀ s+A s*x₀ s
def y₃ (s : ℝ) := -B s*x₂ s+q s*x₂ s-A s*x₀ s
def detD (s : ℝ) := d₁ s*d₃ s-(r s)^2
def S₀₀ (s : ℝ) :=
    detD s*d₀ s-(d₃ s*(y₀ s)^2+d₁ s*(y₃ s)^2-2*r s*y₀ s*y₃ s)
def S₂₂ (s : ℝ) :=
    detD s*d₂ s-(d₃ s*(y₁ s)^2+d₁ s*(y₂ s)^2+2*r s*y₁ s*y₂ s)
def S₀₂im (s : ℝ) :=
    detD s*p s-(-d₃ s*y₀ s*y₁ s+r s*y₃ s*y₁ s-r s*y₀ s*y₂ s+d₁ s*y₃ s*y₂ s)
def detS (s : ℝ) := S₀₀ s*S₂₂ s-(S₀₂im s)^2

set_option maxHeartbeats 0 in
theorem actual_schur_polynomials (s : ℝ) :
    Q s=normalizer s ∧ d₁ s=highDiag s ∧ detD s=highDet s ∧
    S₀₀ s=scaledSchurDiag s ∧ S₂₂ s=scaledSchurOtherDiag s ∧ detS s=scaledSchurDet s := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [Q,d₀,d₁,d₂,d₃,detD,detS,S₀₀,S₂₂,S₀₂im,t,r,p,z,w,e₀,e₁,e₂,e₃,
      y₀,y₁,y₂,y₃,x₀,x₂,A,B,q,a,f,h,C,e,E,
      normalizer,highDiag,highDet,scaledSchurDiag,scaledSchurOtherDiag,scaledSchurDet] <;> ring

theorem actual_schur_margins (s : ℝ) (hs : 0<s) (hr : s≤1/256) :
    0<Q s ∧ 0<d₁ s ∧ 0<detD s ∧ 0<S₀₀ s ∧ 0<S₂₂ s ∧ 0<detS s := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := actual_schur_polynomials s
  rw [h0,h1,h2,h3,h4,h5]
  exact ⟨normalizer_pos s hs hr,highDiag_pos s hs hr,highDet_pos s hs hr,
    scaledSchurDiag_pos s hs hr,scaledSchurOtherDiag_pos s hs hr,scaledSchurDet_pos s hs hr⟩

#print axioms actual_schur_polynomials
#print axioms actual_schur_margins

/-- Real quadratic form of a symmetric two by two matrix. -/
def quad (d1 p d2 x y : ℝ) := d1*x^2+2*p*x*y+d2*y^2

theorem quad_nonneg {d1 p d2 : ℝ} (h1 : 0<d1) (hdet : 0≤d1*d2-p^2)
    (x y : ℝ) : 0≤quad d1 p d2 x y := by
  have hh : d1*quad d1 p d2 x y=(d1*x+p*y)^2+(d1*d2-p^2)*y^2 := by
    unfold quad
    ring
  have h : 0≤d1*quad d1 p d2 x y := by
    rw [hh]
    positivity
  exact nonneg_of_mul_nonneg_right h h1

/-- The real phase-conjugated actual Fourier numerator at coordinates
    low x,y and high u,v. -/
def actualForm (s x y u v : ℝ) :=
  quad (d₀ s) (p s) (d₂ s) x y + quad (d₁ s) (r s) (d₃ s) u v +
    2*(x*(y₀ s*u+y₃ s*v)+y*(-y₁ s*u+y₂ s*v))

theorem two_by_two_schur_identity (l0 lp l2 d1 r d3 k0 k1 k2 k3 x y u v : ℝ) :
    let Δ := d1*d3-r^2
    let g := k0*x+k2*y
    let j := k1*x+k3*y
    Δ^2*(quad l0 lp l2 x y + quad d1 r d3 u v+2*(g*u+j*v)) =
      quad d1 r d3 (Δ*u+d3*g-r*j) (Δ*v-r*g+d1*j) +
        Δ*(Δ*quad l0 lp l2 x y - quad d3 (-r) d1 g j) := by
  unfold quad
  dsimp
  ring

theorem actual_phase_conjugate_quadratic_nonneg (s : ℝ) (hs : 0<s) (hr : s≤1/256)
    (x y u v : ℝ) : 0≤actualForm s x y u v := by
  obtain ⟨hq,h1,hd,hS0,hS2,hSD⟩ := actual_schur_margins s hs hr
  let g := y₀ s*x-y₁ s*y
  let j := y₃ s*x+y₂ s*y
  have he := two_by_two_schur_identity (d₀ s) (p s) (d₂ s) (d₁ s) (r s)
    (d₃ s) (y₀ s) (y₃ s) (-y₁ s) (y₂ s) x y u v
  change (detD s)^2 *
    (quad (d₀ s) (p s) (d₂ s) x y + quad (d₁ s) (r s) (d₃ s) u v +
      2*((y₀ s*x+(-y₁ s)*y)*u+(y₃ s*x+y₂ s*y)*v)) = _ at he
  have hform : actualForm s x y u v =
      quad (d₀ s) (p s) (d₂ s) x y + quad (d₁ s) (r s) (d₃ s) u v +
      2*((y₀ s*x+(-y₁ s)*y)*u+(y₃ s*x+y₂ s*y)*v) := by
    unfold actualForm
    ring
  rw [← hform] at he
  have high := quad_nonneg h1 (show 0≤d₁ s*d₃ s-(r s)^2 from hd.le)
    ((detD s)*u+d₃ s*(y₀ s*x+(-y₁ s)*y)-r s*(y₃ s*x+y₂ s*y))
    ((detD s)*v-r s*(y₀ s*x+(-y₁ s)*y)+d₁ s*(y₃ s*x+y₂ s*y))
  have schur : detD s*quad (d₀ s) (p s) (d₂ s) x y -
      quad (d₃ s) (-r s) (d₁ s) (y₀ s*x+(-y₁ s)*y) (y₃ s*x+y₂ s*y) =
      quad (S₀₀ s) (S₀₂im s) (S₂₂ s) x y := by
    unfold S₀₀ S₀₂im S₂₂ quad
    ring
  have low := quad_nonneg hS0 (show 0≤S₀₀ s*S₂₂ s-(S₀₂im s)^2 from hSD.le) x y
  change (detD s)^2 * actualForm s x y u v =
    quad (d₁ s) (r s) (d₃ s)
      (detD s*u+d₃ s*(y₀ s*x+(-y₁ s)*y)-r s*(y₃ s*x+y₂ s*y))
      (detD s*v-r s*(y₀ s*x+(-y₁ s)*y)+d₁ s*(y₃ s*x+y₂ s*y)) +
    detD s*(detD s*quad (d₀ s) (p s) (d₂ s) x y -
      quad (d₃ s) (-r s) (d₁ s) (y₀ s*x+(-y₁ s)*y) (y₃ s*x+y₂ s*y)) at he
  rw [schur] at he
  have hh : 0≤(detD s)^2 * actualForm s x y u v := by
    rw [he]
    positivity
  exact nonneg_of_mul_nonneg_right hh (pow_pos hd _)

#print axioms actual_phase_conjugate_quadratic_nonneg
end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticMargins

open scoped BigOperators ComplexConjugate
open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic
open D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticMargins

noncomputable section
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticBridge
local notation "cc" => starRingEnd ℂ

/-- The conjugating phases (1, ω, i, iω) multiplied by the four Fourier characters. -/
def basis (u : ℝ) : F → F → ℂ :=
  ![![1,1,1,1], ![⟨u,-u⟩,⟨-u,-u⟩,⟨-u,u⟩,⟨u,u⟩],
    ![Complex.I,-Complex.I,Complex.I,-Complex.I],
    ![⟨u,u⟩,⟨-u,u⟩,⟨-u,-u⟩,⟨u,-u⟩]]

/-- Exact inverse-Fourier coordinates of the first spinor component. -/
def rawA (u s : ℝ) : F → ℂ :=
  let a0 := a s+f s/2
  let a2 := a s-f s/2
  let e0 := E*s*u
  ![⟨a0+e0,a2-e0⟩,⟨a0-e0,-a2-e0⟩,⟨a0-e0,a2+e0⟩,⟨a0+e0,-a2+e0⟩]

/-- Exact inverse-Fourier coordinates of the second spinor component. -/
def rawD (u s : ℝ) : F → ℂ :=
  ![⟨u*h s,E*s-u*f s⟩,⟨-E*s-u*f s,u*h s⟩,
    ⟨-u*h s,E*s+u*f s⟩,⟨-E*s+u*f s,-u*h s⟩]

def realBlock (s : ℝ) : F → F → ℝ :=
  ![![d₀ s, y₀ s, p s, y₃ s],
    ![y₀ s, d₁ s, -y₁ s, r s],
    ![p s, -y₁ s, d₂ s, y₂ s],
    ![y₃ s, r s, y₂ s, d₃ s]]

def transported (u s : ℝ) (i j : F) : ℂ :=
  ∑ k : F, ∑ l : F, ((realBlock s k l : ℝ):ℂ)*kernel (basis u k) (basis u l) i j

set_option maxHeartbeats 0 in
theorem raw_unit_diagonal (u s : ℝ) (hu : u^2=1/2) (i : F) :
    comp (rawA u s) (rawD u s) i i = (Q s:ℂ) := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [rawA,rawD,Q,e₀,e₁,e₂,e₃,e,comp,w0,w1,w2,w3,phase,
      Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.mul_re,
      Complex.add_im,Complex.sub_im,Complex.neg_im,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,Complex.I_sq,
      Complex.ofReal_re,Complex.ofReal_im,pow_two] <;>
    ring_nf <;> try rw [hu] <;> ring_nf

set_option maxHeartbeats 0 in
theorem matrix_transport (u s : ℝ) (hu : u^2=1/2) (i j : F) :
    2*source ((1-s)/2) i j^2 * comp (rawA u s) (rawD u s) i j -
      (Q s:ℂ)*((if i=j then 1 else 0) + ((1-t s:ℝ):ℂ)) =
      transported u s i j := by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [rawA,rawD,transported,realBlock,basis,kernel,source,
      d₀,d₁,d₂,d₃,y₀,y₁,y₂,y₃,p,r,x₀,x₂,z,w,A,B,q,Q,e₀,e₁,e₂,e₃,e,
      comp,w0,w1,w2,w3,phase, Fin.sum_univ_four,
      Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.mul_re,
      Complex.add_im,Complex.sub_im,Complex.neg_im,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,Complex.I_sq,
      Complex.ofReal_re,Complex.ofReal_im,pow_two] <;>
    ring_nf <;> try rw [hu] <;> ring_nf

theorem scaled_comp (x y : F → ℂ) (v : ℝ) (hv : v ≠ 0) (i j : F) :
    ((v^2:ℝ):ℂ)*comp (fun i => x i/(v:ℂ)) (fun i => y i/(v:ℂ)) i j =
      comp x y i j := by
  have hn : (v:ℂ) ≠ 0 := by exact_mod_cast hv
  simp only [comp,map_div₀,Complex.conj_ofReal,Complex.ofReal_pow]
  field_simp

theorem form_nonneg (s : ℝ) (hs : 0≤s) (hr : s≤1/256) (x y u v : ℝ) :
    0 ≤ actualForm s x y u v := by
  rcases eq_or_lt_of_le hs with eq|pos
  · subst s
    unfold actualForm quad d₀ d₁ d₂ d₃ y₀ y₁ y₂ y₃ p r x₀ x₂ z w A B q Q e₀ e₁ e₂ e₃
      a f h e E C t
    norm_num
    nlinarith only [sq_nonneg (u+v)]
  · exact actual_phase_conjugate_quadratic_nonneg s pos hr x y u v

private theorem sum4_comm (f : F → F → F → F → ℂ) :
    (∑ i : F, ∑ j : F, ∑ k : F, ∑ l : F, f i j k l) =
    (∑ k : F, ∑ l : F, ∑ i : F, ∑ j : F, f i j k l) := by
  calc
    _ = ∑ i : F, ∑ k : F, ∑ j : F, ∑ l : F, f i j k l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k : F, ∑ i : F, ∑ j : F, ∑ l : F, f i j k l := Finset.sum_comm
    _ = ∑ k : F, ∑ i : F, ∑ l : F, ∑ j : F, f i j k l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem kernel_form (x y z : F → ℂ) :
    test (kernel x y) z = cc (form z x)*form z y := by
  simp only [test, form, kernel, map_sum, map_mul, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem expand_form (u s : ℝ) (z : F → ℂ) :
    test (transported u s) z =
      ∑ k : F, ∑ l : F, ((realBlock s k l : ℝ):ℂ)*
         cc (form z (basis u k)) * form z (basis u l) := by
  simp only [mul_assoc, ← kernel_form, test, transported, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem transported_positive (u s : ℝ) (hs : 0≤s) (hr : s≤1/256) :
    Positive (transported u s) := by
  intro z
  rw [expand_form]
  let w (j : F) := form z (basis u j)
  change 0 ≤ (∑ k : F, ∑ l : F, ((realBlock s k l : ℝ):ℂ)*cc (w k)*w l).re
  have eq : (∑ k : F, ∑ l : F, ((realBlock s k l : ℝ):ℂ)*cc (w k)*w l).re =
        actualForm s (w 0).re (w 2).re (w 1).re (w 3).re +
          actualForm s (w 0).im (w 2).im (w 1).im (w 3).im := by
    norm_num [Fin.sum_univ_four, realBlock, actualForm, quad, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [eq]
  exact add_nonneg (form_nonneg s hs hr _ _ _ _) (form_nonneg s hs hr _ _ _ _)

theorem physical_quartic_feasible (s : ℝ) (hs : 0≤s) (hr : s≤1/256) :
    physical ((1-s)/2) (t s) := by
  let u := Real.sqrt (1/2)
  have hu : u^2=1/2 := Real.sq_sqrt (by norm_num)
  have hQ : 0<Q s := by
    rcases eq_or_lt_of_le hs with eq|pos
    · subst s
      norm_num [Q,e₀,e₁,e₂,e₃,a,f,h,e,E,C]
    · have hh := (actual_schur_margins s pos hr).1
      exact hh
  let v := Real.sqrt (Q s)
  have hv : v≠0 := (Real.sqrt_pos.2 hQ).ne'
  let x := fun i => rawA u s i/(v:ℂ)
  let y := fun i => rawD u s i/(v:ℂ)
  have hsc (i j : F) : (Q s:ℂ)* comp x y i j = comp (rawA u s) (rawD u s) i j := by
    have h := scaled_comp (rawA u s) (rawD u s) v hv i j
    rw [Real.sq_sqrt hQ.le] at h
    exact h
  refine ⟨x,y,?_,?_⟩
  · intro i
    have h := hsc i i
    rw [raw_unit_diagonal u s hu] at h
    have hn : (Q s:ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    exact mul_left_cancel₀ hn (h.trans (mul_one _).symm)
  · intro z
    have hm (i j : F) : (Q s:ℂ)*calibrated ((1-s)/2) (t s) (comp x y) i j =
        transported u s i j := by
      rw [← matrix_transport u s hu i j, ← hsc]
      unfold calibrated
      ring
    have eq : (Q s:ℂ)* test (calibrated ((1-s)/2) (t s) (comp x y)) z =
        test (transported u s) z := by
      simp only [test, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← hm]
      ring
    have he := congrArg Complex.re eq
    simp [Complex.mul_re] at he
    exact nonneg_of_mul_nonneg_right (he.symm ▸ transported_positive u s hs hr z) hQ

#print axioms physical_quartic_feasible
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticBridge

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticObstruction

noncomputable section

/-- Second-order even mass before the high determinant. -/
private def eMass (s z p : ℝ) :=
  1/2+(1-4*z)*s+(3/2-8*z-2*p)*s^2

/-- Exact identity for the high minor with the second-order mass jet. -/
theorem high_minor_mass_jet (s z p : ℝ) :
    let a := (1-s)^2/2
    let b := (1+s)^2/2
    let q := 1-s^2
    let u := eMass s z p
    let e₀ := u-z
    let e₁ := p*s^2
    let e₃ := 1-u-e₁
    let c₁ := b*e₁+q*e₀+a*e₃-1/4
    let c₃ := b*e₃+q*z+a*e₁-1/4
    c₁*c₃-(1+6*s^2)*e₀*z =
      s^2*(p/2-4*z^2+2*z-3/4 +
        s*((-4*p*z-16*z^2+7*z-1) +
        s*((-(8*p^2-28*p+136*z^2-132*z+21)/8) +
        s*((-(4*z-1)*(2*p+17*z-3)) +
        s*((8*p^2+88*p*z-18*p+144*z^2-74*z+9)/4 +
        s*((9/2-6*p+28*p*z-45*z+112*z^2) +
        s*(27/16-9*p/2+24*p*z+3*p^2-18*z+48*z^2))))))) := by
  dsimp [eMass]
  ring

/-- For rank-two complex columns in the localized branch, the discarded
minor contributes E²/2 and the first odd mass contributes E²+1/2. -/
theorem exceptional_high_coefficient (e : ℝ) :
    (e+1/2)/2-4*(1/4:ℝ)^2+2*(1/4:ℝ)-3/4+e/2 = e-1/4 := by
  ring

/-- Optimize the limiting low-trace price over its unrestricted real tilt. -/
theorem quartic_rolling_bound (e x : ℝ) (he : (1/4:ℝ)≤e) :
    -8 ≤ 4*e-1+4*x+2*e*x^2 := by
  have hpos : 0 < e := by linarith
  have hp : 2/e ≤ 8 := (div_le_iff₀ hpos).2 (by linarith)
  have hsq : 0 ≤ 2*e*(x+1/e)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hid : 2*e*(x+1/e)^2 = 2*e*x^2+4*x+2/e := by
    field_simp [ne_of_gt hpos]
    ring
  rw [hid] at hsq
  linarith

theorem quartic_rolling_bound_attained :
    (4*(1/4:ℝ)-1+4*(-4:ℝ)+2*(1/4:ℝ)*(-4:ℝ)^2) = -8 := by
  norm_num

#print axioms high_minor_mass_jet
#print axioms exceptional_high_coefficient
#print axioms quartic_rolling_bound
end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticObstruction
namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticCancellation

/-- The two conjugate low-to-high tests and the even pair sums force every
leading odd entry to vanish. Real and imaginary parts make the signs explicit. -/
theorem two_low_rows_cancel (y₀ y₁ y₂ y₃ : ℂ)
    (hs₀ : y₀ + y₂ = 0) (hs₁ : y₁ + y₃ = 0)
    (hk₀ : -Complex.I * y₀ + conj y₃ = 0)
    (hk₂ : -Complex.I * conj y₁ + y₂ = 0) :
    y₀ = 0 ∧ y₁ = 0 ∧ y₂ = 0 ∧ y₃ = 0 := by
  have hre₀ := congrArg Complex.re hs₀
  have him₀ := congrArg Complex.im hs₀
  have hre₁ := congrArg Complex.re hs₁
  have him₁ := congrArg Complex.im hs₁
  have hreK₀ := congrArg Complex.re hk₀
  have himK₀ := congrArg Complex.im hk₀
  have hreK₂ := congrArg Complex.re hk₂
  have himK₂ := congrArg Complex.im hk₂
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im, Complex.zero_re, Complex.zero_im, zero_mul, one_mul,
    neg_mul, zero_sub, neg_neg, zero_add] at hre₀ him₀ hre₁ him₁ hreK₀ himK₀ hreK₂ himK₂
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith

/-- At a localized physical limit, cancellation fixes the tilt exactly and the
nonnegative low trace forbids a negative quartic leading coefficient. -/
theorem nonnegative_quartic_limit (E D T : ℝ) (he : 1/4 ≤ E^2)
    (hcancel : E*(2*D+1)=0) (hlow : 0 ≤ T-3-4*E^2-8*D) : 0 ≤ T := by
  have hE : E ≠ 0 := by
    intro h
    subst E
    norm_num at he
  have hD : 2*D+1=0 := (mul_eq_zero.mp hcancel).resolve_left hE
  linarith

#print axioms two_low_rows_cancel
#print axioms nonnegative_quartic_limit
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeRankTwoCubic.QuarticCancellation
