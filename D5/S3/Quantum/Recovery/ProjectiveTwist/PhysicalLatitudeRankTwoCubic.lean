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
