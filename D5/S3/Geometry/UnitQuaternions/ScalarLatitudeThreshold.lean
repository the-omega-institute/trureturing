/- GID: D5/S3/Geometry/UnitQuaternions/ScalarLatitudeThreshold
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ScalarLatitudeThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed scalar quadratic probes detect equal-weight equilateral circle designs exactly when there are at least four probes, nonzero curvature and a relative phase with nonzero sine. -/
import D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold
open Finset D5.S3.Geometry.UnitQuaternions.OptimalTwoPhaseGain



/-- A real two-node positive quadrature with prescribed moments of degrees 0 through 3.
Its forced fourth moment is the Schur complement numerator divided by the Gram determinant. -/
private theorem two_real_nodes (a b c d : ℝ) (ha : 0<a) (hD : 0<a*c-b^2) :
    ∃ (x y u v : ℝ), x<y ∧ 0<u ∧ 0<v ∧ u+v=a ∧ u*x+v*y=b ∧
      u*x^2+v*y^2=c ∧ u*x^3+v*y^3=d ∧
      (u*x^4+v*y^4)*(a*c-b^2)=a*d^2-2*b*c*d+c^3 := by
  let D := a*c-b^2
  let s := (a*d-b*c)/D
  let p := (b*d-c^2)/D
  let mid := b/a
  have ha0 := ne_of_gt ha
  have hD0 : D≠0 := ne_of_gt hD
  have e1 : s*b-p*a=c := by dsimp [s,p,D]; field_simp [hD0]; ring
  have e2 : s*c-p*b=d := by dsimp [s,p,D]; field_simp [hD0]; ring
  have middle : mid^2-s*mid+p = -D/a^2 := by
    dsimp [mid]
    field_simp [ha0]
    dsimp [D]
    linear_combination -a*e1
  have gap : mid^2-s*mid+p<0 := by
    rw [middle]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hD) (sq_pos_of_pos ha)
  have discr : 0 < s^2-4*p := by
    nlinarith only [gap,sq_nonneg (2*mid-s)]
  let r := Real.sqrt (s^2-4*p)
  have hr : 0<r := Real.sqrt_pos.mpr discr
  have root : r^2=s^2-4*p := Real.sq_sqrt (le_of_lt discr)
  let x := (s-r)/2
  let y := (s+r)/2
  have xy : x<y := by dsimp [x,y]; linarith only [hr]
  have hrange : |2*mid-s|<r := by
    apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
    rw [sq_abs,root]
    nlinarith only [gap]
  obtain ⟨left,right⟩ := abs_lt.mp hrange
  have xmid : x<mid := by dsimp [x]; linarith only [left]
  have midy : mid<y := by dsimp [y]; linarith only [right]
  have xroot : x^2=s*x-p := by dsimp [x]; linear_combination root/4
  have yroot : y^2=s*y-p := by dsimp [y]; linear_combination root/4
  let u := (a*y-b)/(y-x)
  let v := (b-a*x)/(y-x)
  have hd : y-x ≠0 := ne_of_gt (sub_pos.mpr xy)
  have hU : 0<u := by
    apply div_pos _ (sub_pos.mpr xy)
    exact sub_pos.mpr (by simpa [mid,mul_comm] using (div_lt_iff₀ ha).mp midy)
  have hV : 0<v := by
    apply div_pos _ (sub_pos.mpr xy)
    exact sub_pos.mpr (by simpa [mid,mul_comm] using (lt_div_iff₀ ha).mp xmid)
  have m0 : u+v=a := by dsimp [u,v]; field_simp [hd]; ring
  have m1 : u*x+v*y=b := by dsimp [u,v]; field_simp [hd]; ring
  have m2 : u*x^2+v*y^2=c := by
    linear_combination u*xroot+v*yroot+s*m1-p*m0+e1
  have m3 : u*x^3+v*y^3=d := by
    linear_combination u*x*xroot+v*y*yroot+s*m2-p*m1+e2
  have m4 : u*x^4+v*y^4=s*d-p*c := by
    linear_combination u*x^2*xroot+v*y^2*yroot+s*m3-p*m2
  refine ⟨x,y,u,v,xy,hU,hV,m0,m1,m2,m3,?_⟩
  rw [m4]
  change (s*d-p*c)*D=_
  dsimp [s,p]
  field_simp [hD0]
  ring




def east : Node := ⟨1,0,by norm_num⟩
def stereo (t : ℝ) : Node :=
  ⟨(t^2-1)/(1+t^2),2*t/(1+t^2),by
    have den : 1+t^2≠0 := by positivity
    field_simp [den]
    ring⟩

private theorem genuine (t : ℝ) : east ≠ stereo t := by
  intro he
  have hx := congrArg Node.x he
  have den : 1+t^2≠0 := by positivity
  change 1=(t^2-1)/(1+t^2) at hx
  field_simp [den] at hx
  linarith only [hx]

private theorem coordinate (t : ℝ) : (stereo t).y=t*(1-(stereo t).x) := by
  have den : 1+t^2≠0 := by positivity
  dsimp [stereo]
  field_simp [den]
  ring

private theorem stereographic_injective : Function.Injective stereo := by
  intro s t e
  have hx := congrArg Node.x e
  have hy := congrArg Node.y e
  rw [coordinate s,coordinate t,hx] at hy
  have nonzero : 1-(stereo t).x≠0 := by
    intro bad
    have den : 1+t^2≠0 := by positivity
    dsimp [stereo] at bad
    field_simp [den] at bad
    linarith only [bad]
  exact mul_right_cancel₀ nonzero hy

private def mass (h t : ℝ) := h*(1+t^2)^2

private theorem basis (h t : ℝ) :
    mass h t*(1-(stereo t).x)=2*h*(1+t^2) ∧
    mass h t*(stereo t).y=2*h*(t+t^3) ∧
    mass h t*(1-hx (stereo t))=8*h*t^2 ∧
    mass h t*hy (stereo t)=4*h*(t^3-t) := by
  have den : 1+t^2≠0 := by positivity
  dsimp [mass,stereo,hx,hy]
  constructor
  · field_simp [den] ; ring
  · constructor
    · field_simp [den]
    · constructor <;> field_simp [den] <;> ring

def realization (s t h j : ℝ) := ∃ (w : Fin 3 → ℝ) (z : Fin 3 → Node),
  z 0 = east ∧ Function.Injective z ∧ (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧
  moment w z Node.x=s ∧ moment w z Node.y=t ∧ moment w z hx=h ∧ moment w z hy=j

/-- A prescribed anchor and two stereographic Gaussian nodes realize the given circular
moments whenever both shifted Hankel minors retain positive weight. -/
private theorem anchored_realization (a b c d : ℝ) (ha : 0<a) (hD : 0<a*c-b^2)
    (hrest : a*d^2-2*b*c*d+c^3 < (1-a-2*c)*(a*c-b^2)) :
    realization (1-2*(a+c)) (2*(b+d)) (1-8*c) (4*(d-b)) := by
  obtain ⟨x,y,u,v,hxy,hu,hv,m0,m1,m2,m3,m4⟩ := two_real_nodes a b c d ha hD
  have fourth : u*x^4+v*y^4<1-a-2*c :=
    (mul_lt_mul_iff_of_pos_right hD).mp (m4.trans_lt hrest)
  let w0 := 1-mass u x-mass v y
  have hw0 : 0<w0 := by
    dsimp [w0,mass]
    linarith only [m0,m2,fourth]
  let z : Fin 3 → Node := ![east,stereo x,stereo y]
  let w : Fin 3 → ℝ := ![w0,mass u x,mass v y]
  have xy : stereo x≠stereo y := fun h => hxy.ne (stereographic_injective h)
  have zx : east≠stereo x := genuine _
  have zy : east≠stereo y := genuine _
  have inject : Function.Injective z := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact (zx e).elim | exact (zy e).elim | exact (xy e).elim
      | exact (zx e.symm).elim | exact (zy e.symm).elim | exact (xy e.symm).elim
  refine ⟨w,z,rfl,inject,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hw0
    · change 0<u*(1+x^2)^2
      positivity
    · change 0<v*(1+y^2)^2
      positivity
  · simp [w,w0,Fin.sum_univ_three] ; ring
  obtain ⟨x1,x2,x3,x4⟩ := basis u x
  obtain ⟨y1,y2,y3,y4⟩ := basis v y
  simp only [w,z,moment,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    hx,hy,east] at *
  dsimp [w0]
  constructor
  · linarith only [x1,y1,m0,m2]
  constructor
  · linarith only [x2,y2,m1,m3]
  constructor
  · linarith only [x3,y3,m2]
  · linarith only [x4,y4,m1,m3]



/-- An explicit four-dimensional neighborhood is realized by three positive distinct
circle nodes with one prescribed anchor. -/
private theorem box_realizable (s t h j : ℝ) (hs : |s|≤1/8) (ht : |t|≤1/8)
    (hh : |h|≤1/8) (hj : |j|≤1/8) : realization s t h j := by
  obtain ⟨sl,su⟩ := abs_le.mp hs
  obtain ⟨tl,tu⟩ := abs_le.mp ht
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  obtain ⟨jl,ju⟩ := abs_le.mp hj
  let a := (3-4*s+h)/8
  let b := (2*t-j)/8
  let c := (1-h)/8
  let d := (2*t+j)/8
  have al : (19:ℝ)/64 ≤ a := by dsimp [a]; linarith only [su,hl]
  have au : a ≤ (29:ℝ)/64 := by dsimp [a]; linarith only [sl,hu]
  have cl : (7:ℝ)/64 ≤ c := by dsimp [c]; linarith only [hu]
  have cu : c ≤ (9:ℝ)/64 := by dsimp [c]; linarith only [hl]
  have bu : |b| ≤ (3:ℝ)/64 := by
    apply abs_le.mpr
    dsimp [b]
    constructor <;> linarith only [tl,tu,jl,ju]
  have du : |d| ≤ (3:ℝ)/64 := by
    apply abs_le.mpr
    dsimp [d]
    constructor <;> linarith only [tl,tu,jl,ju]
  have ha : 0<a := by linarith only [al]
  have hc : 0<c := by linarith only [cl]
  have bs : b^2≤(3/64:ℝ)^2 := by rw [←sq_abs]; gcongr
  have ds : d^2≤(3/64:ℝ)^2 := by rw [←sq_abs]; gcongr
  have prod : (19/64:ℝ)*(7/64)≤a*c := by gcongr
  have Dlow : (124:ℝ)/4096 ≤ a*c-b^2 := by linarith only [prod,bs]
  have hD : 0<a*c-b^2 := by linarith only [Dlow]
  have acap : a*d^2 ≤ (29/64:ℝ)*(3/64)^2 := by gcongr
  have cross : -(2*b*c*d)≤2*(3/64:ℝ)*(9/64)*(3/64) := by
    calc
      -(2*b*c*d) ≤ |2*b*c*d| := neg_le_abs _
      _ = 2 * |b| * c * |d| := by rw [abs_mul,abs_mul,abs_mul,abs_of_pos hc]; norm_num
      _ ≤ _ := by gcongr
  have cc : c^3≤(9/64:ℝ)^3 := by gcongr
  have cap : a*d^2-2*b*c*d+c^3≤(1152:ℝ)/262144 := by linarith only [acap,cross,cc]
  have left : (17:ℝ)/64≤1-a-2*c := by linarith only [au,cu]
  have right : (17/64:ℝ)*(124/4096)≤(1-a-2*c)*(a*c-b^2) := by gcongr
  have bound : a*d^2-2*b*c*d+c^3 < (1-a-2*c)*(a*c-b^2) := by
    linarith only [cap,right]
  convert anchored_realization a b c d ha hD bound using 1 <;> dsimp [a,b,c,d] <;> ring




abbrev Four := Fin 4 → ℝ

def moments (w : Fin 3 → ℝ) (z : Fin 3 → Node) : Four :=
  ![moment w z Node.x,moment w z Node.y,moment w z hx,moment w z hy]

/-- Any system of at most three real linear scalar outputs on the harmonic coordinates
has a strictly positive, three-distinct-node realization in its kernel with nonzero defect. -/
private theorem three_outputs_miss {m : ℕ} (hm : m≤3) (L : Four →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ (w : Fin 3 → ℝ) (z : Fin 3 → Node), z 0=east ∧ Function.Injective z ∧
      (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧ L (moments w z)=0 ∧ moments w z≠0 := by
  have hr := L.finrank_range_add_finrank_ker
  have hb := (LinearMap.range L).finrank_le
  have h4 : Module.finrank ℝ Four = 4 := by simp [Four]
  have hn : Module.finrank ℝ (Fin m → ℝ) = m := by simp
  rw [h4] at hr
  rw [hn] at hb
  have pos : 0<Module.finrank ℝ (LinearMap.ker L) := by omega
  obtain ⟨a,na⟩ : ∃ a : LinearMap.ker L, a≠0 := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let v : Four := a
  have nv : v≠0 := fun h => na (Subtype.ext h)
  let M := 1+|v 0|+|v 1|+|v 2|+|v 3|
  have mp : 0<M := by dsimp [M]; positivity
  let f := (1/8)/M
  have fp : 0<f := div_pos (by norm_num) mp
  have coord (i : Fin 4) : |v i|≤M := by
    have a0 := abs_nonneg (v 0)
    have a1 := abs_nonneg (v 1)
    have a2 := abs_nonneg (v 2)
    have a3 := abs_nonneg (v 3)
    dsimp [M]
    fin_cases i <;> dsimp <;> linarith only [a0,a1,a2,a3]
  let x := f • v
  have bx (i : Fin 4) : |x i|≤1/8 := by
    change |f*v i| ≤ _
    rw [abs_mul,abs_of_pos fp]
    have norm : f*M = 1/8 := by dsimp [f]; field_simp [ne_of_gt mp]
    exact (mul_le_mul_of_nonneg_left (coord i) fp.le).trans_eq norm
  obtain ⟨w,z,ze,inj,hw,hs,aa,bb,cc,dd⟩ :=
    box_realizable _ _ _ _ (bx 0) (bx 1) (bx 2) (bx 3)
  have eq : moments w z=x := by
    funext i
    fin_cases i <;> first | exact aa | exact bb | exact cc | exact dd
  refine ⟨w,z,ze,inj,hw,hs,?_,?_⟩
  · rw [eq]
    change L (f • v)=0
    rw [map_smul,show L v=0 from a.property,smul_zero]
  · rw [eq]
    exact smul_ne_zero fp.ne' nv

/-- A real symmetric quadratic form in the observation frame. -/
structure Quadratic where
  axial : ℝ
  xCross : ℝ
  yCross : ℝ
  xx : ℝ
  xy : ℝ
  yy : ℝ

def evaluate (q : Quadratic) (p : Fin 6 → ℝ) :=
  q.axial*p 0 + 2*q.xCross*p 1 + 2*q.yCross*p 2 + q.xx*p 3 + 2*q.xy*p 4 + q.yy*p 5




private def changes (g : Node) (v : Four) : Four :=
  ![(g.x-1)*v 0-g.y*v 1, g.y*v 0+(g.x-1)*v 1,
    (hx g-1)*v 2-hy g*v 3,hy g*v 2+(hx g-1)*v 3]

private def scalar (k : ℝ) (g : Node) (q : Quadratic) (v : Four) :=
  (2*k*(q.xCross*changes g v 0+q.yCross*changes g v 1) +
    (q.xx-q.yy)/2*changes g v 2 + q.xy*changes g v 3)/(1+k^2)

def contrast (w : Fin 3 → ℝ) (z : Fin 3 → Node) (k : ℝ) (g : Node) (q : Quadratic) :=
  evaluate q (matrixAt w z k g)-evaluate q (matrixAt w z k east)

private theorem observed (w : Fin 3 → ℝ) (z : Fin 3 → Node) (hm : ∑ i,w i=1)
    (k : ℝ) (g : Node) (q : Quadratic) :
    contrast w z k g q = scalar k g q (moments w z) := by
  rw [contrast,coords w z hm,coords w z hm]
  simp [evaluate,scalar,changes,moments,east,hx,hy]
  have den : 1+k^2≠0 := by positivity
  field_simp [den]
  ring

private def channels {m : ℕ} (k : ℝ) (g : Node) (q : Fin m → Quadratic) :
    Four →ₗ[ℝ] (Fin m → ℝ) where
  toFun v i := scalar k g (q i) v
  map_add' a b := by funext i; simp [scalar,changes]; ring
  map_smul' a b := by funext i; simp [scalar,changes]; ring

/-- For any fixed three scalar quadratic contrasts there is a positive, distinct
three-node design with one prescribed anchor and nonzero harmonics that returns zero in
every channel. This also holds for smaller and empty collections. -/
private theorem at_most_three {m : ℕ} (hm : m≤3) (k : ℝ) (g : Node) (q : Fin m → Quadratic) :
    ∃ (w : Fin 3 → ℝ) (z : Fin 3 → Node), z 0=east ∧ Function.Injective z ∧
      (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧
      (∀ i,contrast w z k g (q i)=0) ∧ moments w z≠0 := by
  obtain ⟨w,z,ze,inj,pos,one,read,neq⟩ := three_outputs_miss hm (channels k g q)
  refine ⟨w,z,ze,inj,pos,one,?_,neq⟩
  intro i
  rw [observed w z one]
  exact congrFun read i

def fourForms : Fin 4 → Quadratic :=
  ![⟨0,1,0,0,0,0⟩,⟨0,0,1,0,0,0⟩,⟨0,0,0,1,0,-1⟩,⟨0,0,0,0,1,0⟩]

private theorem planar (a b x y : ℝ) (h : 0<a^2+b^2)
    (p : a*x-b*y=0) (q : b*x+a*y=0) : x=0 ∧ y=0 := by
  have xx : (a^2+b^2)*x=0 := by linear_combination a*p+b*q
  have yy : (a^2+b^2)*y=0 := by linear_combination -b*p+a*q
  exact ⟨(mul_eq_zero.mp xx).resolve_left h.ne',(mul_eq_zero.mp yy).resolve_left h.ne'⟩

/-- Four specified quadratic contrasts detect every nonzero harmonic at any nonzero
curvature and any phase other than the reference or its opposite. -/
private theorem four_detect (w : Fin 3 → ℝ) (z : Fin 3 → Node) (hm : ∑ i,w i=1)
    (k : ℝ) (g : Node) (hk : k≠0) (hg : g.y≠0) :
    (∀ i,contrast w z k g (fourForms i)=0) ↔ moments w z=0 := by
  simp only [observed w z hm]
  let v := moments w z
  change (∀ i,scalar k g (fourForms i) v=0) ↔ v=0
  have den : 1+k^2≠0 := by positivity
  constructor
  · intro read
    have row (i : Fin 4) := (div_eq_zero_iff.mp (read i)).resolve_right den
    have d0 := row 0
    have d1 := row 1
    have d2 := row 2
    have d3 := row 3
    norm_num [fourForms] at d0 d1 d2 d3
    have h1 : 0<(g.x-1)^2+g.y^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hg)
    have h2neg : hx g-1<0 := by
      dsimp [hx]
      nlinarith only [g.unit,sq_pos_of_ne_zero hg]
    have h2 : 0<(hx g-1)^2+(hy g)^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h2neg.ne) (sq_nonneg _)
    have a : changes g v 0=0 := d0.resolve_left hk
    have b : changes g v 1=0 := d1.resolve_left hk
    obtain ⟨e0,e1⟩ := planar _ _ _ _ h1 a b
    obtain ⟨e2,e3⟩ := planar _ _ _ _ h2 d2 d3
    funext i
    fin_cases i <;> first | exact e0 | exact e1 | exact e2 | exact e3
  · intro h i
    rw [h]
    simp [scalar,changes]

private theorem build_design (v : Four) (b : ∀ i,|v i|≤1/8) :
    ∃ (w : Fin 3 → ℝ) (z : Fin 3 → Node), z 0=east ∧ Function.Injective z ∧
      (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧ moments w z=v := by
  obtain ⟨w,z,ze,inj,pos,hm,p,q,r,s⟩ :=
    box_realizable _ _ _ _ (b 0) (b 1) (b 2) (b 3)
  refine ⟨w,z,ze,inj,pos,hm,?_⟩
  funext i
  fin_cases i <;> first | exact p | exact q | exact r | exact s

/-- Even every scalar quadratic is blind to a nonzero attainable harmonic at the
equator or for coincident or opposite phases. -/
private theorem degenerate_blind (k : ℝ) (g : Node) (bad : k=0 ∨ g.y=0) :
    ∃ (w : Fin 3 → ℝ) (z : Fin 3 → Node), z 0=east ∧ Function.Injective z ∧
      (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧
      (∀ q,contrast w z k g q=0) ∧ moments w z≠0 := by
  rcases bad with hk|hg
  · let v : Four := ![1/8,0,0,0]
    obtain ⟨w,z,ze,inj,pos,hm,eq⟩ := build_design v (by intro i; fin_cases i <;> norm_num [v])
    refine ⟨w,z,ze,inj,pos,hm,?_,?_⟩
    · intro q
      rw [observed w z hm,eq,hk]
      simp [v,scalar,changes]
    · intro h
      have hx := congrFun (eq.symm.trans h) 0
      norm_num [v] at hx
  · let v : Four := ![0,0,1/8,0]
    obtain ⟨w,z,ze,inj,pos,hm,eq⟩ := build_design v (by intro i; fin_cases i <;> norm_num [v])
    have hxx : hx g=1 := by simpa [hx,hg] using g.unit
    have hyy : hy g=0 := by simp [hy,hg]
    refine ⟨w,z,ze,inj,pos,hm,?_,?_⟩
    · intro q
      rw [observed w z hm,eq]
      simp [v,scalar,changes,hxx,hyy]
    · intro h
      have hx := congrFun (eq.symm.trans h) 2
      norm_num [v] at hx

def detects {m : ℕ} (k : ℝ) (g : Node) (q : Fin m → Quadratic) :=
  ∀ (w : Fin 3 → ℝ) (z : Fin 3 → Node), (∀ i,0<w i) → (∑ i,w i)=1 →
    Function.Injective z → (∀ i,contrast w z k g (q i)=0) → moments w z=0

/-- Exact scalar sensing threshold for arbitrary fixed curvature and two phases. -/
private theorem scalar_threshold (m : ℕ) (k : ℝ) (g : Node) :
    (∃ q : Fin m → Quadratic, detects k g q) ↔ 4≤m ∧ k≠0 ∧ g.y≠0 := by
  constructor
  · rintro ⟨q,h⟩
    have cardinal : 4≤m := by
      by_contra bad
      have small : m≤3 := by omega
      obtain ⟨w,z,_,inj,pos,one,read,nz⟩ := at_most_three small k g q
      exact nz (h w z pos one inj read)
    have angular : ¬(k=0 ∨ g.y=0) := by
      intro bad
      obtain ⟨w,z,_,inj,pos,one,read,nz⟩ := degenerate_blind k g bad
      exact nz (h w z pos one inj (fun i => read (q i)))
    exact ⟨cardinal,fun e => angular (Or.inl e),fun e => angular (Or.inr e)⟩
  · rintro ⟨enough,hk,hg⟩
    let q (i : Fin m) := if h : i.val<4 then fourForms ⟨i.val,h⟩ else fourForms 0
    refine ⟨q,?_⟩
    intro w z _ one _ read
    apply (four_detect w z one k g hk hg).mp
    intro j
    let i : Fin m := ⟨j.val,lt_of_lt_of_le j.isLt enough⟩
    have eq : q i=fourForms j := by simp [q,i,j.isLt]
    rw [←eq]
    exact read i

/-- A probe is one quadratic contrast in a specified three-node design. -/
structure Probe where
  weights : Fin 3 → ℝ
  nodes : Fin 3 → Node
  curvature : ℝ
  phase : Node
  form : Quadratic

def reading (o : Probe) := contrast o.weights o.nodes o.curvature o.phase o.form

def regular (w : Fin 3 → ℝ) (z : Fin 3 → Node) :=
  (∀ i,w i=1/3) ∧ (∀ i j,i≠j → similarity (z i) (z j)= -1/2)

private theorem regular_iff (w : Fin 3 → ℝ) (z : Fin 3 → Node)
    (hw : ∀ i,0<w i) (hm : ∑ i,w i=1) : regular w z ↔ moments w z=0 := by
  let g : Node := ⟨-1/2,Real.sqrt 3/2,by
    have sq := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
    nlinarith only [sq]⟩
  let k := Real.sqrt (1/2:ℝ)
  have hk : k^2=1/2 := Real.sq_sqrt (by norm_num)
  have opt := (optimal_two_phase_gain k g).2.2 hk rfl w z (fun i => (hw i).le) hm
  change ((∀ i,w i=1/3) ∧ (∀ i j,i≠j → similarity (z i) (z j)= -1/2)) ↔ _
  rw [←opt.2]
  have defectEq : OptimalTwoPhaseGain.reading ⟨w,z,k,g⟩=0 ↔ defect w z=0 := by
    constructor <;> intro e <;> linarith only [opt.1,e]
  rw [defectEq]
  constructor
  · intro e
    unfold defect at e
    have zero (x : ℝ) (h : x^2=0) : x=0 := (pow_eq_zero_iff (n:=2) (a:=x) (by decide)).mp h
    have e0 := sq_nonneg (moment w z Node.x)
    have e1 := sq_nonneg (moment w z Node.y)
    have e2 := sq_nonneg (moment w z hx)
    have e3 := sq_nonneg (moment w z hy)
    funext i
    fin_cases i
    · change moment w z Node.x=0
      exact zero _ (by linarith only [e,e0,e1,e2,e3])
    · change moment w z Node.y=0
      exact zero _ (by linarith only [e,e0,e1,e2,e3])
    · change moment w z hx=0
      exact zero _ (by linarith only [e,e0,e1,e2,e3])
    · change moment w z hy=0
      exact zero _ (by linarith only [e,e0,e1,e2,e3])
  · intro e
    have a := congrFun e 0
    have b := congrFun e 1
    have c := congrFun e 2
    have d := congrFun e 3
    simp [moments] at a b c d
    simp [defect,a,b,c,d]

def thresholdLaw (m : ℕ) (k : ℝ) (g : Node) (read : Probe → ℝ) :=
  (∃ qs : Fin m → Quadratic, ∀ (w : Fin 3 → ℝ) (z : Fin 3 → Node),
    (∀ i,0<w i) → (∑ i,w i)=1 → Function.Injective z →
    (∀ i,read ⟨w,z,k,g,qs i⟩=0) → regular w z) ↔ 4≤m ∧ k≠0 ∧ g.y≠0

/-- At least four fixed scalar quadratic contrasts are necessary and sufficient for
detecting equal-weight equilateral designs, with the precise curvature and phase exceptions. -/
theorem scalar_latitude_threshold (m : ℕ) (k : ℝ) (g : Node) : thresholdLaw m k g reading := by
  unfold thresholdLaw
  rw [←scalar_threshold m k g]
  constructor
  · rintro ⟨q,valid⟩
    refine ⟨q,fun w z pos one inj read => ?_⟩
    exact (regular_iff w z pos one).mp (valid w z pos one inj read)
  · rintro ⟨q,valid⟩
    refine ⟨q,fun w z pos one inj read => ?_⟩
    exact (regular_iff w z pos one).mpr (valid w z pos one inj read)

/-- A detector channel records one of the two real first-harmonic and two real
second-harmonic coordinates of an anchored three-setting design. -/
structure QuadratureProbe where
  weights : Fin 3 → ℝ
  nodes : Fin 3 → Node
  coordinate : Fin 4

def quadratureReading (probe : QuadratureProbe) : ℝ :=
  moments probe.weights probe.nodes probe.coordinate

def quadratureLaw (read : QuadratureProbe → ℝ) : Prop :=
  ∀ a b c d : ℝ, 0<a → 0<a*c-b^2 →
    a*d^2-2*b*c*d+c^3 < (1-a-2*c)*(a*c-b^2) →
    ∃ (w : Fin 3 → ℝ) (z : Fin 3 → Node), z 0=east ∧ Function.Injective z ∧
      (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧ read ⟨w,z,0⟩=1-2*(a+c) ∧
      read ⟨w,z,1⟩=2*(b+d) ∧ read ⟨w,z,2⟩=1-8*c ∧ read ⟨w,z,3⟩=4*(d-b)

/-- Two positive stereographic Gaussian atoms and a positive east-point residual
realize the four prescribed harmonic coordinates. -/
theorem anchored_circle_quadrature : quadratureLaw quadratureReading := by
  intro a b c d positive determinant residual
  obtain ⟨w,z,eastPoint,injective,pos,mass,m1,m2,m3,m4⟩ :=
    anchored_realization a b c d positive determinant residual
  exact ⟨w,z,eastPoint,injective,pos,mass,m1,m2,m3,m4⟩

end D5.S3.Geometry.UnitQuaternions.ScalarLatitudeThreshold
