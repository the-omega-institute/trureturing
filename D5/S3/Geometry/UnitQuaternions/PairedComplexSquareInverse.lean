/- GID: D5/S3/Geometry/UnitQuaternions/PairedComplexSquareInverse
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PairedComplexSquareInverse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A two-dimensional block of a quaternion rotation recovers two complex squares with sharp inverse stability. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace D5.S3.Geometry.UnitQuaternions.PairedComplexSquareInverse
noncomputable section
open scoped Quaternion
open Complex
abbrev Pair := ℂ × ℂ
abbrev Spin := {p : Pair // Complex.normSq p.1+Complex.normSq p.2=1}

structure Block where
  jj : ℝ
  jk : ℝ
  kj : ℝ
  kk : ℝ
deriving DecidableEq

def quat (q : Spin) : ℍ[ℝ] := ⟨q.val.1.re,q.val.1.im,q.val.2.re,q.val.2.im⟩
def block (q : Spin) : Block :=
  let j := quat q * (⟨0,0,1,0⟩ : ℍ[ℝ]) * star (quat q)
  let k := quat q * (⟨0,0,0,1⟩ : ℍ[ℝ]) * star (quat q)
  ⟨j.imJ,k.imJ,j.imK,k.imK⟩
def squares (B : Block) : Pair :=
  (⟨(B.jj+B.kk)/2,(B.kj-B.jk)/2⟩,⟨(B.jj-B.kk)/2,(B.kj+B.jk)/2⟩)
def frobSq (A B : Block) : ℝ :=
  (A.jj-B.jj)^2+(A.jk-B.jk)^2+(A.kj-B.kj)^2+(A.kk-B.kk)^2
def near (z u : ℂ) := min (Complex.normSq (z-u)) (Complex.normSq (z+u))
def far (z u : ℂ) := max (Complex.normSq (z-u)) (Complex.normSq (z+u))
def orbitSq (q r : Spin) := near q.val.1 r.val.1+near q.val.2 r.val.2
def signOrbit (q r : Spin) := (q.val.1=r.val.1 ∨ q.val.1= -r.val.1) ∧
  (q.val.2=r.val.2 ∨ q.val.2= -r.val.2)
def interior (m : ℝ) (q : Spin) := m^2≤Complex.normSq q.val.1 ∧ m^2≤Complex.normSq q.val.2

private lemma actual (q : Spin) : squares (block q)=(q.val.1^2,q.val.2^2) := by
  apply Prod.ext <;> apply Complex.ext <;> simp [squares,block,quat,pow_two] <;> ring

private lemma inj : Function.Injective squares := by
  intro A B h
  have r1:=congrArg (fun x : Pair => x.1.re) h
  have i1:=congrArg (fun x : Pair => x.1.im) h
  have r2:=congrArg (fun x : Pair => x.2.re) h
  have i2:=congrArg (fun x : Pair => x.2.im) h
  cases A; cases B
  simp [squares] at r1 i1 r2 i2
  congr 1 <;> linarith

private lemma orbit (q r : Spin) : block q=block r ↔ signOrbit q r := by
  rw [← inj.eq_iff,actual,actual,Prod.mk.injEq,sq_eq_sq_iff_eq_or_eq_neg,sq_eq_sq_iff_eq_or_eq_neg]
  rfl

private lemma image (B : Block) : (∃ q : Spin, block q=B) ↔ ‖(squares B).1‖+‖(squares B).2‖=1 := by
  constructor
  · rintro ⟨q,rfl⟩
    simp only [actual,norm_pow,← Complex.normSq_eq_norm_sq]
    exact q.property
  · intro h
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (squares B).1 (by decide : 0<2)
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (squares B).2 (by decide : 0<2)
    rw [← hz,← hw,norm_pow,norm_pow,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq] at h
    refine ⟨⟨(z,w),h⟩,inj ?_⟩
    rw [actual]; exact Prod.ext hz hw

private lemma square_energy (A B : Block) : frobSq A B = 2*(Complex.normSq ((squares A).1-(squares B).1)+
    Complex.normSq ((squares A).2-(squares B).2)) := by
  simp [frobSq,squares,Complex.normSq_apply];ring

private lemma chords (a b : ℂ) :
    0≤near a b ∧ near a b≤far a b ∧
    near a b+far a b=2*(Complex.normSq a+Complex.normSq b) ∧
    Complex.normSq (a^2-b^2)=near a b*far a b := by
  have z := Complex.normSq_nonneg (a-b)
  have u := Complex.normSq_nonneg (a+b)
  have para : Complex.normSq (a-b)+Complex.normSq (a+b)=2*(Complex.normSq a+Complex.normSq b) := by
    simp [Complex.normSq_apply]; ring
  have prod : Complex.normSq (a^2-b^2)=Complex.normSq (a-b)*Complex.normSq (a+b) := by
    rw [show a^2-b^2=(a-b)*(a+b) by ring,map_mul]
  rcases le_total (Complex.normSq (a-b)) (Complex.normSq (a+b)) with h|h
  · simp [near,far,z,para,prod,h]
  · simp [near,far,u,add_comm (Complex.normSq (a+b)),para,prod,mul_comm,h]

private lemma metric (q r : Spin) :
    let d := orbitSq q r
    let e := frobSq (block q) (block r)
    e=2*(near q.val.1 r.val.1*far q.val.1 r.val.1+near q.val.2 r.val.2*far q.val.2 r.val.2) ∧
    0≤d ∧ d≤2 ∧ d^2≤e ∧ e≤2*d*(4-d) ∧
    ∀ m : ℝ, interior m q → interior m r → 4*m^2*d≤e := by
  have a := chords q.val.1 r.val.1
  have b := chords q.val.2 r.val.2
  have p := q.property
  have v := r.property
  rw [square_energy,actual,actual]
  simp only [a.2.2.2,b.2.2.2,orbitSq]
  refine ⟨trivial,add_nonneg a.1 b.1,by linarith [a.2.1,b.2.1,a.2.2.1,b.2.2.1],?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left a.2.1 a.1,mul_le_mul_of_nonneg_left b.2.1 b.1,
      sq_nonneg (near q.val.1 r.val.1-near q.val.2 r.val.2)]
  · have h : far q.val.1 r.val.1+far q.val.2 r.val.2=4-(near q.val.1 r.val.1+near q.val.2 r.val.2) := by
      linarith [a.2.2.1,b.2.2.1]
    rw [← h]
    nlinarith [mul_nonneg a.1 (b.1.trans b.2.1),mul_nonneg b.1 (a.1.trans a.2.1)]
  · intro m h k
    have j : 2*m^2≤far q.val.1 r.val.1 := by linarith [a.2.2.1,a.2.1,h.1,k.1]
    have l : 2*m^2≤far q.val.2 r.val.2 := by linarith [b.2.2.1,b.2.1,h.2,k.2]
    nlinarith [mul_le_mul_of_nonneg_left j a.1,mul_le_mul_of_nonneg_left l b.1]

def fiber (q : Spin) : Finset Pair :=
  { (q.val.1,q.val.2),(q.val.1,-q.val.2),(-q.val.1,q.val.2),(-q.val.1,-q.val.2) }

private lemma fiber_cases (q : Spin) :
    (∀ v : Pair, v ∈ fiber q ↔ ∃ r : Spin, r.val=v ∧ block q=block r) ∧
    (fiber q).card=if q.val.1=0 ∨ q.val.2=0 then 2 else 4 := by
  constructor
  · intro v
    constructor
    · intro hv
      simp only [fiber,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      all_goals exact ⟨⟨_,by simpa using q.property⟩,rfl,(orbit _ _).mpr (by simp [signOrbit])⟩
    · rintro ⟨r,rfl,eq⟩
      rcases (orbit q r).mp eq with ⟨a|a,b|b⟩
      all_goals rcases r with ⟨⟨z,w⟩,hr⟩
      all_goals simp_all [fiber,Prod.ext_iff]
  · rcases q with ⟨⟨u,v⟩,p⟩
    change Complex.normSq u+Complex.normSq v = 1 at p
    change ({(u,v),(u,-v),(-u,v),(-u,-v)} : Finset Pair).card = if u=0 ∨ v=0 then 2 else 4
    by_cases z : u=0 <;> by_cases w : v=0
    · simp [z,w] at p
    all_goals simp [z,w,Prod.ext_iff,CharZero.neg_eq_self_iff,CharZero.eq_neg_self_iff,Finset.card_insert_of_notMem]

private def unitReal : Spin := ⟨(1,0),by norm_num⟩
private def unitOther : Spin := ⟨(0,1),by norm_num⟩

private lemma lower_hit : orbitSq unitReal unitOther=2 ∧ frobSq (block unitReal) (block unitOther)=4 := by
  rw [square_energy,actual,actual]
  norm_num [orbitSq,near,unitReal,unitOther]

private lemma upper_curve (h : ℝ) (lo : 0≤h) (hi : h≤2) :
    ∃ q r : Spin, orbitSq q r=h ∧ frobSq (block q) (block r)=2*h*(4-h) := by
  let x := 1-h/2
  have x0 : 0≤x := by dsimp [x];linarith
  have x1 : x≤1 := by dsimp [x];linarith
  have pos : 0≤1-x^2 := by nlinarith [mul_nonneg x0 (sub_nonneg.mpr x1)]
  let y := Real.sqrt (1-x^2)
  have yy : y^2=1-x^2 := Real.sq_sqrt pos
  let r : Spin := ⟨(⟨x,y⟩,0),by simp [Complex.normSq_apply]; nlinarith⟩
  have sm : Complex.normSq ((1:ℂ)-r.val.1)=h := by
    simp [r,Complex.normSq_apply]; have hx : x=1-h/2 := rfl; nlinarith [yy]
  have lg : Complex.normSq ((1:ℂ)+r.val.1)=4-h := by
    simp [r,Complex.normSq_apply]; have hx : x=1-h/2 := rfl; nlinarith [yy]
  have ord : h≤4-h := by linarith
  have d : orbitSq unitReal r=h := by simp [orbitSq,near,unitReal,sm,lg,r,min_eq_left ord] at *
  refine ⟨unitReal,r,d,?_⟩
  rw [(metric unitReal r).1]
  change 2*(near 1 r.val.1*far 1 r.val.1+near 0 0*far 0 0)=_
  simp only [near,far,sm,lg,min_eq_left ord,max_eq_right ord]
  simp
  ring

private lemma branch_curve (t : ℝ) (ht : 0≤t) (hh : t≤1/2) :
    ∃ q r : Spin, interior (Real.sqrt t) q ∧ interior (Real.sqrt t) r ∧
      orbitSq q r=2*t ∧ frobSq (block q) (block r)=8*t^2 := by
  let a:=Real.sqrt (1-t)
  let m:=Real.sqrt t
  have aa : a^2=1-t := Real.sq_sqrt (by linarith)
  have mm : m^2=t := Real.sq_sqrt ht
  let q : Spin := ⟨(⟨a,0⟩,⟨m,0⟩),by simp [Complex.normSq_apply]; nlinarith⟩
  let r : Spin := ⟨(⟨a,0⟩,⟨0,m⟩),by simp [Complex.normSq_apply]; nlinarith⟩
  have pq : interior m q := by simp [interior,q,Complex.normSq_apply]; constructor <;> nlinarith
  have pr : interior m r := by simp [interior,r,Complex.normSq_apply]; constructor <;> nlinarith
  have a1 : near q.val.1 r.val.1=0 := by
    change near (⟨a,0⟩ : ℂ) ⟨a,0⟩=0
    simp [near,Complex.normSq_nonneg]
  have nb : near q.val.2 r.val.2=2*t := by simp [q,r,near,Complex.normSq_apply]; nlinarith
  have fb : far q.val.2 r.val.2=2*t := by simp [q,r,far,Complex.normSq_apply]; nlinarith
  refine ⟨q,r,pq,pr,by simp [orbitSq,a1,nb],?_⟩
  rw [(metric q r).1,a1,nb,fb];ring

private lemma sharp_exponent (α C : ℝ) (ha : 1/2<α) (hc : 0<C) :
    ∃ q r : Spin, C*(frobSq (block q) (block r))^α < orbitSq q r := by
  let e := 2*α-1
  let K := C*(8:ℝ)^α
  have he : 0<e := by dsimp [e];linarith
  have hk : 0<K := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  let t := min (1/2 : ℝ) ((1/K)^e⁻¹)
  have ht : 0<t := lt_min (by norm_num) (Real.rpow_pos_of_pos (one_div_pos.mpr hk) _)
  have cap : t^e≤1/K := by
    calc
      _ ≤ ((1/K)^e⁻¹)^e := Real.rpow_le_rpow ht.le (min_le_right _ _) he.le
      _ = _ := Real.rpow_inv_rpow (one_div_pos.mpr hk).le he.ne'
  have pow : (8*t^2)^α=(8:ℝ)^α*(t^e*t) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤8) (sq_nonneg _),← Real.rpow_natCast,
      ← Real.rpow_mul ht.le,← Real.rpow_add_one ht.ne']
    congr 2
    dsimp [e];ring
  obtain ⟨q,r,_,_,eq,de⟩ := branch_curve t ht.le (min_le_left _ _)
  refine ⟨q,r,?_⟩
  rw [eq,de,pow]
  have bound : K*(t^e)≤1 := (le_div_iff₀' hk).mp cap
  calc
    C*(8^α*(t^e*t)) = (K*t^e)*t := by dsimp [K];ring
    _ ≤ 1*t := mul_le_mul_of_nonneg_right bound ht.le
    _ < 2*t := by linarith

/-- A known gain and an orthogonal change of the two readout axes act on the rows. -/
def mounted (g : ℝ) (F B : Block) : Block :=
  ⟨g*(F.jj*B.jj+F.jk*B.kj),g*(F.jj*B.jk+F.jk*B.kk),
   g*(F.kj*B.jj+F.kk*B.kj),g*(F.kj*B.jk+F.kk*B.kk)⟩
def orthogonalFrame (F : Block) := F.jj^2+F.kj^2=1 ∧ F.jk^2+F.kk^2=1 ∧ F.jj*F.jk+F.kj*F.kk=0

private lemma calibration (g : ℝ) (F A B : Block) (hf : orthogonalFrame F) :
    frobSq (mounted g F A) (mounted g F B)=g^2*frobSq A B := by
  obtain ⟨h₁,h₂,h₃⟩ := hf
  simp only [frobSq,mounted]
  linear_combination g^2*((A.jj-B.jj)^2+(A.jk-B.jk)^2)*h₁ +
    g^2*((A.kj-B.kj)^2+(A.kk-B.kk)^2)*h₂ +
    2*g^2*((A.jj-B.jj)*(A.kj-B.kj)+(A.jk-B.jk)*(A.kk-B.kk))*h₃

def lowerProfile (h : ℝ) := if h≤1 then 2*h^2 else 4-2*(2-h)^2

private lemma lower_algebra (l k a b : ℝ) (small : l≤k) (z : 0≤l)
    (hb : k≤b) (total : l+k+a+b=4) :
    lowerProfile (l+k) ≤ 2*(l*a+k*b) := by
  have swap := mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr hb)
  unfold lowerProfile
  split_ifs with h
  · nlinarith [mul_nonneg z (sub_nonneg.mpr h),sq_nonneg l,
      show l*a+k*b = l^2+k^2+l*(4-2*(l+k))+(k-l)*(b-k) by linear_combination l*total]
  · nlinarith [sq_nonneg (l-(l+k-1)),
      show l*a+k*b = l^2+k^2+l*(4-2*(l+k))+(k-l)*(b-k) by linear_combination l*total]

private lemma lower_bound (q r : Spin) : lowerProfile (orbitSq q r)≤frobSq (block q) (block r) := by
  obtain ⟨z,zf,sz,_⟩:=chords q.val.1 r.val.1
  obtain ⟨w,wf,sw,_⟩:=chords q.val.2 r.val.2
  have total : near q.val.1 r.val.1+near q.val.2 r.val.2+far q.val.1 r.val.1+far q.val.2 r.val.2=4 :=
    by linarith [q.property,r.property]
  rw [(metric q r).1,orbitSq]
  rcases le_total (near q.val.1 r.val.1) (near q.val.2 r.val.2) with h|h
  · exact lower_algebra _ _ _ _ h z wf total
  · simpa only [add_comm] using lower_algebra _ _ _ _ h w zf (by linarith : near q.val.2 r.val.2+near q.val.1 r.val.1+far q.val.2 r.val.2+far q.val.1 r.val.1=4)

private lemma lower_curve (h : ℝ) (lo : 0≤h) (hi : h≤2) :
    ∃ q r : Spin, orbitSq q r=h ∧ frobSq (block q) (block r)=lowerProfile h := by
  by_cases cut : h≤1
  · obtain ⟨q,r,_,_,hd,he⟩ := branch_curve (h/2) (by linarith) (by linarith)
    exact ⟨q,r,by linarith,by simp only [he,lowerProfile,cut,ite_true];ring⟩
  · let c:=Real.sqrt (1/2)
    let x:=2-h
    let y:=Real.sqrt (1-x^2)
    have cc : c^2=1/2 := Real.sq_sqrt (by norm_num)
    have x0 : 0≤x := by dsimp [x];linarith
    have x1 : x≤1 := by dsimp [x];linarith
    have yy : y^2=1-x^2 := Real.sq_sqrt (by nlinarith [mul_nonneg x0 (sub_nonneg.mpr x1)])
    have rot : (c*x)^2+(c*y)^2=1/2 := by rw [mul_pow,mul_pow];nlinarith [show c^2*(x^2+y^2)=1/2 by rw [show x^2+y^2=1 by linarith, mul_one,cc]]
    let q : Spin := ⟨(⟨c,0⟩,⟨c,0⟩),by simp [Complex.normSq_apply];nlinarith⟩
    let r : Spin := ⟨(⟨c*x,c*y⟩,⟨0,c⟩),by simp [Complex.normSq_apply];nlinarith⟩
    have term : c*(c*x)=x/2 := by linear_combination x*cc
    have sm : Complex.normSq (q.val.1-r.val.1)=1-x := by simp [q,r,Complex.normSq_apply];nlinarith
    have lg : Complex.normSq (q.val.1+r.val.1)=1+x := by simp [q,r,Complex.normSq_apply];nlinarith
    have s : Complex.normSq (q.val.2-r.val.2)=1 := by simp [q,r,Complex.normSq_apply];nlinarith
    have l : Complex.normSq (q.val.2+r.val.2)=1 := by simp [q,r,Complex.normSq_apply];nlinarith
    have ord : 1-x≤1+x := by linarith
    refine ⟨q,r,?_,?_⟩
    · simp only [orbitSq,near,sm,lg,s,l,min_self,min_eq_left ord]
      dsimp [x];ring
    · rw [(metric q r).1]
      simp only [near,far,sm,lg,s,l,min_self,max_self,min_eq_left ord,max_eq_right ord,lowerProfile,cut,ite_false]
      dsimp [x];ring

private lemma quaternion_model (q : Spin) :
    Quaternion.normSq (quat q)=1 ∧
    (⟨0,1,0,0⟩ : ℍ[ℝ])*quat q*star (⟨0,1,0,0⟩ : ℍ[ℝ]) =
      ⟨q.val.1.re,q.val.1.im,-q.val.2.re,-q.val.2.im⟩ := by
  refine ⟨?_,?_⟩
  · have h:=q.property
    simp [quat,Quaternion.normSq_def',Complex.normSq_apply] at h ⊢
    linarith
  · ext <;> simp [quat]

/-- The block supplies both complex squares, the complete finite fibre, the intrinsic
upper chord profile, and witnesses for both the global and interior inverse moduli. -/
def BlockLaw (q r : Spin) (observed : Block) : Prop :=
  let h := orbitSq q r
  let e := frobSq (block q) observed
  squares observed=(r.val.1^2,r.val.2^2) ∧
  (block q=observed ↔ signOrbit q r) ∧
  (∀ B : Block, (∃ a : Spin, block a=B) ↔ ‖(squares B).1‖+‖(squares B).2‖=1) ∧
  ((∀ v : Pair, v ∈ fiber r ↔ ∃ a : Spin, a.val=v ∧ observed=block a) ∧
    (fiber r).card=if r.val.1=0 ∨ r.val.2=0 then 2 else 4) ∧
  (e=2*(near q.val.1 r.val.1*far q.val.1 r.val.1+near q.val.2 r.val.2*far q.val.2 r.val.2) ∧
    0≤h ∧ h≤2 ∧ h^2≤e ∧ e≤2*h*(4-h) ∧
    ∀ m : ℝ, interior m q → interior m r → 4*m^2*h≤e) ∧
  (∃ a b : Spin, orbitSq a b=2 ∧ frobSq (block a) (block b)=4) ∧
  (∀ h : ℝ, 0≤h → h≤2 → ∃ a b : Spin, orbitSq a b=h ∧ frobSq (block a) (block b)=2*h*(4-h)) ∧
  (∀ t : ℝ, 0≤t → t≤1/2 → ∃ a b : Spin, interior (Real.sqrt t) a ∧ interior (Real.sqrt t) b ∧
    orbitSq a b=2*t ∧ frobSq (block a) (block b)=8*t^2) ∧
  (Quaternion.normSq (quat r)=1 ∧
    (⟨0,1,0,0⟩ : ℍ[ℝ])*quat r*star (⟨0,1,0,0⟩ : ℍ[ℝ])=⟨r.val.1.re,r.val.1.im,-r.val.2.re,-r.val.2.im⟩) ∧
  (∀ F : Block, orthogonalFrame F → ∀ g : ℝ, frobSq (mounted g F (block q)) (mounted g F observed)=g^2*e) ∧
  (lowerProfile h≤e ∧ ∀ h : ℝ, 0≤h → h≤2 → ∃ a b : Spin, orbitSq a b=h ∧ frobSq (block a) (block b)=lowerProfile h) ∧
  (∀ α C : ℝ, 1/2<α → 0<C → ∃ a b : Spin, C*(frobSq (block a) (block b))^α < orbitSq a b)

/-- The real j,k block of quaternion conjugation has a sharp global square-root
inverse on the independent-sign quotient, with an exact linear bound off its two circles. -/
theorem plane_block_law (q r : Spin) : BlockLaw q r (block r) :=
  ⟨actual r,orbit q r,image,fiber_cases r,metric q r,⟨unitReal,unitOther,lower_hit⟩,
    upper_curve,branch_curve,quaternion_model r,fun F hf g => calibration g F _ _ hf,⟨lower_bound q r,lower_curve⟩,sharp_exponent⟩

end
end D5.S3.Geometry.UnitQuaternions.PairedComplexSquareInverse
