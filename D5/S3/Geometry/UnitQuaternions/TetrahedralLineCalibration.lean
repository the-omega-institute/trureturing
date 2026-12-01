/- GID: D5/S3/Geometry/UnitQuaternions/TetrahedralLineCalibration
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/TetrahedralLineCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Twelve tetrahedral preparations of an unoriented line have a sharp, mount-dependent angular calibration. -/

import D5.S3.Geometry.UnitQuaternions.HurwitzComountedClick
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace D5.S3.Geometry.UnitQuaternions.TetrahedralLineCalibration
noncomputable section

structure V where
  x : ℝ
  y : ℝ
  z : ℝ

def dot (u v : V) := u.x*v.x + u.y*v.y + u.z*v.z
def normSq (u : V) := u.x^2 + u.y^2 + u.z^2
def fourth (u : V) := u.x^4 + u.y^4 + u.z^4
abbrev Axis := {v : V // normSq v = 1}

private def cyclic (u : V) : Fin 3 → V :=
  ![u, ⟨u.y,u.z,u.x⟩, ⟨u.z,u.x,u.y⟩]
private def signs (u : V) : Fin 4 → V :=
  ![u, ⟨u.x,-u.y,-u.z⟩, ⟨-u.x,u.y,-u.z⟩, ⟨-u.x,-u.y,u.z⟩]

/-- The twelve controls consist of a cyclic permutation and an even sign change. -/
def control (n : V) (i : Fin 3) (j : Fin 4) := signs (cyclic n i) j

def coordinates (v : V) : HurwitzAxisCovariance.Axis := ![v.x,v.y,v.z]

private def firstAddress : Fin 3 → HurwitzEndpointMoment.Address :=
  ![(false,false,false),(false,false,true),(false,false,false)]

private def secondAddress : Fin 3 → Fin 4 → HurwitzEndpointMoment.Address :=
  ![![(true,true,true),(false,true,false),(false,false,true),(true,false,false)],
    ![(true,false,false),(false,false,true),(false,true,false),(true,true,true)],
    ![(false,false,false),(true,true,false),(false,true,true),(true,false,true)]]

private def frame : HurwitzEndpointMoment.Address → Fin 3 × Fin 4
  | (false,false,false) => (1,0) | (false,false,true) => (2,2)
  | (false,true,false) => (2,1) | (false,true,true) => (1,2)
  | (true,false,false) => (2,3) | (true,false,true) => (1,3)
  | (true,true,false) => (1,1) | (true,true,true) => (2,0)

private theorem step (a : HurwitzEndpointMoment.Address) (v : V) :
    HurwitzAxisCovariance.rotate a (coordinates v)=coordinates (control v (frame a).1 (frame a).2) := by
  obtain ⟨x,y,z⟩:=a
  funext k
  cases x <;> cases y <;> cases z <;> fin_cases k <;>
    norm_num [frame,HurwitzAxisCovariance.rotate,HurwitzEndpointMoment.unit,
      HurwitzEndpointMoment.sign,coordinates,control,cyclic,signs] <;> ring

/-- Each control has a two-address word in the original quaternion instrument. -/
private theorem native (i : Fin 3) (j : Fin 4) :
    ∃ a b : HurwitzEndpointMoment.Address, ∀ v : V,
      HurwitzComountedClick.word [a,b] (coordinates v) = coordinates (control v i j) := by
  refine ⟨firstAddress i,secondAddress i j,?_⟩
  intro v
  simp only [HurwitzComountedClick.word,step]
  fin_cases i <;> fin_cases j <;> simp [firstAddress,secondAddress,frame,control,signs,cyclic,coordinates]

def mean (f : Fin 3 → Fin 4 → ℝ) := (∑ i, ∑ j, f i j)/12

private theorem unit_control (n : Axis) (i : Fin 3) (j : Fin 4) :
    normSq (control n.val i j)=1 := by
  have h:=n.property
  fin_cases i <;> fin_cases j <;> simp [control, signs, cyclic, normSq] at * <;> linarith

def moment (k : ℕ) (n a : Axis) :=
  mean (fun i j => dot a.val (control n.val i j)^k)

private theorem moments (n a : Axis) :
    moment 2 n a=1/3 ∧
    moment 4 n a=fourth n.val*fourth a.val/3+(1-fourth n.val)*(1-fourth a.val)/2 := by
  have h2 : moment 2 n a=normSq n.val*normSq a.val/3 := by
    simp [moment,mean,Fin.sum_univ_succ,control,cyclic,signs,normSq,dot]
    ring
  have h4 : moment 4 n a=fourth n.val*fourth a.val/3+
      (normSq n.val^2-fourth n.val)*(normSq a.val^2-fourth a.val)/2 := by
    simp [moment,mean,Fin.sum_univ_succ,control,cyclic,signs,normSq,fourth,dot]
    ring
  simp only [n.property,a.property,one_mul,one_pow] at h2 h4
  exact ⟨h2,h4⟩

/-- The relative rotation acts on the actual prepared vector by Rodrigues' formula. -/
def rotate (a : Axis) (θ : ℝ) (v : V) : V :=
  let c := Real.cos θ
  let s := Real.sin θ
  let p := (1-c)*dot a.val v
  ⟨c*v.x+s*(a.val.y*v.z-a.val.z*v.y)+p*a.val.x,
   c*v.y+s*(a.val.z*v.x-a.val.x*v.z)+p*a.val.y,
   c*v.z+s*(a.val.x*v.y-a.val.y*v.x)+p*a.val.z⟩

def loss (n a : Axis) (θ : ℝ) := mean fun i j =>
  let v := control n.val i j
  1 - dot v (rotate a θ v)^2

private theorem actual (a : Axis) (θ : ℝ) (v : V) (h : normSq v=1) :
    dot v (rotate a θ v)=Real.cos θ+(1-Real.cos θ)*dot a.val v^2 := by
  unfold normSq at h
  simp only [dot,rotate]
  linear_combination Real.cos θ*h

private theorem mean_poly (p : Fin 3 → Fin 4 → ℝ) (c : ℝ) :
    mean (fun i j => 1-(c+(1-c)*p i j^2)^2)=
      1-c^2-2*c*(1-c)*mean (fun i j => p i j^2)-(1-c)^2*mean (fun i j => p i j^4) := by
  simp only [mean,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  ring

def rate (s t : ℝ) := s*t/3+(1-s)*(1-t)/2
def guarantee (s : ℝ) := min (8*s/9) (4*(1-s)/3)

private theorem measured (n a : Axis) (θ : ℝ) :
    loss n a θ = Real.sin (θ/2)^2 *
      (8/3-2*(1-Real.cos θ)*(1/3+rate (fourth n.val) (fourth a.val))) := by
  have h := Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring] at h
  have trig := Real.sin_sq_add_cos_sq (θ/2)
  have half : Real.sin (θ/2)^2=(1-Real.cos θ)/2 := by linarith
  unfold loss
  simp only [actual _ _ _ (unit_control _ _ _)]
  rw [mean_poly]
  change 1-Real.cos θ^2-2*Real.cos θ*(1-Real.cos θ)*moment 2 n a-
    (1-Real.cos θ)^2*moment 4 n a=_
  rw [(moments n a).1,(moments n a).2,half]
  unfold rate
  ring

private theorem fourth_range (v : Axis) : 1/3 ≤ fourth v.val ∧ fourth v.val ≤ 1 := by
  have h := congrArg (fun r : ℝ => r^2) v.property
  simp only [normSq,one_pow] at h
  unfold fourth
  constructor
  · nlinarith [sq_nonneg (v.val.x^2-v.val.y^2),
      sq_nonneg (v.val.y^2-v.val.z^2),sq_nonneg (v.val.z^2-v.val.x^2)]
  · nlinarith [sq_nonneg (v.val.x*v.val.y),sq_nonneg (v.val.y*v.val.z),
      sq_nonneg (v.val.z*v.val.x)]

private theorem sharp (n a : Axis) (θ : ℝ) :
    guarantee (fourth n.val)*Real.sin (θ/2)^2 ≤ loss n a θ := by
  let s:=fourth n.val
  let t:=fourth a.val
  have hs : 1/3≤s ∧ s≤1 := fourth_range n
  have ht : 1/3≤t ∧ t≤1 := fourth_range a
  have pos : 0 ≤ rate s t := by
    unfold rate
    have : 0≤s*t := mul_nonneg (by linarith [hs.1]) (by linarith [ht.1])
    have := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)
    linarith
  have slope : guarantee s ≤ 8/3-4*(1/3+rate s t) := by
    unfold guarantee rate
    by_cases h : s≤3/5
    · apply le_trans (min_le_left _ _)
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.1)]
    · apply le_trans (min_le_right _ _)
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr ht.2)]
  have bound : guarantee s ≤ 8/3-2*(1-Real.cos θ)*(1/3+rate s t) := by
    have := mul_nonneg (show 0≤1+Real.cos θ by linarith [Real.neg_one_le_cos θ])
      (show 0≤1/3+rate s t by linarith)
    linarith
  rw [measured,mul_comm (guarantee _)]
  exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)

def coordinate : Axis := ⟨⟨1,0,0⟩,by norm_num [normSq]⟩
def diagonal : Axis := ⟨⟨Real.sqrt (1/3),Real.sqrt (1/3),Real.sqrt (1/3)⟩,by
  norm_num [normSq,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/3)]⟩

private theorem halfTurns (n : Axis) :
    loss n diagonal Real.pi=8*fourth n.val/9 ∧
    loss n coordinate Real.pi=4*(1-fourth n.val)/3 := by
  have hd : fourth diagonal.val=1/3 := by
    change Real.sqrt (1/3)^4+Real.sqrt (1/3)^4+Real.sqrt (1/3)^4=1/3
    rw [show Real.sqrt (1/3)^4=(1/3:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/3)]]
    norm_num
  have hc : fourth coordinate.val=1 := by norm_num [coordinate,fourth]
  simp only [measured,Real.sin_pi_div_two,Real.cos_pi,hd,hc,rate]
  constructor <;> ring

/-- Normalize a nonzero ray to a unit parameter for the instrument. -/
def mount (v : V) (h : 0<normSq v) : Axis :=
  ⟨⟨v.x/Real.sqrt (normSq v),v.y/Real.sqrt (normSq v),v.z/Real.sqrt (normSq v)⟩,by
    change (v.x/_)^2+(v.y/_)^2+(v.z/_)^2=1
    simp only [div_pow,Real.sq_sqrt h.le]
    field_simp
    exact Eq.symm (by rfl : normSq v=v.x^2+v.y^2+v.z^2)⟩

private theorem mount_fourth (v : V) (h : 0<normSq v) :
    fourth (mount v h).val=fourth v/(normSq v)^2 := by
  change (v.x/_)^4+(v.y/_)^4+(v.z/_)^4=_
  have hs : (Real.sqrt (normSq v))^4=(normSq v)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt h.le]
  simp only [div_pow,hs,fourth,add_div]

private theorem optimum (s : ℝ) :
    guarantee s≤8/15 ∧ (guarantee s=8/15 ↔ s=3/5) := by
  unfold guarantee
  by_cases h : s≤3/5
  · rw [min_eq_left (by linarith)]
    constructor
    · linarith
    · constructor <;> intro e <;> linarith
  · rw [min_eq_right (by linarith)]
    constructor
    · linarith
    · constructor <;> intro e <;> linarith

def plane (r : ℝ) := mount ⟨r,1,0⟩ (by simp [normSq]; positivity)
def golden : ℝ := (1+Real.sqrt 5)/2

private theorem planar (r : ℝ) (h : 1≤r) :
    guarantee (fourth (plane r).val)=8/15 ↔ r=golden := by
  rw [(optimum _).2]
  unfold plane
  rw [mount_fourth]
  simp only [normSq,fourth,one_pow,zero_pow (by decide : (4:ℕ)≠0),
    zero_pow (by decide : (2:ℕ)≠0),add_zero]
  have den : 0 < r^2+1 := by positivity
  have pos : 0 < r^2+r-1 := by nlinarith [sq_nonneg (r-1)]
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have gold : golden^2-golden-1=0 := by unfold golden; nlinarith
  have gp : 0<golden := by unfold golden; positivity
  constructor
  · intro e
    field_simp at e
    have f : (r^2-r-1)*(r^2+r-1)=0 := by linarith [e,show (r^2-r-1)*(r^2+r-1)=r^4-3*r^2+1 by ring]
    have root := (mul_eq_zero.mp f).resolve_right pos.ne'
    have roots : (r-golden)*(r+golden-1)=0 := by nlinarith only [gold,root]
    have := (mul_eq_zero.mp roots).resolve_right (show r+golden-1≠0 by linarith)
    linarith
  · rintro rfl
    field_simp
    nlinarith only [show (golden^2-golden-1)*(golden^2+golden-1)=0 by rw [gold,zero_mul]]

private theorem residue (x : ZMod 16) :
    (x^2=0 ∧ 8*x=0) ∨ (x^2=4 ∧ 8*x=0) ∨ (x^2=1 ∧ 8*x=8) ∨ (x^2=9 ∧ 8*x=8) := by
  revert x
  decide

private theorem parity (x y z : ZMod 16)
    (e : 5*((x^2)^2+(y^2)^2+(z^2)^2)=3*(x^2+y^2+z^2)^2) :
    8*x=0 ∧ 8*y=0 ∧ 8*z=0 := by
  rcases residue x with ⟨hx,hx'⟩|⟨hx,hx'⟩|⟨hx,hx'⟩|⟨hx,hx'⟩ <;>
    rcases residue y with ⟨hy,hy'⟩|⟨hy,hy'⟩|⟨hy,hy'⟩|⟨hy,hy'⟩ <;>
    rcases residue z with ⟨hz,hz'⟩|⟨hz,hz'⟩|⟨hz,hz'⟩|⟨hz,hz'⟩ <;>
    rw [hx,hy,hz] at e <;> rw [hx',hy',hz'] <;> first | decide | (exfalso; revert e; decide)

private theorem two_dvd (x : ℤ) (h : (8:ZMod 16)*(x:ZMod 16)=0) : 2∣x := by
  have h' : ((8*x:ℤ):ZMod 16)=0 := by push_cast; exact h
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (8*x) 16).mp h'
  rcases d with ⟨k,hk⟩
  exact ⟨k,by omega⟩

private theorem arithmetic (x y z : ℤ) (h : ¬(2∣x ∧ 2∣y ∧ 2∣z)) :
    5*(x^4+y^4+z^4) ≠ 3*(x^2+y^2+z^2)^2 := by
  intro e
  have eq := congrArg (fun t : ℤ => (t : ZMod 16)) e
  push_cast at eq
  have red := parity x y z (by convert eq using 1; ring)
  exact h ⟨two_dvd _ red.1,two_dvd _ red.2.1,two_dvd _ red.2.2⟩

private theorem rational (x y z : ℤ) (v : V) (hv : v=⟨x,y,z⟩)
    (hp : 0<normSq v) (prim : ¬(2∣x ∧ 2∣y ∧ 2∣z)) :
    guarantee (fourth (mount v hp).val)<8/15 := by
  refine lt_of_le_of_ne (optimum _).1 ?_
  intro e
  have eq := (optimum _).2.mp e
  rw [mount_fourth] at eq
  have he : 5*fourth v=3*(normSq v)^2 := by field_simp at eq; linarith
  subst v
  change (5:ℝ)*((x:ℝ)^4+(y:ℝ)^4+(z:ℝ)^4)=3*((x:ℝ)^2+(y:ℝ)^2+(z:ℝ)^2)^2 at he
  exact arithmetic x y z prim (by exact_mod_cast he)

/-- A coordinate line is insensitive to relative half turns about the three coordinate axes. -/
def coordinateLine (v : V) : Prop :=
  (v.x=0 ∧ v.y=0) ∨ (v.y=0 ∧ v.z=0) ∨ (v.z=0 ∧ v.x=0)

private theorem coordinate_iff (v : Axis) : fourth v.val=1 ↔ coordinateLine v.val := by
  have hn:=congrArg (fun r : ℝ => r^2) v.property
  simp only [normSq,one_pow] at hn
  unfold fourth coordinateLine
  constructor
  · intro h
    have eq : (v.val.x*v.val.y)^2+(v.val.y*v.val.z)^2+(v.val.z*v.val.x)^2=0 := by nlinarith
    have xy : v.val.x*v.val.y=0 := by nlinarith [sq_nonneg (v.val.z*v.val.x),sq_nonneg (v.val.y*v.val.z)]
    have yz : v.val.y*v.val.z=0 := by nlinarith [sq_nonneg (v.val.x*v.val.y),sq_nonneg (v.val.z*v.val.x)]
    have zx : v.val.z*v.val.x=0 := by nlinarith [sq_nonneg (v.val.x*v.val.y),sq_nonneg (v.val.y*v.val.z)]
    simp only [mul_eq_zero] at xy yz zx
    tauto
  · rintro (⟨hx,hy⟩|⟨hy,hz⟩|⟨hz,hx⟩) <;> grind

private theorem zero_loss (n a : Axis) (θ : ℝ) :
    loss n a θ=0 ↔ Real.sin (θ/2)=0 ∨
      (coordinateLine n.val ∧ Real.cos θ= -1 ∧ coordinateLine a.val) := by
  by_cases hn : coordinateLine n.val
  · have hn' := (coordinate_iff n).2 hn
    have ht:=fourth_range a
    have c0 : 0≤1+Real.cos θ := by linarith [Real.neg_one_le_cos θ]
    have t0 : 0<1+fourth a.val := by linarith [ht.1]
    have te : (8/3-2*(1-Real.cos θ)*(1/3+rate 1 (fourth a.val))=0) ↔
        (Real.cos θ= -1 ∧ coordinateLine a.val) := by
      unfold rate
      rw [← coordinate_iff]
      constructor
      · intro e
        have id : 4*(1-fourth a.val)+2*((1+Real.cos θ)*(1+fourth a.val))=0 := by linarith
        have hprod:=mul_nonneg c0 t0.le
        have h1 : fourth a.val=1 := by linarith [ht.2]
        rw [h1] at id
        exact ⟨by linarith,h1⟩
      · rintro ⟨hc,ha⟩
        rw [hc,ha]
        norm_num
    rw [measured,hn',mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ)≠0),te]
    simp [hn]
  · have hn' : fourth n.val<1 := lt_of_le_of_ne (fourth_range n).2 (fun h => hn ((coordinate_iff n).1 h))
    have hc : 0<guarantee (fourth n.val) := by
      unfold guarantee
      apply lt_min <;> linarith [(fourth_range n).1]
    constructor
    · intro e
      have bound:=sharp n a θ
      rw [e] at bound
      left
      by_contra h
      exact (not_lt_of_ge bound) (mul_pos hc (sq_pos_of_ne_zero h))
    · rintro (h|⟨c,_⟩)
      · rw [measured,h,zero_pow (by decide : (2:ℕ)≠0),zero_mul]
      · exact (hn c).elim

/-- Randomly choose one of two rational projective lines before the twelve controls. -/
def mixed (a : Axis) (θ : ℝ) := (2/5)*loss coordinate a θ+(3/5)*loss diagonal a θ

private theorem mixed_law (a : Axis) (θ : ℝ) :
    mixed a θ=Real.sin (θ/2)^2*(8/5+(16/15)*Real.cos θ) ∧
    (8/15)*Real.sin (θ/2)^2≤mixed a θ ∧ mixed a Real.pi=8/15 := by
  have hd : fourth diagonal.val=1/3 := by
    change Real.sqrt (1/3)^4+Real.sqrt (1/3)^4+Real.sqrt (1/3)^4=1/3
    rw [show Real.sqrt (1/3)^4=(1/3:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/3)]]
    norm_num
  have hc : fourth coordinate.val=1 := by norm_num [coordinate,fourth]
  have eq (x : ℝ) : mixed a x=Real.sin (x/2)^2*(8/5+(16/15)*Real.cos x) := by
    simp only [mixed,measured,hc,hd,rate]
    ring
  refine ⟨eq θ,?_,?_⟩
  · rw [eq,mul_comm (8/15)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith [Real.neg_one_le_cos θ]
  · rw [eq,Real.sin_pi_div_two,Real.cos_pi]
    norm_num

abbrev Pose := Axis × ℝ
def reading (n : Axis) (p : Pose) := loss n p.1 p.2

/-- The recorded loss, its sharp calibration, and attainability of the best mount. -/
def Calibration (n : Axis) (p : Pose) (l : ℝ) : Prop :=
  l=Real.sin (p.2/2)^2*
    (8/3-2*(1-Real.cos p.2)*(1/3+rate (fourth n.val) (fourth p.1.val))) ∧
  moment 2 n p.1=1/3 ∧ moment 4 n p.1=rate (fourth n.val) (fourth p.1.val) ∧
  guarantee (fourth n.val)*Real.sin (p.2/2)^2≤l ∧
  loss n diagonal Real.pi=8*fourth n.val/9 ∧
  loss n coordinate Real.pi=4*(1-fourth n.val)/3 ∧
  (∀ c : ℝ, (∀ a θ, c*Real.sin (θ/2)^2≤loss n a θ) ↔ c≤guarantee (fourth n.val)) ∧
  guarantee (fourth n.val)≤8/15 ∧ (guarantee (fourth n.val)=8/15 ↔ fourth n.val=3/5) ∧
  guarantee (fourth (plane golden).val)=8/15 ∧
  (∀ r : ℝ, 1≤r → (guarantee (fourth (plane r).val)=8/15 ↔ r=golden)) ∧
  (loss n p.1 p.2=0 ↔ Real.sin (p.2/2)=0 ∨
    (coordinateLine n.val ∧ Real.cos p.2= -1 ∧ coordinateLine p.1.val)) ∧
  (mixed p.1 p.2=Real.sin (p.2/2)^2*(8/5+(16/15)*Real.cos p.2) ∧
    (8/15)*Real.sin (p.2/2)^2≤mixed p.1 p.2 ∧ mixed p.1 Real.pi=8/15) ∧
  (∀ (i : Fin 3) (j : Fin 4), ∃ a b : HurwitzEndpointMoment.Address, ∀ v : V,
    HurwitzComountedClick.word [a,b] (coordinates v)=coordinates (control v i j)) ∧
  ∀ (x y z : ℤ) (hp : 0<normSq ⟨x,y,z⟩), ¬(2∣x ∧ 2∣y ∧ 2∣z) →
    guarantee (fourth (mount ⟨x,y,z⟩ hp).val)<8/15

theorem line_calibration_law (n : Axis) (p : Pose) : Calibration n p (reading n p) := by
  have hh := halfTurns n
  refine ⟨measured n p.1 p.2,(moments n p.1).1,(moments n p.1).2,sharp n p.1 p.2,
    hh.1,hh.2,?_,(optimum _).1,(optimum _).2,?_,planar,zero_loss n p.1 p.2,mixed_law p.1 p.2,native,fun x y z hp => rational x y z _ rfl hp⟩
  · intro c
    constructor
    · intro hall
      have h1:=hall diagonal Real.pi
      have h2:=hall coordinate Real.pi
      rw [Real.sin_pi_div_two,one_pow,mul_one,hh.1] at h1
      rw [Real.sin_pi_div_two,one_pow,mul_one,hh.2] at h2
      exact le_min h1 h2
    · intro hc a θ
      exact le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (sharp n a θ)
  · apply (planar golden ?_).2 rfl
    unfold golden
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg 5]

end
end D5.S3.Geometry.UnitQuaternions.TetrahedralLineCalibration
