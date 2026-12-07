/- GID: D5/S3/Geometry/ProjectionRange/ProjectionToleranceEnvelope
   generality: G
   mirror-B: D5/B/S3/Geometry/ProjectionRange/ProjectionToleranceEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A tolerance in the true initial line shares sets the attained maximum difference in the final line shares. -/
import D5.S3.Geometry.ProjectionRange.EqualShareContinuation

noncomputable section
namespace D5.S3.Geometry.ProjectionRange.ProjectionToleranceEnvelope
open EqualShareContinuation

structure Setting where
  tilt : Tilt
  tolerance : ℝ
  nonneg : 0 ≤ tolerance
  bounded : tolerance ≤ 1

def cosine (t : Tilt) : ℝ := t.c^2-t.s^2
def sine (t : Tilt) : ℝ := 2*t.c*t.s
def height (e : ℝ) : ℝ := Real.sqrt (1-e^2)

def maximum (u : Setting) : ℝ :=
  if u.tolerance < cosine u.tilt then
    u.tolerance*cosine u.tilt + height u.tolerance*sine u.tilt else 1

structure Pair (u : Setting) where
  left : Pointer
  right : Pointer
  allowed : |first left-first right| ≤ u.tolerance

def discrepancy (u : Setting) (p : Pair u) : ℝ :=
  |finalShare u.tilt p.left-finalShare u.tilt p.right|

private theorem circle (t : Tilt) : (cosine t)^2+(sine t)^2=1 := by
  unfold cosine sine
  nlinarith only [congrArg (fun z : ℝ => z^2) t.circle]

private theorem unit (x : Pointer) : (x.val 0)^2+(x.val 1)^2+(x.val 2)^2=1 := by
  have h := EuclideanSpace.real_norm_sq_eq x.val
  rw [Fin.sum_univ_three,x.property] at h
  nlinarith

private def pointer (a b : ℝ) (h : a^2+b^2=1) : Pointer :=
  ⟨WithLp.toLp 2 ![a,b,0], by
    have q := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ![a,b,0] : Space)
    rw [Fin.sum_univ_three] at q
    change ‖(WithLp.toLp 2 ![a,b,0] : Space)‖^2=a^2+b^2+(0:ℝ)^2 at q
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a,b,0] : Space)]⟩

private theorem interval (t : Tilt) (x : Pointer) : 0 ≤ finalShare t x ∧ finalShare t x ≤ 1 := by
  have id : (t.c*x.val 0+t.s*x.val 1)^2+(t.s*x.val 0-t.c*x.val 1)^2 =
      (t.c^2+t.s^2)*((x.val 0)^2+(x.val 1)^2) := by ring
  rw [t.circle,one_mul] at id
  refine ⟨sq_nonneg _,?_⟩
  unfold finalShare
  nlinarith [unit x,sq_nonneg (x.val 2),sq_nonneg (t.s*x.val 0-t.c*x.val 1)]

private theorem strip (t : Tilt) (e h L : ℝ) (eh : e^2+h^2=1)
    (hl : L = cosine t*h-sine t*e) (hh : 0 ≤ h) (hL : 0 ≤ L) (x : Pointer) :
    h-L-sine t ≤ 2*(h*finalShare t x-L*first x) ∧
    2*(h*finalShare t x-L*first x) ≤ h-L+sine t := by
  let a := x.val 0
  let b := x.val 1
  let n := a^2+b^2
  let v := e*(a^2-b^2)+h*(2*a*b)
  have hn : 0 ≤ n := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hn1 : n ≤ 1 := by dsimp [n,a,b]; nlinarith [unit x,sq_nonneg (x.val 2)]
  have hvs : v^2+(h*(a^2-b^2)-e*(2*a*b))^2=n^2 := by
    dsimp [v,n]
    calc
      _ = (e^2+h^2)*(a^2+b^2)^2 := by ring
      _ = _ := by rw [eh,one_mul]
  have hv : -n ≤ v ∧ v ≤ n := by
    constructor <;> nlinarith [sq_nonneg (h*(a^2-b^2)-e*(2*a*b))]
  have sl : 0 ≤ sine t := mul_nonneg (mul_nonneg (by norm_num) t.hc) t.hs
  have radius : (sine t)^2-(h-L)^2=4*h*L*t.s^2 := by
    rw [hl]
    unfold cosine sine
    have ht := t.circle
    -- The determinant identity uses the unit length of the two directions.
    calc
      _ = (2*t.c*t.s)^2 * (1-e^2-h^2) +
          h^2*((t.c^2+t.s^2)^2-1) +
          4*h*((t.c^2-t.s^2)*h-2*t.c*t.s*e)*t.s^2 +
          2*h*(1-(t.c^2+t.s^2))*((t.c^2-t.s^2)*h-2*t.c*t.s*e) := by ring
      _ = _ := by rw [ht]; nlinarith only [congrArg (fun z : ℝ => (2*t.c*t.s)^2*z) eh]
  have radius_nonneg := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hh) hL) (sq_nonneg t.s)
  have lo : h-L-sine t ≤ 0 := by nlinarith
  have hi : 0 ≤ h-L+sine t := by nlinarith
  have value : 2*(h*finalShare t x-L*first x)=(h-L)*n+sine t*v := by
    rw [hl]
    dsimp [finalShare,first,cosine,sine,v,n,a,b]
    nlinarith only [congrArg (fun z : ℝ => h*((x.val 0)^2+(x.val 1)^2)*z) t.circle]
  rw [value]
  constructor
  · nlinarith only [mul_nonneg sl (show 0≤v+n by linarith [hv.1]),
      mul_nonneg (neg_nonneg.mpr lo) (sub_nonneg.mpr hn1)]
  · nlinarith only [mul_nonneg sl (sub_nonneg.mpr hv.2),mul_nonneg hi (sub_nonneg.mpr hn1)]

private theorem height_sq (u : Setting) : (height u.tolerance)^2=1-u.tolerance^2 :=
  Real.sq_sqrt (by
    nlinarith [mul_nonneg (sub_nonneg.mpr u.bounded) (show 0 ≤ 1+u.tolerance by linarith [u.nonneg])])

private theorem bound (u : Setting) (p : Pair u) : discrepancy u p ≤ maximum u := by
  unfold maximum discrepancy
  split_ifs with low
  · let k := cosine u.tilt
    let l := sine u.tilt
    let e := u.tolerance
    let h := height e
    let L := k*h-l*e
    have he : 0 ≤ e := u.nonneg
    have ek : e < k := low
    have sl : 0 ≤ l := mul_nonneg (mul_nonneg (by norm_num) u.tilt.hc) u.tilt.hs
    have kk : k^2+l^2=1 := circle _
    have hh : h^2=1-e^2 := height_sq u
    have h0 : 0 ≤ h := Real.sqrt_nonneg _
    have hp : 0<h := by nlinarith [sq_nonneg l,mul_pos (sub_pos.mpr ek) (show 0<k+e by linarith)]
    have L0 : 0 ≤ L := by
      have id : (k*h)^2-(l*e)^2=k^2-e^2 := by
        nlinarith only [congrArg (fun z : ℝ => k^2*z) hh,congrArg (fun z : ℝ => e^2*z) kk]
      dsimp [L]
      nlinarith [mul_nonneg (by linarith : 0≤k) h0,mul_nonneg sl he,
        mul_pos (sub_pos.mpr ek) (show 0<k+e by linarith)]
    obtain ⟨xl,xh⟩ := strip u.tilt e h L (by linarith) rfl h0 L0 p.left
    obtain ⟨yl,yh⟩ := strip u.tilt e h L (by linarith) rfl h0 L0 p.right
    have tol := abs_le.mp p.allowed
    have upper := mul_le_mul_of_nonneg_left tol.2 L0
    have lower := mul_le_mul_of_nonneg_left tol.1 L0
    have id : L*e+l=h*(e*k+h*l) := by
      dsimp [L]; nlinarith only [congrArg (fun z : ℝ => l*z) hh]
    change |finalShare u.tilt p.left-finalShare u.tilt p.right| ≤ e*k+h*l
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_left (a:=h) _ hp
      linarith only [lower,xl,yh,id]
    · apply le_of_mul_le_mul_left (a:=h) _ hp
      linarith only [upper,xh,yl,id]
  · obtain ⟨a,b⟩ := interval u.tilt p.left
    obtain ⟨c,d⟩ := interval u.tilt p.right
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem attainable (u : Setting) (seed : Pair u) :
    ∃ p : Pair u, discrepancy u p = maximum u := by
  let t := u.tilt
  let e := u.tolerance
  have he : 0 ≤ e := u.nonneg
  by_cases low : e < cosine t
  · let a := Real.sqrt ((1+e)/2)
    let b := Real.sqrt ((1-e)/2)
    have aa : a^2=(1+e)/2 := Real.sq_sqrt (by linarith)
    have bb : b^2=(1-e)/2 := Real.sq_sqrt (by change 0 ≤ (1-u.tolerance)/2; linarith [u.bounded])
    have hab : 0 ≤ 2*a*b := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have ab : 2*a*b=height e := by
      have sq : (2*a*b)^2=1-e^2 := by
        calc
          _ = 4*a^2*b^2 := by ring
          _ = _ := by rw [aa,bb]; ring
      have hs : (height e)^2=1-e^2 := height_sq u
      have nh : 0 ≤ height e := Real.sqrt_nonneg _
      nlinarith only [sq,hs,hab,nh]
    let x := pointer a b (by linarith)
    let y := pointer (-b) a (by nlinarith)
    have allowed : |first x-first y| ≤ e := by
      change |a^2-(-b)^2| ≤ e
      rw [show a^2-(-b)^2=e by nlinarith only [aa,bb],abs_of_nonneg he]
    refine ⟨⟨x,y,allowed⟩,?_⟩
    have id : (t.c*a+t.s*b)^2-(t.c*(-b)+t.s*a)^2 = e*cosine t+height e*sine t := by
      calc
        _ = (a^2-b^2)*cosine t+(2*a*b)*sine t := by unfold cosine sine; ring
        _ = _ := by rw [show a^2-b^2=e by linarith,ab]
    change |(t.c*a+t.s*b)^2-(t.c*(-b)+t.s*a)^2| = maximum u
    have sl : 0 ≤ sine t := mul_nonneg (mul_nonneg (by norm_num) t.hc) t.hs
    have nh : 0 ≤ height e := Real.sqrt_nonneg _
    rw [id,abs_of_nonneg (add_nonneg (mul_nonneg he (he.trans low.le)) (mul_nonneg nh sl))]
    exact (ite_eq_left low).symm
  · have full : maximum u=1 := ite_eq_right low
    by_cases hk : 0 ≤ cosine t
    · let x := pointer t.c t.s t.circle
      let y := pointer (-t.s) t.c (by nlinarith only [t.circle])
      have allowed : |first x-first y| ≤ e := by
        change |t.c^2-(-t.s)^2| ≤ e
        rw [neg_sq]
        change |cosine t| ≤ e
        rw [abs_of_nonneg hk]
        exact le_of_not_gt low
      refine ⟨⟨x,y,allowed⟩,?_⟩
      change |(t.c*t.c+t.s*t.s)^2-(t.c*(-t.s)+t.s*t.c)^2|=maximum u
      rw [full,show t.c*t.c+t.s*t.s=1 by nlinarith only [t.circle],
        show t.c*(-t.s)+t.s*t.c=0 by ring]
      norm_num
    · let same : EqualPair := ⟨seed.left,seed.left,rfl⟩
      obtain ⟨pair,hpair⟩ := (equal_share_gap t same).2.2.1
      have wider : ¬t.s ≤ t.c := by
        intro small
        apply hk
        exact (by unfold cosine; nlinarith only [mul_nonneg (sub_nonneg.mpr small) (add_nonneg t.hc t.hs)])
      have allowed : |first pair.left-first pair.right| ≤ e := by
        rw [pair.matched,sub_self,abs_zero]
        exact he
      refine ⟨⟨pair.left,pair.right,allowed⟩,?_⟩
      change gap t pair = maximum u
      simpa [peak,wider,full] using hpair

private theorem saturation (u : Setting) : maximum u=1 ↔ cosine u.tilt ≤ u.tolerance := by
  unfold maximum
  split_ifs with low
  · have h := height_sq u
    have k := circle u.tilt
    constructor
    · intro equal
      have pos := sq_pos_of_pos (sub_pos.mpr low)
      nlinarith only [h,k,equal,pos,sq_nonneg (height u.tolerance-sine u.tilt)]
    · exact fun h => False.elim (not_le.mpr low h)
  · exact ⟨fun _ => le_of_not_gt low,fun _ => rfl⟩

def Envelope (u : Setting) (p : Pair u) (r : ℝ) : Prop :=
  r = discrepancy u p ∧ r ≤ maximum u ∧ (∃ q : Pair u, discrepancy u q = maximum u) ∧
  (maximum u = 1 ↔ cosine u.tilt ≤ u.tolerance) ∧
  (∀ x : Pointer, projectedShare upright x=first x ∧ projectedShare u.tilt x=finalShare u.tilt x)

/-- For real three-dimensional unit pointers with true initial share difference at most the
tolerance, the piecewise discrepancy bound is attained and its saturation threshold is exact. -/
theorem tolerance_envelope (u : Setting) (p : Pair u) : Envelope u p (discrepancy u p) := by
  exact ⟨rfl,bound u p,attainable u p,saturation u,
    (equal_share_gap u.tilt ⟨p.left,p.left,rfl⟩).2.2.2.2⟩

end D5.S3.Geometry.ProjectionRange.ProjectionToleranceEnvelope
