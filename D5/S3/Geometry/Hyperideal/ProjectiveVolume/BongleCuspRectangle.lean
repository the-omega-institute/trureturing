/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/BongleCuspRectangle
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/BongleCuspRectangle
   mirror-E: none(waiver:unbounded-symbolic-cusp-chart)
   anchors: []
   utility: none
   digest: Literal nine-plane B-infinity cusp section is exactly a rectangular prism after an actual Lorentz inversion. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.HorosphereMeridian

set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.BongleCuspRectangle
open IdealAxialHolonomy HoroballPacking HorosphereMeridian

def radSq (x y t : ℝ) : ℝ := x^2+y^2+t^2

theorem radSq_pos (x y t : ℝ) (ht : 0 < t) : 0 < radSq x y t := by
  unfold radSq
  nlinarith only [sq_nonneg x,sq_nonneg y,sq_pos_of_pos ht]

/-- The inverse about a unit boundary hemisphere interchanges the actual
two null coordinates and leaves the screen coordinates fixed. -/
def inversion (p : V) : V := (p.2.1,p.1,p.2.2.1,p.2.2.2)

theorem inversion_isometry (p q : V) :
    lorentz (inversion p) (inversion q)=lorentz p q := by
  simp only [inversion,lorentz]
  ring

theorem inversion_involutive : Function.Involutive inversion := by
  intro p; rcases p with ⟨a,b,x,y⟩; rfl

/-- Actual upper-half-space inversion with no approximate arithmetic. -/
theorem inversion_upperPoint (x y t : ℝ) (ht : 0 < t) :
    inversion (upperPoint t x y)=
      upperPoint (t/radSq x y t) (x/radSq x y t) (y/radSq x y t) := by
  have hR := radSq_pos x y t ht
  apply Prod.ext
  · simp only [inversion,upperPoint,unitPoint]
    field_simp [ht.ne',hR.ne']
    unfold radSq
    ring
  · apply Prod.ext
    · simp only [inversion,upperPoint,unitPoint]
      field_simp [ht.ne']
      unfold radSq
      ring
    · apply Prod.ext <;> simp only [inversion,upperPoint,unitPoint] <;>
        field_simp [ht.ne',hR.ne']

/-- Translate the finite midpoint cusp to the origin then invert it to the
ideal ray at infinity; the map is an actual Lorentz isometry. -/
noncomputable def midpointChart (p : V) : V := inversion (parabolic (-1/2) 1 p)

theorem midpointChart_isometry (p q : V) :
    lorentz (midpointChart p) (midpointChart q)=lorentz p q := by
  unfold midpointChart
  rw [inversion_isometry,parabolic_isometry _ _ (Or.inl rfl)]

theorem midpointChart_upperPoint (x y t : ℝ) (ht : 0 < t) :
    midpointChart (upperPoint t x y)=
      upperPoint (t/radSq (x-1/2) y t) ((x-1/2)/radSq (x-1/2) y t)
        (y/radSq (x-1/2) y t) := by
  unfold midpointChart
  have h : parabolic (-1/2) 1 (upperPoint t x y) = upperPoint t (x-1/2) y := by
    unfold upperPoint
    rw [parabolic_unitPoint _ _ _ _ _ (inv_pos.mpr ht) (Or.inl rfl)]
    congr 1 <;> field_simp [ht.ne']
    ring
  rw [h,inversion_upperPoint _ _ _ ht]

/-- Three vertical lateral faces of the genuine B∞ cell above the triangle
with centres (-1,0), (1/2,s/2), (1/2,-s/2), where s²=3. -/
def upperFaces (s x y : ℝ) : Prop :=
  x≤1/2 ∧ 0≤x-s*y+1 ∧ 0≤x+s*y+1

/-- The three lower lateral faces are the inversion images of the upper
ones under radius-1/2 hemisphere inversion about zero. -/
def lowerFaces (s x y t : ℝ) : Prop :=
  0≤2*radSq x y t-x ∧ 0≤4*radSq x y t+x-s*y ∧
    0≤4*radSq x y t+x+s*y

/-- Exterior halfspaces of the three truncation hemispheres of radius
sqrt(3)/2 at the equatorial centres. -/
def truncationFaces (s x y t : ℝ) : Prop :=
  0≤radSq x y t+2*x+1/4 ∧
    0≤radSq (x-1/2) y t-s*y ∧
    0≤radSq (x-1/2) y t+s*y

/-- Actual nine geometric face inequalities of the B∞ cell. -/
def cell (s x y t : ℝ) : Prop :=
  upperFaces s x y ∧ lowerFaces s x y t ∧ truncationFaces s x y t

/-- Diameter 1/2 cusp horoball at midpoint (1/2,0). -/
def midpointBall (x y t : ℝ) : Prop := radSq (x-1/2) y t≤t/2

theorem midpointBall_lorentz_iff (x y t : ℝ) (ht : 0 < t) :
    midpointBall x y t ↔ depth (upperPoint t x y) (boundaryRay (1/2) 0)≤1/2 := by
  rw [upperPoint_finite_ball_iff t x y (1/2) 0 (1/2) ht]
  unfold midpointBall radSq
  constructor <;> intro h <;> nlinarith only [h]

/-- The lower face definitions are literally the radius-1/2 inversion
preimages, not independently stipulated hemisphere offsets. -/
theorem lowerFaces_inverted_upper (s x y t : ℝ) (ht : 0 < t) :
    lowerFaces s x y t ↔
      upperFaces s (x/(4*radSq x y t)) (y/(4*radSq x y t)) := by
  have hR : 0 < radSq x y t := radSq_pos x y t ht
  have hD : 0 < 4*radSq x y t := by positivity
  unfold lowerFaces upperFaces
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(div_le_iff₀ hD).mpr (by linarith),?_,?_⟩
    · have he : x/(4*radSq x y t)-s*(y/(4*radSq x y t))+1 =
          (4*radSq x y t+x-s*y)/(4*radSq x y t) := by
        field_simp [hR.ne']; ring
      rw [he]; exact div_nonneg h₂ hD.le
    · have he : x/(4*radSq x y t)+s*(y/(4*radSq x y t))+1 =
          (4*radSq x y t+x+s*y)/(4*radSq x y t) := by
        field_simp [hR.ne']; ring
      rw [he]; exact div_nonneg h₃ hD.le
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨by linarith [(div_le_iff₀ hD).mp h₁],?_,?_⟩
    · have he : x/(4*radSq x y t)-s*(y/(4*radSq x y t))+1 =
          (4*radSq x y t+x-s*y)/(4*radSq x y t) := by
        field_simp [hR.ne']; ring
      rw [he] at h₂
      by_contra! hn
      have hh := div_neg_of_neg_of_pos hn hD
      linarith
    · have he : x/(4*radSq x y t)+s*(y/(4*radSq x y t))+1 =
          (4*radSq x y t+x+s*y)/(4*radSq x y t) := by
        field_simp [hR.ne']; ring
      rw [he] at h₃
      by_contra! hn
      have hh := div_neg_of_neg_of_pos hn hD
      linarith

/-- Actual Euclidean hemispheres in the model, with exact radius²=3/4. -/
theorem truncationFaces_hemispheres (s x y t : ℝ) (hs : s^2=3) :
    truncationFaces s x y t ↔
      (3/4≤radSq (x+1) y t ∧
       3/4≤radSq (x-1/2) (y-s/2) t ∧
       3/4≤radSq (x-1/2) (y+s/2) t) := by
  unfold truncationFaces radSq
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> refine ⟨?_,?_,?_⟩ <;>
    nlinarith only [h₁,h₂,h₃,hs]

/-- Every point of the midpoint horoball lies strictly inside all five
nonincident faces. This excludes extra clipping of the local cusp section. -/
theorem nonincident_strict (s x y t : ℝ) (hs : s^2=3) (_hs0 : 0<s)
    (hball : midpointBall x y t) :
    0<x-s*y+1 ∧ 0<x+s*y+1 ∧
    0<4*radSq x y t+x-s*y ∧ 0<4*radSq x y t+x+s*y ∧
    0<radSq x y t+2*x+1/4 := by
  let u := x-1/2
  have hxy : u^2+y^2≤1/16 := by
    change radSq u y t≤t/2 at hball
    unfold radSq at hball
    nlinarith only [hball,sq_nonneg (t-1/4)]
  have hu : -1/4≤u := by
    by_contra! h
    nlinarith only [hxy,sq_nonneg y,mul_pos (show 0 < -u-1/4 by linarith)
      (show 0 < -u+1/4 by linarith)]
  have hU : u≤1/4 := by
    by_contra! h
    nlinarith only [hxy,sq_nonneg y,mul_pos (show 0<u-1/4 by linarith)
      (show 0<u+1/4 by linarith)]
  have hsy : (s*y)^2≤3/16 := by
    have hm := mul_le_mul_of_nonneg_left (show y^2≤1/16 by nlinarith only [hxy,sq_nonneg u])
      (show 0≤s^2 by positivity)
    rw [hs] at hm
    nlinarith only [hm,show (s*y)^2=s^2*y^2 by ring,hs]
  have hsyL : -1/2≤s*y := by
    by_contra! h
    nlinarith only [hsy,mul_pos (show 0 < -s*y-1/2 by linarith)
      (show 0 < -s*y+1/2 by linarith)]
  have hsyU : s*y≤1/2 := by
    by_contra! h
    nlinarith only [hsy,mul_pos (show 0<s*y-1/2 by linarith)
      (show 0<s*y+1/2 by linarith)]
  have hR : radSq x y t=radSq u y t+u+1/4 := by unfold radSq u; ring
  have hR0 : 0≤radSq u y t := by unfold radSq; positivity
  have hnorm : (5^2+s^2)*(u^2+y^2)=28*(u^2+y^2) := by rw [hs]; norm_num
  have hminus : (5*u-s*y)^2≤7/4 := by
    have hid : (5*u-s*y)^2+(s*u+5*y)^2=(5^2+s^2)*(u^2+y^2) := by ring
    rw [hnorm] at hid
    nlinarith only [hid,hxy,sq_nonneg (s*u+5*y)]
  have hplus : (5*u+s*y)^2≤7/4 := by
    have hid : (5*u+s*y)^2+(s*u-5*y)^2=(5^2+s^2)*(u^2+y^2) := by ring
    rw [hnorm] at hid
    nlinarith only [hid,hxy,sq_nonneg (s*u-5*y)]
  have hm : -3/2<5*u-s*y := by
    by_contra! h
    nlinarith only [hminus,mul_nonneg (show 0 < -(5*u-s*y)+3/2 by linarith).le
      (show 0≤ -(5*u-s*y)-3/2 by linarith)]
  have hp : -3/2<5*u+s*y := by
    by_contra! h
    nlinarith only [hplus,mul_nonneg (show 0 < -(5*u+s*y)+3/2 by linarith).le
      (show 0≤ -(5*u+s*y)-3/2 by linarith)]
  have hx : x=u+1/2 := by dsimp [u]; ring
  rw [hR]
  exact ⟨by linarith [hx,hu,hsyU],by linarith [hx,hu,hsyL],
    by linarith [hx,hR0,hm],by linarith [hx,hR0,hp],by linarith [hx,hR0,hu]⟩

/-- Only the four genuinely incident planes remain on the cusp ball. -/
theorem cell_on_midpointBall (s x y t : ℝ) (hs : s^2=3) (hs0 : 0<s)
    (hball : midpointBall x y t) :
    cell s x y t ↔
      (x≤1/2 ∧ 0≤2*radSq x y t-x ∧
        0≤radSq (x-1/2) y t-s*y ∧ 0≤radSq (x-1/2) y t+s*y) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := nonincident_strict s x y t hs hs0 hball
  constructor
  · rintro ⟨⟨hU,_,_⟩,⟨hL,_,_⟩,⟨_,hT,hT'⟩⟩
    exact ⟨hU,hL,hT,hT'⟩
  · rintro ⟨hU,hL,hT,hT'⟩
    exact ⟨⟨hU,h₁.le,h₂.le⟩,⟨hL,h₃.le,h₄.le⟩,⟨h₅.le,hT,hT'⟩⟩

/-- Entire closed cusp neighborhood under the actual midpoint inversion:
a vertical prism -2≤X≤0, -1/s≤Y≤1/s and T≥2. No hidden geometric
restriction by nonincident faces remains. -/
theorem midpoint_cusp_prism (s x y t : ℝ) (hs : s^2=3) (hs0 : 0<s) (ht : 0<t) :
    let R := radSq (x-1/2) y t
    let X := (x-1/2)/R
    let Y := y/R
    let T := t/R
    (cell s x y t ∧ midpointBall x y t) ↔
      (-2≤X ∧ X≤0 ∧ -1/s≤Y ∧ Y≤1/s ∧ 2≤T) := by
  dsimp
  let R := radSq (x-1/2) y t
  have hR : 0<R := radSq_pos _ _ _ ht
  have hidentity : 2*radSq x y t-x=2*R+(x-1/2) := by dsimp [R,radSq]; ring
  have hball : midpointBall x y t ↔ 2≤t/R := by
    change R≤t/2 ↔ 2≤t/R
    rw [le_div_iff₀ hR]
    constructor <;> intro h <;> linarith
  have hXlower : -2≤(x-1/2)/R ↔ 0≤2*radSq x y t-x := by
    rw [le_div_iff₀ hR,hidentity]
    constructor <;> intro h <;> linarith
  have hXupper : (x-1/2)/R≤0 ↔ x≤1/2 := by
    rw [div_le_iff₀ hR]; simp
  have hYlower : -1/s≤y/R ↔ 0≤R+s*y := by
    rw [le_div_iff₀ hR]
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_right h hs0.le
      have he : (-1/s)*R*s= -R := by field_simp
      rw [he] at h'; linarith
    · intro h
      by_contra! hn
      have h' := mul_lt_mul_of_pos_right hn hs0
      have he : (-1/s)*R*s= -R := by field_simp
      rw [he] at h'; linarith
  have hYupper : y/R≤1/s ↔ 0≤R-s*y := by
    rw [div_le_iff₀ hR]
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_right h hs0.le
      have he : (1/s)*R*s=R := by field_simp
      rw [he] at h'; linarith
    · intro h
      by_contra! hn
      have h' := mul_lt_mul_of_pos_right hn hs0
      have he : (1/s)*R*s=R := by field_simp
      rw [he] at h'; linarith
  constructor
  · rintro ⟨hc,hb⟩
    obtain ⟨hU,hL,hA,hB⟩ := (cell_on_midpointBall s x y t hs hs0 hb).mp hc
    exact ⟨hXlower.mpr hL,hXupper.mpr hU,hYlower.mpr hB,hYupper.mpr hA,hball.mp hb⟩
  · rintro ⟨hL,hU,hY,hY',hT⟩
    have hb := hball.mpr hT
    exact ⟨(cell_on_midpointBall s x y t hs hs0 hb).mpr
      ⟨hXupper.mp hU,hXlower.mp hL,hYupper.mp hY',hYlower.mp hY⟩,hb⟩


/-- Reciprocal radial square under ordinary inversion. -/
theorem radial_inversion_identity (x y t : ℝ) (ht : 0<t) :
    radSq (x/radSq x y t) (y/radSq x y t) (t/radSq x y t) =
      (radSq x y t)⁻¹ := by
  have hR := radSq_pos x y t ht
  unfold radSq at *
  field_simp [hR.ne']

/-- Every point of the prism with T≥2 is actually attained by a point of
the original cell and closed cusp ball, not merely a necessary restriction. -/
theorem midpoint_prism_surjective (s X Y T : ℝ) (hs : s^2=3) (hs0 : 0<s)
    (hX : -2≤X ∧ X≤0) (hY : -1/s≤Y ∧ Y≤1/s) (hT : 2≤T) :
    ∃ x y t : ℝ, 0<t ∧ cell s x y t ∧ midpointBall x y t ∧
      midpointChart (upperPoint t x y)=upperPoint T X Y := by
  have ht : 0<T := by linarith
  let D := radSq X Y T
  have hD : 0<D := radSq_pos _ _ _ ht
  let x := 1/2+X/D
  let y := Y/D
  let t := T/D
  have ht' : 0<t := div_pos ht hD
  have hx : x-1/2=X/D := by dsimp [x]; ring
  have hR : radSq (x-1/2) y t=D⁻¹ := by
    rw [hx]
    exact radial_inversion_identity X Y T ht
  have hTX : (x-1/2)/radSq (x-1/2) y t=X := by
    rw [hR,hx]; field_simp [hD.ne']
  have hTY : y/radSq (x-1/2) y t=Y := by
    rw [hR]; dsimp [y]; field_simp [hD.ne']
  have hTT : t/radSq (x-1/2) y t=T := by
    rw [hR]; dsimp [t]; field_simp [hD.ne']
  have hc : cell s x y t ∧ midpointBall x y t :=
    (midpoint_cusp_prism s x y t hs hs0 ht').mpr (by
      rw [hTX,hTY,hTT]; exact ⟨hX.1,hX.2,hY.1,hY.2,hT⟩)
  refine ⟨x,y,t,ht',hc.1,hc.2,?_⟩
  rw [midpointChart_upperPoint x y t ht',hTX,hTY,hTT]

/-- At the actual height-two horosphere, the developed full horizontal
side and full transverse side of B∞ have respective lengths 1 and 1/s.
These are measured by the already proved Lorentz-induced screen metric. -/
theorem midpoint_rectangle_side_lengths (s : ℝ) (hs : 0<s) (X Y : ℝ) :
    screenLength (upperPoint 2 (-2) Y) (upperPoint 2 0 Y)=1 ∧
    screenLength (upperPoint 2 X (-1/s)) (upperPoint 2 X (1/s))=1/s := by
  constructor
  · norm_num [screenLength,screenSq,upperPoint,unitPoint]
  · simp only [screenLength,screenSq,upperPoint,unitPoint,sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_add]
    have he : (-1/s)/2-(1/s)/2= -(1/s) := by ring
    rw [he,Real.sqrt_sq_eq_abs,abs_neg,abs_of_nonneg (by positivity)]


/-- Exact equatorial 120-degree rotation in the horizontal coordinate plane. -/
noncomputable def rotX (s x y : ℝ) : ℝ := -x/2-s*y/2
noncomputable def rotY (s x y : ℝ) : ℝ := s*x/2-y/2

theorem rotation_radSq (s x y t : ℝ) (hs : s^2=3) :
    radSq (rotX s x y) (rotY s x y) t=radSq x y t := by
  unfold rotX rotY radSq
  linear_combination ((x^2+y^2)/4)*hs

/-- The actual Lorentz lift of the equatorial rotation. -/
noncomputable def rotation (s : ℝ) (p : V) : V :=
  (p.1,p.2.1,rotX s p.2.2.1 p.2.2.2,rotY s p.2.2.1 p.2.2.2)

theorem rotation_isometry (s : ℝ) (hs : s^2=3) (p q : V) :
    lorentz (rotation s p) (rotation s q)=lorentz p q := by
  simp only [rotation,lorentz,rotX,rotY]
  linear_combination ((p.2.2.1*q.2.2.1+p.2.2.2*q.2.2.2)/2)*hs

theorem rotation_upperPoint (s x y t : ℝ) (hs : s^2=3) (ht : 0<t) :
    rotation s (upperPoint t x y)=upperPoint t (rotX s x y) (rotY s x y) := by
  apply Prod.ext
  · simp only [rotation,upperPoint,unitPoint,rotX,rotY]
    field_simp [ht.ne']
    linear_combination -((x^2+y^2))*hs
  · apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp only [rotation,upperPoint,unitPoint,rotX,rotY] <;>
        field_simp [ht.ne']

/-- All nine faces are permuted exactly by the genuine rotation, so the
other two equatorial midpoint cusp sections are not separate assumptions. -/
theorem rotation_cell (s x y t : ℝ) (hs : s^2=3) :
    cell s (rotX s x y) (rotY s x y) t ↔ cell s x y t := by
  have hR := rotation_radSq s x y t hs
  have h₁ : rotX s x y-s*rotY s x y= -2*x := by
    unfold rotX rotY; linear_combination -(x/2)*hs
  have h₂ : rotX s x y+s*rotY s x y=x-s*y := by
    unfold rotX rotY; linear_combination (x/2)*hs
  have h₃ : -2*rotX s x y=x+s*y := by unfold rotX; ring
  have hT : radSq (rotX s x y-1/2) (rotY s x y) t =
      radSq x y t-rotX s x y+1/4 := by
    have he : radSq (rotX s x y-1/2) (rotY s x y) t =
        radSq (rotX s x y) (rotY s x y) t-rotX s x y+1/4 := by
      unfold radSq; ring
    rw [he,hR]
  have hT' : radSq (x-1/2) y t=radSq x y t-x+1/4 := by unfold radSq; ring
  unfold cell upperFaces lowerFaces truncationFaces
  rw [hR,hT,hT']
  constructor <;> rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩ <;>
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;>
    linarith only [a,b,c,d,e,f,g,h,i,h₁,h₂,h₃]

/-- Rotation takes the literal midpoint ball at (1/2,0) to the next
finite cusp ball at (-1/4,s/4), with the unchanged diameter. -/
theorem rotation_midpointBall (s x y t : ℝ) (hs : s^2=3) :
    midpointBall x y t ↔
      radSq (rotX s x y+1/4) (rotY s x y-s/4) t≤t/2 := by
  have hX : rotX s x y+1/4=rotX s (x-1/2) y := by unfold rotX; ring
  have hY : rotY s x y-s/4=rotY s (x-1/2) y := by unfold rotY; ring
  rw [hX,hY,rotation_radSq _ _ _ _ hs]
  rfl

theorem rotation_three (s : ℝ) (hs : s^2=3) (p : V) :
    rotation s (rotation s (rotation s p))=p := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp only [rotation,rotX,rotY]
      · linear_combination (3*p.2.2.1/8+s*p.2.2.2/8)*hs
      · linear_combination (3*p.2.2.2/8-s*p.2.2.1/8)*hs


/-- Reflection in the radius-1/2 sphere, swapping the two original apices.
This is a genuine split-Lorentz isometry. -/
noncomputable def apexSwap (p : V) : V := scale (1/4) (inversion p)

theorem apexSwap_isometry (p q : V) :
    lorentz (apexSwap p) (apexSwap q)=lorentz p q := by
  simp only [apexSwap,scale,inversion,lorentz]
  ring

theorem apexSwap_involutive : Function.Involutive apexSwap := by
  intro p
  apply Prod.ext
  · simp only [apexSwap,scale,inversion]; ring
  · apply Prod.ext
    · simp only [apexSwap,scale,inversion]; ring
    · rfl

theorem apexSwap_infinite_depth (p : V) :
    depth (apexSwap p) ePlus=4*depth p (boundaryRay 0 0) := by
  simp only [apexSwap,scale,inversion,depth,ePlus,boundaryRay,lorentz]
  ring

theorem apexSwap_zero_depth (p : V) :
    depth (apexSwap p) (boundaryRay 0 0)=depth p ePlus/4 := by
  simp only [apexSwap,scale,inversion,depth,ePlus,boundaryRay,lorentz]
  ring

/-- The infinity cutoff 1/2 is exactly exchanged with the zero-apex cutoff
1/8, and all three literal midpoint rays are fixed by the same isometry. -/
theorem apexSwap_cusp_choices (p : V) (x y : ℝ) (hr : x^2+y^2=1/4) :
    (depth (apexSwap p) ePlus≤1/2 ↔ depth p (boundaryRay 0 0)≤1/8) ∧
    (depth (apexSwap p) (boundaryRay 0 0)≤1/8 ↔ depth p ePlus≤1/2) ∧
    depth (apexSwap p) (boundaryRay x y)=depth p (boundaryRay x y) := by
  refine ⟨?_,?_,?_⟩
  · rw [apexSwap_infinite_depth]; constructor <;> intro h <;> linarith
  · rw [apexSwap_zero_depth]; constructor <;> intro h <;> linarith
  · have hfix : apexSwap (boundaryRay x y)=boundaryRay x y := by
      simp [apexSwap,scale,inversion,boundaryRay,hr]
    have h := apexSwap_isometry p (boundaryRay x y)
    unfold depth
    rw [hfix] at h
    linarith only [h]

/-- The apex-swapping Lorentz isometry is the literal radius-1/2 inversion
on upper-half-space coordinates. -/
theorem apexSwap_upperPoint (x y t : ℝ) (ht : 0<t) :
    apexSwap (upperPoint t x y)=upperPoint
      (t/(4*radSq x y t)) (x/(4*radSq x y t)) (y/(4*radSq x y t)) := by
  have hR := radSq_pos x y t ht
  unfold apexSwap
  rw [inversion_upperPoint x y t ht]
  apply Prod.ext
  · simp only [scale,upperPoint,unitPoint]
    field_simp [ht.ne',hR.ne']
  · apply Prod.ext
    · simp only [scale,upperPoint,unitPoint]
      field_simp [ht.ne',hR.ne']
    · apply Prod.ext <;> simp only [scale,upperPoint,unitPoint] <;>
        field_simp [ht.ne',hR.ne']

/-- All six lateral and three truncation halfspaces are preserved by the
actual apex swap. The lateral triples exchange and truncation faces stay fixed. -/
theorem apexSwap_cell (s x y t : ℝ) (ht : 0<t) :
    let R := radSq x y t
    cell s (x/(4*R)) (y/(4*R)) (t/(4*R)) ↔ cell s x y t := by
  let R := radSq x y t
  have hR : 0<R := radSq_pos x y t ht
  have hD : 0<4*R := by positivity
  let X := x/(4*R)
  let Y := y/(4*R)
  let T := t/(4*R)
  have hT : 0<T := div_pos ht hD
  have hRad : radSq X Y T=1/(16*R) := by
    dsimp [X,Y,T]
    have he : radSq (x/(4*R)) (y/(4*R)) (t/(4*R)) = R/(16*R^2) := by
      unfold radSq
      dsimp [R] at *
      field_simp [hR.ne']
      unfold radSq
      ring
    rw [he]; field_simp [hR.ne']
  have hX : X/(4*radSq X Y T)=x := by rw [hRad]; dsimp [X]; field_simp [hR.ne']; norm_num
  have hY : Y/(4*radSq X Y T)=y := by rw [hRad]; dsimp [Y]; field_simp [hR.ne']; norm_num
  have hF₀ : radSq X Y T+2*X+1/4=(radSq x y t+2*x+1/4)/(4*R) := by
    rw [hRad]; change 1/(16*R)+2*(x/(4*R))+1/4=(R+2*x+1/4)/(4*R)
    field_simp [hR.ne']; ring
  have hshift : radSq (X-1/2) Y T=radSq X Y T-X+1/4 := by unfold radSq; ring
  have hshift' : radSq (x-1/2) y t=radSq x y t-x+1/4 := by unfold radSq; ring
  have hF₁ : radSq (X-1/2) Y T-s*Y=(radSq (x-1/2) y t-s*y)/(4*R) := by
    rw [hshift,hshift',hRad]; change 1/(16*R)-x/(4*R)+1/4-s*(y/(4*R))=(R-x+1/4-s*y)/(4*R)
    field_simp [hR.ne']; ring
  have hF₂ : radSq (X-1/2) Y T+s*Y=(radSq (x-1/2) y t+s*y)/(4*R) := by
    rw [hshift,hshift',hRad]; change 1/(16*R)-x/(4*R)+1/4+s*(y/(4*R))=(R-x+1/4+s*y)/(4*R)
    field_simp [hR.ne']; ring
  have hnonneg (q : ℝ) : 0≤q/(4*R) ↔ 0≤q := by
    constructor
    · intro h; by_contra! hn
      exact (not_lt_of_ge h) (div_neg_of_neg_of_pos hn hD)
    · exact fun h => div_nonneg h hD.le
  change cell s X Y T ↔ cell s x y t
  unfold cell
  rw [←lowerFaces_inverted_upper s x y t ht,lowerFaces_inverted_upper s X Y T hT,hX,hY]
  unfold truncationFaces
  rw [hF₀,hF₁,hF₂,hnonneg,hnonneg,hnonneg]
  tauto


/-- The marked equatorial reversal is the actual transverse reflection. -/
theorem equator_reflection_upperPoint (x y t : ℝ) (ht : 0<t) :
    parabolic 0 (-1) (upperPoint t x y)=upperPoint t x (-y) := by
  unfold upperPoint
  rw [parabolic_unitPoint _ _ _ _ _ (inv_pos.mpr ht) (Or.inr rfl)]
  congr 1
  · ring
  · ring

theorem equator_reflection_cell (s x y t : ℝ) :
    cell s x (-y) t ↔ cell s x y t := by
  have hR : radSq x (-y) t=radSq x y t := by unfold radSq; ring
  have hR' : radSq (x-1/2) (-y) t=radSq (x-1/2) y t := by unfold radSq; ring
  unfold cell upperFaces lowerFaces truncationFaces
  rw [hR,hR']
  constructor <;> rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩⟩ <;>
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;>
    linarith only [a,b,c,d,e,f,g,h,i]


/-- The rotation acts exactly on finite ideal rays and preserves their
cutoffs by the actual Lorentz pairing. -/
theorem rotation_boundaryRay (s x y : ℝ) (hs : s^2=3) :
    rotation s (boundaryRay x y)=boundaryRay (rotX s x y) (rotY s x y) := by
  have h := rotation_radSq s x y 0 hs
  norm_num [radSq] at h
  simp only [rotation,boundaryRay,Prod.mk.injEq]
  exact ⟨h.symm,trivial⟩

theorem rotation_depth (s : ℝ) (hs : s^2=3) (p : V) (x y : ℝ) :
    depth (rotation s p) (boundaryRay (rotX s x y) (rotY s x y)) =
      depth p (boundaryRay x y) := by
  rw [←rotation_boundaryRay s x y hs]
  unfold depth
  rw [rotation_isometry s hs]

/-- All three designated midpoint balls transform cyclically under the
same Lorentz lift with their exact algebraic coordinates. -/
theorem rotation_three_cusp_choices (s : ℝ) (hs : s^2=3) (p : V) :
    depth (rotation s p) (boundaryRay (-1/4) (s/4))=
      depth p (boundaryRay (1/2) 0) ∧
    depth (rotation s p) (boundaryRay (-1/4) (-s/4))=
      depth p (boundaryRay (-1/4) (s/4)) ∧
    depth (rotation s p) (boundaryRay (1/2) 0)=
      depth p (boundaryRay (-1/4) (-s/4)) := by
  have hx₀ : rotX s (1/2) 0= -1/4 := by unfold rotX; ring
  have hy₀ : rotY s (1/2) 0=s/4 := by unfold rotY; ring
  have hx₁ : rotX s (-1/4) (s/4)= -1/4 := by unfold rotX; nlinarith only [hs]
  have hy₁ : rotY s (-1/4) (s/4)= -s/4 := by unfold rotY; ring
  have hx₂ : rotX s (-1/4) (-s/4)=1/2 := by unfold rotX; nlinarith only [hs]
  have hy₂ : rotY s (-1/4) (-s/4)=0 := by unfold rotY; ring
  have h₀ := rotation_depth s hs p (1/2) 0
  have h₁ := rotation_depth s hs p (-1/4) (s/4)
  have h₂ := rotation_depth s hs p (-1/4) (-s/4)
  rw [hx₀,hy₀] at h₀
  rw [hx₁,hy₁] at h₁
  rw [hx₂,hy₂] at h₂
  exact ⟨h₀,h₁,h₂⟩

#print axioms rotation_three_cusp_choices

#print axioms equator_reflection_upperPoint
#print axioms equator_reflection_cell

#print axioms apexSwap_isometry
#print axioms apexSwap_cusp_choices
#print axioms apexSwap_upperPoint
#print axioms apexSwap_cell

#print axioms rotation_isometry
#print axioms rotation_cell
#print axioms rotation_midpointBall
#print axioms rotation_three

#print axioms radial_inversion_identity
#print axioms midpoint_prism_surjective
#print axioms midpoint_rectangle_side_lengths

#print axioms inversion_upperPoint
#print axioms midpointChart_upperPoint
#print axioms lowerFaces_inverted_upper
#print axioms truncationFaces_hemispheres
#print axioms nonincident_strict
#print axioms midpoint_cusp_prism
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.BongleCuspRectangle
