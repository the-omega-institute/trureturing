/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/HoroballPacking
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/HoroballPacking
   mirror-E: none(waiver:unbounded-exact-lorentz-proof)
   anchors: []
   utility: none
   digest: Sharp overlap criterion for arbitrary finite horoballs on the actual Lorentz unit sheet. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.IdealAxialHolonomy

set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.HoroballPacking
open IdealAxialHolonomy

/-- Positive hyperbolic unit sheet in the existing split Lorentz coordinates. -/
def futureUnit (p : V) : Prop := 0 < p.2.1 ∧ lorentz p p = -2

/-- Finite ideal ray above the horizontal boundary point. -/
def boundaryRay (x y : ℝ) : V := (x^2+y^2,1,x,y)

/-- Unnormalized horoball depth in the existing Lorentz form. -/
def depth (p r : V) : ℝ := -lorentz p r

def sepSq (x y z w : ℝ) : ℝ := (x-z)^2+(y-w)^2

noncomputable def unitPoint (b u v : ℝ) : V := ((1+u^2+v^2)/b,b,u,v)

theorem unitPoint_futureUnit (b u v : ℝ) (hb : 0 < b) :
    futureUnit (unitPoint b u v) := by
  refine ⟨hb, ?_⟩
  simp only [unitPoint,lorentz]
  field_simp [hb.ne']
  ring

theorem boundaryRay_null (x y : ℝ) : lorentz (boundaryRay x y) (boundaryRay x y) = 0 := by
  simp only [boundaryRay,lorentz]
  ring

theorem finite_depth_identity (p : V) (hp : futureUnit p) (x y : ℝ) :
    p.2.1 * depth p (boundaryRay x y) =
      1+(p.2.2.1-p.2.1*x)^2+(p.2.2.2-p.2.1*y)^2 := by
  obtain ⟨_, h⟩ := hp
  simp only [lorentz, depth, boundaryRay] at *
  linear_combination -h/2

theorem finite_depth_pos (p : V) (hp : futureUnit p) (x y : ℝ) :
    0 < depth p (boundaryRay x y) := by
  have h := finite_depth_identity p hp x y
  by_contra! hn
  have hh := mul_nonpos_of_nonneg_of_nonpos hp.1.le hn
  nlinarith only [h,hh,sq_nonneg (p.2.2.1-p.2.1*x),sq_nonneg (p.2.2.2-p.2.1*y)]

/-- Exact sum-of-squares obstruction: two finite horoball depths have product
at least the squared separation of their ideal centers. This uses the actual
Lorentz form, not an assumed Euclidean packing criterion. -/
theorem finite_depth_product (p : V) (hp : futureUnit p) (x y z w : ℝ) :
    sepSq x y z w ≤ depth p (boundaryRay x y) * depth p (boundaryRay z w) := by
  have h₁ := finite_depth_identity p hp x y
  have h₂ := finite_depth_identity p hp z w
  let a := p.2.2.1-p.2.1*x
  let c := p.2.2.1-p.2.1*z
  let b := p.2.2.2-p.2.1*y
  let d := p.2.2.2-p.2.1*w
  change p.2.1 * depth p (boundaryRay x y) = 1+a^2+b^2 at h₁
  change p.2.1 * depth p (boundaryRay z w) = 1+c^2+d^2 at h₂
  have hid : (1+a^2+b^2)*(1+c^2+d^2)-p.2.1^2*sepSq x y z w =
      (1+a*c+b*d)^2+(a*d-b*c)^2 := by
    dsimp [a,b,c,d,sepSq]
    ring
  have h := calc
    p.2.1^2 * (depth p (boundaryRay x y)*depth p (boundaryRay z w) - sepSq x y z w)
      = (1+a^2+b^2)*(1+c^2+d^2)-p.2.1^2*sepSq x y z w := by
        rw [← h₁,← h₂]
        ring
    _ = (1+a*c+b*d)^2+(a*d-b*c)^2 := hid
  have hnonneg : 0 ≤ p.2.1^2 *
      (depth p (boundaryRay x y)*depth p (boundaryRay z w)-sepSq x y z w) := by
    rw [h]; positivity
  have hpos : 0 < p.2.1^2 := pow_pos hp.1 _
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hpos).mp hnonneg)

theorem infinite_depth_product (p : V) (hp : futureUnit p) (x y : ℝ) :
    1 ≤ depth p ePlus * depth p (boundaryRay x y) := by
  have he : depth p ePlus = p.2.1 := by simp [depth,ePlus,lorentz]
  rw [he,finite_depth_identity p hp]
  nlinarith only [sq_nonneg (p.2.2.1-p.2.1*x),sq_nonneg (p.2.2.2-p.2.1*y)]

/-- Every pair of positive tangent thresholds is attained by an explicit
future-unit point, even if the two horoballs have very different sizes. -/
theorem finite_tangent_exists (x y z w A C : ℝ) (hA : 0 < A) (hC : 0 < C)
    (ht : sepSq x y z w = A*C) :
    ∃ p : V, futureUnit p ∧ depth p (boundaryRay x y) = A ∧
      depth p (boundaryRay z w) = C := by
  let b := 1/A+1/C
  have hb : 0 < b := by dsimp [b]; positivity
  let p := unitPoint b (x/A+z/C) (y/A+w/C)
  have hp : futureUnit p := unitPoint_futureUnit _ _ _ hb
  refine ⟨p,hp,?_,?_⟩
  · have hi := finite_depth_identity p hp x y
    have h₁ : p.2.2.1-p.2.1*x=(z-x)/C := by dsimp [p,unitPoint,b]; ring
    have h₂ : p.2.2.2-p.2.1*y=(w-y)/C := by dsimp [p,unitPoint,b]; ring
    rw [h₁,h₂] at hi
    have hsep : (z-x)^2+(w-y)^2=A*C := by
      unfold sepSq at ht
      linear_combination ht
    have hh : 1+((z-x)/C)^2+((w-y)/C)^2=b*A := by
      dsimp [b]
      field_simp [hA.ne',hC.ne']
      nlinarith only [hsep]
    change b * depth p (boundaryRay x y) = _ at hi
    rw [hh] at hi
    exact mul_left_cancel₀ hb.ne' hi
  · have hi := finite_depth_identity p hp z w
    have h₁ : p.2.2.1-p.2.1*z=(x-z)/A := by dsimp [p,unitPoint,b]; ring
    have h₂ : p.2.2.2-p.2.1*w=(y-w)/A := by dsimp [p,unitPoint,b]; ring
    rw [h₁,h₂] at hi
    have hh : 1+((x-z)/A)^2+((y-w)/A)^2=b*C := by
      dsimp [b]
      unfold sepSq at ht
      field_simp [hA.ne',hC.ne']
      nlinarith only [ht]
    change b * depth p (boundaryRay z w) = _ at hi
    rw [hh] at hi
    exact mul_left_cancel₀ hb.ne' hi

/-- Sharp criterion for intersection of two open finite horoballs with
distinct boundary centers. No geometric separation is assumed as a field. -/
theorem finite_overlap_iff (x y z w A C : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hsep : 0 < sepSq x y z w) :
    (∃ p : V, futureUnit p ∧ depth p (boundaryRay x y) < A ∧
      depth p (boundaryRay z w) < C) ↔ sepSq x y z w < A*C := by
  constructor
  · rintro ⟨p,hp,hx,hz⟩
    exact (finite_depth_product p hp x y z w).trans_lt
      (mul_lt_mul hx hz.le (finite_depth_pos p hp z w) hA.le)
  · intro h
    let a := (A+sepSq x y z w/C)/2
    have hbase : sepSq x y z w/C < A := (div_lt_iff₀ hC).mpr (by simpa [mul_comm] using h)
    have ha : 0 < a := by dsimp [a]; positivity
    have haA : a < A := by dsimp [a]; linarith
    have hsa : sepSq x y z w/C < a := by dsimp [a]; linarith
    have hc : 0 < sepSq x y z w/a := div_pos hsep ha
    have hcC : sepSq x y z w/a < C := (div_lt_iff₀ ha).mpr
      (by simpa [mul_comm] using (div_lt_iff₀ hC).mp hsa)
    have ht : sepSq x y z w = a*(sepSq x y z w/a) := by field_simp
    obtain ⟨p,hp,hx,hz⟩ := finite_tangent_exists x y z w a (sepSq x y z w/a) ha hc ht
    exact ⟨p,hp,hx.trans_lt haA,hz.trans_lt hcC⟩



/-- Exact upper-half-space coordinate map into the positive split Lorentz
sheet; t is Euclidean height, x,y are horizontal coordinates. -/
noncomputable def upperPoint (t x y : ℝ) : V := unitPoint t⁻¹ (x/t) (y/t)

theorem upperPoint_futureUnit (t x y : ℝ) (ht : 0 < t) :
    futureUnit (upperPoint t x y) :=
  unitPoint_futureUnit _ _ _ (inv_pos.mpr ht)

theorem upperPoint_finite_depth (t x y z w : ℝ) (ht : 0 < t) :
    depth (upperPoint t x y) (boundaryRay z w) =
      (t^2 + (x-z)^2+(y-w)^2)/t := by
  have hi := finite_depth_identity (upperPoint t x y)
    (upperPoint_futureUnit t x y ht) z w
  change t⁻¹ * depth (upperPoint t x y) (boundaryRay z w) =
    1+(x/t-t⁻¹*z)^2+(y/t-t⁻¹*w)^2 at hi
  have h : (1+(x/t-t⁻¹*z)^2+(y/t-t⁻¹*w)^2)*t =
      (t^2+(x-z)^2+(y-w)^2)/t := by
    field_simp [ht.ne']
  rw [← h,← hi]
  field_simp [ht.ne']

theorem upperPoint_infinite_depth (t x y : ℝ) :
    depth (upperPoint t x y) ePlus = t⁻¹ := by simp [upperPoint,unitPoint,depth,ePlus,lorentz]

/-- Diameter is exactly the Lorentz cutoff, not an additional normalizing
assumption. This establishes the Euclidean horoball used in B∞. -/
theorem upperPoint_finite_ball_iff (t x y z w C : ℝ) (ht : 0 < t) :
    depth (upperPoint t x y) (boundaryRay z w) ≤ C ↔
      (x-z)^2+(y-w)^2+(t-C/2)^2 ≤ (C/2)^2 := by
  rw [upperPoint_finite_depth t x y z w ht,div_le_iff₀ ht]
  constructor <;> intro h <;> nlinarith only [h]

theorem upperPoint_infinite_ball_iff (t x y H : ℝ) (ht : 0 < t) (hH : 0 < H) :
    depth (upperPoint t x y) ePlus ≤ H⁻¹ ↔ H ≤ t := by
  rw [upperPoint_infinite_depth]
  exact inv_le_inv₀ ht hH

#print axioms upperPoint_finite_ball_iff
#print axioms upperPoint_infinite_ball_iff

/-- Sharp finite/infinity horoball overlap criterion. -/
theorem infinite_overlap_iff (x y A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    (∃ p : V, futureUnit p ∧ depth p ePlus < A ∧
      depth p (boundaryRay x y) < C) ↔ 1 < A*C := by
  constructor
  · rintro ⟨p,hp,hi,hf⟩
    exact (infinite_depth_product p hp x y).trans_lt
      (mul_lt_mul hi hf.le (finite_depth_pos p hp x y) hA.le)
  · intro h
    let b := (A+1/C)/2
    have hbase : 1/C < A := (div_lt_iff₀ hC).mpr h
    have hb : 0 < b := by dsimp [b]; positivity
    have hbA : b < A := by dsimp [b]; linarith
    have hbC : 1/C < b := by dsimp [b]; linarith
    let p := unitPoint b (b*x) (b*y)
    have hp : futureUnit p := unitPoint_futureUnit _ _ _ hb
    refine ⟨p,hp,?_,?_⟩
    · simpa [p,unitPoint,depth,ePlus,lorentz] using hbA
    · have hi := finite_depth_identity p hp x y
      have hi' : b*depth p (boundaryRay x y)=1 := by
        simpa [p,unitPoint] using hi
      have hm : 1 < b*C := by
        simpa [mul_comm] using (div_lt_iff₀ hC).mp hbC
      by_contra! hcontra
      have hle := mul_le_mul_of_nonneg_left hcontra hb.le
      linarith only [hi',hm,hle]

/-- Strict separation eliminates even boundary contact. -/
theorem finite_closed_disjoint (p : V) (hp : futureUnit p)
    (x y z w A C : ℝ) (hA : 0 ≤ A)
    (hs : A*C < sepSq x y z w)
    (hx : depth p (boundaryRay x y) ≤ A) :
    ¬depth p (boundaryRay z w) ≤ C := by
  intro hz
  exact (not_lt_of_ge ((finite_depth_product p hp x y z w).trans
    (mul_le_mul hx hz (finite_depth_pos p hp z w).le hA))) hs

theorem infinite_closed_disjoint (p : V) (hp : futureUnit p)
    (x y A C : ℝ) (hA : 0 ≤ A) (hs : A*C < 1)
    (hi : depth p ePlus ≤ A) :
    ¬depth p (boundaryRay x y) ≤ C := by
  intro hf
  exact (not_lt_of_ge ((infinite_depth_product p hp x y).trans
    (mul_le_mul hi hf (finite_depth_pos p hp x y).le hA))) hs

/-- The exact B∞ cusp panel: four finite ideal vertices with cutoff depths
1/8 at zero and 1/2 at the three equilateral midpoints. The fifth cusp at
infinity has cutoff depth 1/2 (upper-half-space height 2). No two closed
horoballs meet on the actual positive Lorentz unit sheet. The parameter s²=3
avoids approximating the exact equilateral coordinate. -/
theorem bongle_cell_horoballs (p : V) (hp : futureUnit p)
    (s : ℝ) (hs : s^2=3) :
    let O := depth p (boundaryRay 0 0) ≤ 1/8
    let U := depth p (boundaryRay (1/2) 0) ≤ 1/2
    let L := depth p (boundaryRay (-1/4) (s/4)) ≤ 1/2
    let R := depth p (boundaryRay (-1/4) (-s/4)) ≤ 1/2
    let I := depth p ePlus ≤ 1/2
    (O → ¬U ∧ ¬L ∧ ¬R) ∧ (U → ¬L ∧ ¬R) ∧ (L → ¬R) ∧
    (I → ¬O ∧ ¬U ∧ ¬L ∧ ¬R) := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    refine ⟨finite_closed_disjoint p hp 0 0 (1/2) 0 (1/8) (1/2)
      (by norm_num) (by norm_num [sepSq]) h, ?_, ?_⟩
    · apply finite_closed_disjoint p hp 0 0 (-1/4) (s/4) (1/8) (1/2)
        (by norm_num) _ h
      dsimp [sepSq]; nlinarith only [hs]
    · apply finite_closed_disjoint p hp 0 0 (-1/4) (-s/4) (1/8) (1/2)
        (by norm_num) _ h
      dsimp [sepSq]; nlinarith only [hs]
  · intro h
    constructor
    · apply finite_closed_disjoint p hp (1/2) 0 (-1/4) (s/4) (1/2) (1/2)
        (by norm_num) _ h
      dsimp [sepSq]; nlinarith only [hs]
    · apply finite_closed_disjoint p hp (1/2) 0 (-1/4) (-s/4) (1/2) (1/2)
        (by norm_num) _ h
      dsimp [sepSq]; nlinarith only [hs]
  · intro h
    apply finite_closed_disjoint p hp (-1/4) (s/4) (-1/4) (-s/4) (1/2) (1/2)
      (by norm_num) _ h
    dsimp [sepSq]; nlinarith only [hs]
  · intro h
    exact ⟨infinite_closed_disjoint p hp 0 0 (1/2) (1/8) (by norm_num) (by norm_num) h,
      infinite_closed_disjoint p hp (1/2) 0 (1/2) (1/2) (by norm_num) (by norm_num) h,
      infinite_closed_disjoint p hp (-1/4) (s/4) (1/2) (1/2) (by norm_num) (by norm_num) h,
      infinite_closed_disjoint p hp (-1/4) (-s/4) (1/2) (1/2) (by norm_num) (by norm_num) h⟩

#print axioms infinite_overlap_iff
#print axioms finite_closed_disjoint
#print axioms infinite_closed_disjoint
#print axioms bongle_cell_horoballs

#print axioms finite_depth_product
#print axioms infinite_depth_product
#print axioms finite_tangent_exists
#print axioms finite_overlap_iff
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.HoroballPacking
