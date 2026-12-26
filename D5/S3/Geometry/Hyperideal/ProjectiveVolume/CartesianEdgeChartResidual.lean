/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CartesianEdgeChartResidual
   mirror-E: none(waiver:actual-hyperideal-cartesian-chart)
   anchors: []
   utility: none
   digest: Exact Cartesian axial chart inverse, metric determinant and cap-slab pullback. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeChartResidual
open CartesianEdgeVolume Real
noncomputable section

theorem actual_velocity_pairing (z x y dz dx dy ez ex ey : ℝ) :
    lorentz (velocity z x y dz dx dy) (velocity z x y ez ex ey) =
      scale x y ^ 2 * dz*ez + dx*ex+dy*ey -
        ((x*dx+y*dy)/scale x y)*((x*ex+y*ey)/scale x y) := by
  dsimp only [lorentz, velocity]
  linear_combination
    ((scale x y)^2*dz*ez-((x*dx+y*dy)/scale x y)*((x*ex+y*ey)/scale x y)) *
      cosh_sq_sub_sinh_sq z

/-- Gram determinant from the true tangent columns, in axis/normal/normal order.
The axial-normal entries vanish. No zero Jacobian occurs at the axis. -/
theorem actual_gram_det_one (z x y : ℝ) :
    let u := velocity z x y 1 0 0
    let v := velocity z x y 0 1 0
    let w := velocity z x y 0 0 1
    lorentz u v = 0 ∧ lorentz u w = 0 ∧
    lorentz u u * (lorentz v v * lorentz w w - lorentz v w ^ 2) = 1 := by
  simp only [actual_velocity_pairing]
  norm_num
  have hpos : 0 < scale x y := by unfold scale; positivity
  have ha := hpos.ne'
  have hsq : scale x y ^ 2 = 1+x^2+y^2 := by
    unfold scale
    exact Real.sq_sqrt (by positivity)
  calc
    _ = scale x y ^ 2 - x^2-y^2 := by field_simp; ring
    _ = 1 := by linarith [hsq]

def polar (b : ℝ) : LorentzPoint := ⟨sinh b, cosh b,0,0⟩

/-- Right polar planes are ordinary axial coordinate planes with no angular
or radial dependence. The reversed inward normal gives the upper endpoint. -/
theorem actual_polar_pairing (z x y b : ℝ) :
    lorentz (point z x y) (polar b) = scale x y * sinh (z-b) := by
  simp only [lorentz,point,polar,sinh_sub]
  ring

theorem actual_sheet_inverse (p : LorentzPoint) (ht : 0 < p.t)
    (hp : lorentz p p = -1) :
    point (Real.log ((p.t+p.s)/scale p.x p.y)) p.x p.y = p := by
  let a := scale p.x p.y
  let u := (p.t+p.s)/a
  have ha : 0 < a := by
    unfold a scale
    positivity
  have hq : p.t^2-p.s^2 = a^2 := by
    unfold lorentz at hp
    have h : scale p.x p.y ^ 2 = 1+p.x^2+p.y^2 := by
      unfold scale
      exact Real.sq_sqrt (by positivity)
    dsimp [a]
    nlinarith only [hp,h]
  have hsum : 0 < p.t+p.s := by
    by_contra! hn
    have hm : 0 ≤ (-(p.t+p.s))*(p.t-p.s) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hm,hq,sq_pos_of_pos ha]
  have hu : 0 < u := div_pos hsum ha
  have hey : exp (log u) = u := exp_log hu
  have heyn : exp (-log u) = (p.t-p.s)/a := by
    rw [Real.exp_neg, hey]
    dsimp [u]
    field_simp
    nlinarith only [hq]
  cases p with
  | mk t s x y =>
    change LorentzPoint.mk (a*cosh (log u)) (a*sinh (log u)) x y = _
    congr 1
    · rw [Real.cosh_eq, hey, heyn]
      dsimp [u]; field_simp; ring
    · rw [Real.sinh_eq, hey, heyn]
      dsimp [u]; field_simp; ring

/-- The inverse reads the literal axial coordinate even at zero radius. -/
theorem actual_axis_readout (z x y : ℝ) :
    Real.log (((point z x y).t+(point z x y).s)/scale x y) = z := by
  have hpos : 0 < scale x y := by unfold scale; positivity
  have ha := hpos.ne'
  change Real.log ((scale x y*cosh z+scale x y*sinh z)/scale x y) = z
  have he : cosh z+sinh z=exp z := by rw [Real.cosh_eq,Real.sinh_eq]; ring
  have h : (scale x y*cosh z+scale x y*sinh z)/scale x y=exp z := by
    rw [← he]; field_simp
  rw [h, Real.log_exp]

/-- Literal rotation of the physical normal slice commutes with development;
no axial-dependent Jacobian adjustment is needed on a matched seam. -/
private theorem normal_rotation_point (z x y c s : ℝ) (h : c^2+s^2=1) :
    point z (c*x-s*y) (s*x+c*y) =
      ⟨(point z x y).t, (point z x y).s, c*x-s*y, s*x+c*y⟩ := by
  have he : 1+(c*x-s*y)^2+(s*x+c*y)^2 = 1+x^2+y^2 := by
    linear_combination (x^2+y^2)*h
  have ha : scale (c*x-s*y) (s*x+c*y) = scale x y := by
    simp only [scale,he]
  simp only [point,ha]

/-- The actual Cartesian map parametrizes the full future sheet bijectively;
the inverse is defined at the axis and all normal radii. -/
noncomputable def futureSheetEquiv :
    (ℝ × ℝ × ℝ) ≃ {p : LorentzPoint // 0 < p.t ∧ lorentz p p = -1} where
  toFun z := ⟨point z.1 z.2.1 z.2.2, point_future_unit _ _ _⟩
  invFun p := (Real.log ((p.val.t+p.val.s)/scale p.val.x p.val.y),p.val.x,p.val.y)
  left_inv := by
    rintro ⟨z,x,y⟩
    change (Real.log (((point z x y).t+(point z x y).s)/scale x y),x,y) = (z,x,y)
    rw [actual_axis_readout]
  right_inv p := Subtype.ext (actual_sheet_inverse p.val p.property.1 p.property.2)

/-- The exact developed axial slab is the inverse image of the two oriented
polar cuts: the normal coordinates are unrestricted, including the axis. -/
theorem cap_slab_pullback (z x y lo hi : ℝ) :
    (0 ≤ lorentz (point z x y) (polar lo) ∧
      lorentz (point z x y) (polar hi) ≤ 0) ↔ lo ≤ z ∧ z ≤ hi := by
  have hpos : 0 < scale x y := by unfold scale; positivity
  have hs (t : ℝ) : 0 ≤ Real.sinh t ↔ 0 ≤ t := by
    rw [Real.sinh_eq, div_nonneg_iff]
    norm_num [sub_nonneg, Real.exp_le_exp]
  have ht (t : ℝ) : Real.sinh t ≤ 0 ↔ t ≤ 0 := by
    rw [← neg_nonneg, ← Real.sinh_neg, hs, neg_nonneg]
  rw [actual_polar_pairing, actual_polar_pairing]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨sub_nonneg.mp ((hs _).mp
      ((mul_nonneg_iff_of_pos_left hpos).mp h₁)),
      sub_nonpos.mp ((ht _).mp
        (nonpos_of_mul_nonpos_right h₂ hpos))⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨mul_nonneg hpos.le ((hs _).mpr (sub_nonneg.mpr h₁)),
      mul_nonpos_of_nonneg_of_nonpos hpos.le ((ht _).mpr (sub_nonpos.mpr h₂))⟩

/-- The closed axial slab, including its axis, is a genuine global
restriction of the full sheet chart. -/
def RawAxialSlab (lo hi : ℝ) := {z : ℝ × ℝ × ℝ // lo≤z.1 ∧ z.1≤hi}

def PhysicalAxialSlab (lo hi : ℝ) := {p : LorentzPoint //
  0<p.t ∧ lorentz p p = -1 ∧ 0≤lorentz p (polar lo) ∧ lorentz p (polar hi)≤0}

noncomputable def axialSlabEquiv (lo hi : ℝ) :
    RawAxialSlab lo hi ≃ PhysicalAxialSlab lo hi where
  toFun z := ⟨point z.val.1 z.val.2.1 z.val.2.2,
    (futureSheetEquiv z.val).property.1,(futureSheetEquiv z.val).property.2,
    (cap_slab_pullback _ _ _ _ _).mpr z.property⟩
  invFun p := by
    let pu : {r : LorentzPoint // 0<r.t ∧ lorentz r r = -1} := ⟨p.val,p.property.1,p.property.2.1⟩
    let z := futureSheetEquiv.symm pu
    have he : point z.1 z.2.1 z.2.2 = p.val :=
      congrArg Subtype.val (futureSheetEquiv.apply_symm_apply pu)
    exact ⟨z,(cap_slab_pullback _ _ _ _ _).mp (by rw [he]; exact p.property.2.2)⟩
  left_inv z := by
    apply Subtype.ext
    exact futureSheetEquiv.symm_apply_apply z.val
  right_inv p := by
    apply Subtype.ext
    let pu : {r : LorentzPoint // 0<r.t ∧ lorentz r r = -1} :=
      ⟨p.val,p.property.1,p.property.2.1⟩
    change point (futureSheetEquiv.symm pu).1 (futureSheetEquiv.symm pu).2.1
      (futureSheetEquiv.symm pu).2.2 = p.val
    exact congrArg (fun r : {r : LorentzPoint // 0<r.t ∧ lorentz r r = -1} => r.val)
      (futureSheetEquiv.apply_symm_apply pu)

private def rawRotation (lo hi c s : ℝ) (h : c^2+s^2=1) :
    RawAxialSlab lo hi ≃ RawAxialSlab lo hi where
  toFun z := ⟨(z.val.1,c*z.val.2.1-s*z.val.2.2,s*z.val.2.1+c*z.val.2.2),z.property⟩
  invFun z := ⟨(z.val.1,c*z.val.2.1+s*z.val.2.2,-s*z.val.2.1+c*z.val.2.2),z.property⟩
  left_inv z := by
    apply Subtype.ext
    change (z.val.1,
      c*(c*z.val.2.1-s*z.val.2.2)+s*(s*z.val.2.1+c*z.val.2.2),
      -s*(c*z.val.2.1-s*z.val.2.2)+c*(s*z.val.2.1+c*z.val.2.2)) = z.val
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · dsimp
        linear_combination z.val.2.1*h
      · dsimp
        linear_combination z.val.2.2*h
  right_inv z := by
    apply Subtype.ext
    change (z.val.1,
      c*(c*z.val.2.1+s*z.val.2.2)-s*(-s*z.val.2.1+c*z.val.2.2),
      s*(c*z.val.2.1+s*z.val.2.2)+c*(-s*z.val.2.1+c*z.val.2.2)) = z.val
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · dsimp
        linear_combination z.val.2.1*h
      · dsimp
        linear_combination z.val.2.2*h

/-- The chart transports the complete normal rotation to an actual
bijection of the physical slab, not merely a local angular relation. -/
noncomputable def physicalSlabRotation (lo hi c s : ℝ) (h : c^2+s^2=1) :
    PhysicalAxialSlab lo hi ≃ PhysicalAxialSlab lo hi :=
  (axialSlabEquiv lo hi).symm.trans ((rawRotation lo hi c s h).trans (axialSlabEquiv lo hi))

/-- The transported slab rotation is literally the ambient Lorentz
normal-plane rotation on every point, including the fixed axis. -/
theorem physicalSlabRotation_formula (lo hi c s : ℝ) (h : c^2+s^2=1)
    (p : PhysicalAxialSlab lo hi) :
    (physicalSlabRotation lo hi c s h p).val =
      ⟨p.val.t,p.val.s,c*p.val.x-s*p.val.y,s*p.val.x+c*p.val.y⟩ := by
  let z := (axialSlabEquiv lo hi).symm p
  have he : point z.val.1 z.val.2.1 z.val.2.2 = p.val :=
    congrArg Subtype.val ((axialSlabEquiv lo hi).apply_symm_apply p)
  change point z.val.1 (c*z.val.2.1-s*z.val.2.2) (s*z.val.2.1+c*z.val.2.2) = _
  rw [normal_rotation_point _ _ _ _ _ h,he]
  rfl

#print axioms axialSlabEquiv
#print axioms physicalSlabRotation
#print axioms physicalSlabRotation_formula
#print axioms actual_velocity_pairing
#print axioms actual_gram_det_one
#print axioms actual_polar_pairing
#print axioms actual_sheet_inverse
#print axioms actual_axis_readout
#print axioms futureSheetEquiv
#print axioms cap_slab_pullback
end
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CartesianEdgeChartResidual
