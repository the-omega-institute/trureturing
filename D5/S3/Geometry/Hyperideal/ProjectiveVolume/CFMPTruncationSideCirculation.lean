/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTruncationSideCirculation
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTruncationSideCirculation
   mirror-E: none(waiver:actual-truncation-side-circulation)
   anchors: []
   utility: none
   digest: Actual original six-cosh truncation-side comparison and literal six-corner circulation. -/
import D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
import Mathlib.Analysis.SpecialFunctions.Arcosh

set_option autoImplicit false
noncomputable section
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPTruncationSideCirculation
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners

private def radius (x : ℝ) : ℝ := Real.sqrt (x^2-1)

private theorem radius_pos {x : ℝ} (hx : 1 < x) : 0 < radius x := by
  exact Real.sqrt_pos.mpr (by nlinarith)

private theorem radius_sq {x : ℝ} (hx : 1 < x) : radius x ^ 2 = x^2-1 := by
  exact Real.sq_sqrt (by nlinarith)

private theorem radius_lt {x : ℝ} (hx : 1 < x) : radius x < x := by
  unfold radius
  exact (Real.sqrt_lt (by nlinarith) (by linarith)).2 (by linarith)

/-- The cosh of the actual side cut off at a vertex on an original face. -/
def sideCosh (a b o : ℝ) : ℝ := (o+a*b)/(radius a*radius b)

/-- Actual truncation side length, in a signature with two incident and one opposite cosh. -/
def sideLength (a b o : ℝ) : ℝ := Real.arcosh (sideCosh a b o)

theorem sideLength_symm (a b o : ℝ) : sideLength a b o = sideLength b a o := by
  unfold sideLength sideCosh
  rw [mul_comm a b, mul_comm (radius a) (radius b)]

private theorem sideCosh_gt_one {a b o : ℝ} (ha : 1 < a) (hb : 1 < b)
    (ho : 1 < o) : 1 < sideCosh a b o := by
  unfold sideCosh
  apply (lt_div_iff₀ (mul_pos (radius_pos ha) (radius_pos hb))).2
  rw [one_mul]
  have h := mul_lt_mul (radius_lt ha) (radius_lt hb).le (radius_pos hb) (by linarith : 0 ≤ a)
  linarith

theorem sideLength_pos {a b o : ℝ} (ha : 1 < a) (hb : 1 < b) (ho : 1 < o) :
    0 < sideLength a b o := Real.arcosh_pos (sideCosh_gt_one ha hb ho)

theorem sideLength_formula {a b o : ℝ} (ha : 1 < a) (_hb : 1 < b) :
    sideLength a b o = Real.arcosh ((o+a*b)/Real.sqrt ((a^2-1)*(b^2-1))) := by
  unfold sideLength sideCosh radius
  rw [Real.sqrt_mul (by nlinarith : 0 ≤ a^2-1)]

private theorem cosh_scaled {a b o : ℝ} (ha : 1 < a) (hb : 1 < b) (ho : 1 < o) :
    (radius a*radius b)*Real.cosh (sideLength a b o) = o+a*b := by
  rw [sideLength, Real.cosh_arcosh (sideCosh_gt_one ha hb ho).le, sideCosh]
  field_simp [(radius_pos ha).ne', (radius_pos hb).ne']

private theorem sinh_scaled {a b o : ℝ} (ha : 1 < a) (hb : 1 < b) (ho : 1 < o) :
    (radius a*radius b)*Real.sinh (sideLength a b o) = Real.sqrt (D1 a b o) := by
  have hp : 0 < (radius a*radius b)*Real.sinh (sideLength a b o) :=
    mul_pos (mul_pos (radius_pos ha) (radius_pos hb))
      (Real.sinh_pos_iff.mpr (sideLength_pos ha hb ho))
  have hD := (original_cosine_interface a b b o o o ha hb hb ho ho ho).1.1
  apply (sq_eq_sq₀ hp.le (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt hD.le]
  calc
    _ = ((radius a*radius b)*Real.cosh (sideLength a b o))^2 -
        (radius a)^2*(radius b)^2 := by
      linear_combination -(radius a)^2*(radius b)^2*Real.cosh_sq_sub_sinh_sq (sideLength a b o)
    _ = D1 a b o := by
      rw [cosh_scaled ha hb ho, radius_sq ha, radius_sq hb]
      unfold D1
      ring

/-- Actual cancellation of the six-cosh numerator by positive truncation-side factors. -/
theorem actual_rawCos_side_ratio (r a b o c d : ℝ)
    (hr : 1 < r) (ha : 1 < a) (hb : 1 < b) (ho : 1 < o) (hc : 1 < c) (hd : 1 < d) :
    rawCos r a b o c d =
      (Real.cosh (sideLength r a d)*Real.cosh (sideLength r b c) -
        Real.cosh (sideLength a b o)) /
      (Real.sinh (sideLength r a d)*Real.sinh (sideLength r b c)) := by
  have hR := radius_pos hr
  have hA := radius_pos ha
  have hB := radius_pos hb
  have hD := (original_cosine_interface r a b o c d hr ha hb ho hc hd).1
  have hS1 : 0 < Real.sinh (sideLength r a d) :=
    Real.sinh_pos_iff.mpr (sideLength_pos hr ha hd)
  have hS2 : 0 < Real.sinh (sideLength r b c) :=
    Real.sinh_pos_iff.mpr (sideLength_pos hr hb hc)
  have hnum :
      (radius r^2*radius a*radius b)*
        (Real.cosh (sideLength r a d)*Real.cosh (sideLength r b c) -
          Real.cosh (sideLength a b o)) = N r a b o c d := by
    calc
      _ = ((radius r*radius a)*Real.cosh (sideLength r a d)) *
          ((radius r*radius b)*Real.cosh (sideLength r b c)) -
          radius r^2*((radius a*radius b)*Real.cosh (sideLength a b o)) := by ring
      _ = _ := by
        rw [cosh_scaled hr ha hd, cosh_scaled hr hb hc, cosh_scaled ha hb ho, radius_sq hr]
        unfold N
        ring
  have hden :
      (radius r^2*radius a*radius b)*
        (Real.sinh (sideLength r a d)*Real.sinh (sideLength r b c)) =
          Real.sqrt (D1 r a d * D2 r b c) := by
    calc
      _ = ((radius r*radius a)*Real.sinh (sideLength r a d)) *
          ((radius r*radius b)*Real.sinh (sideLength r b c)) := by ring
      _ = _ := by
        rw [sinh_scaled hr ha hd, sinh_scaled hr hb hc, Real.sqrt_mul hD.1.le]
        rfl
  unfold rawCos
  rw [← hnum, ← hden]
  rw [mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hR.ne') hA.ne') hB.ne')]

/-- In the actual protected selected edge, the flat π criterion is the reverse triangle inequality. -/
theorem flat_iff_side_reverse_triangle (r a b o c d : ℝ)
    (hr : 1 < r) (ha : 1 < a) (hb : 1 < b) (ho : 1 < o) (hc : 1 < c) (hd : 1 < d) :
    rawCos r a b o c d ≤ -1 ↔ sideLength r a d + sideLength r b c ≤ sideLength a b o := by
  let x := sideLength r a d
  let y := sideLength r b c
  let z := sideLength a b o
  have hx : 0 < x := sideLength_pos hr ha hd
  have hy : 0 < y := sideLength_pos hr hb hc
  have hz : 0 < z := sideLength_pos ha hb ho
  have hxy := mul_pos (Real.sinh_pos_iff.mpr hx) (Real.sinh_pos_iff.mpr hy)
  rw [actual_rawCos_side_ratio r a b o c d hr ha hb ho hc hd]
  change (Real.cosh x*Real.cosh y-Real.cosh z)/(Real.sinh x*Real.sinh y) ≤ -1 ↔ x+y ≤ z
  have hcmp : Real.cosh (x+y) ≤ Real.cosh z ↔ x+y ≤ z := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (add_nonneg hx.le hy.le), abs_of_nonneg hz.le]
  rw [div_le_iff₀ hxy, ← hcmp]
  -- Use the actual cosh addition identity; both compared lengths are positive.
  constructor <;> intro h
  · rw [Real.cosh_add]; linarith
  · rw [Real.cosh_add] at h; linarith

/-- The strict selected-edge triangle inequality follows from the actual raw cosine. -/
theorem ordinary_iff_side_triangle (r a b o c d : ℝ)
    (hr : 1 < r) (ha : 1 < a) (hb : 1 < b) (ho : 1 < o) (hc : 1 < c) (hd : 1 < d) :
    -1 < rawCos r a b o c d ↔
      sideLength a b o < sideLength r a d + sideLength r b c := by
  simpa only [not_le] using not_congr (flat_iff_side_reverse_triangle r a b o c d hr ha hb ho hc hd)

/-- Negative actual Gram determinant implies the strict selected-edge truncation triangle. -/
theorem ordinary_determinant_side_triangle (r a b o c d : ℝ)
    (hr : 1 < r) (ha : 1 < a) (hb : 1 < b) (ho : 1 < o) (hc : 1 < c) (hd : 1 < d)
    (hdet : (gram r a b o c d).det < 0) :
    sideLength a b o < sideLength r a d + sideLength r b c := by
  have hI := original_cosine_interface r a b o c d hr ha hb ho hc hd
  have hp : 0 < Real.sqrt (D1 r a d * D2 r b c) :=
    Real.sqrt_pos.mpr (mul_pos hI.1.1 hI.1.2)
  have hs : N r a b o c d ^ 2 < D1 r a d * D2 r b c := by
    linarith [hI.2.2.mp hdet]
  have hn := Real.neg_sqrt_lt_of_sq_lt hs
  apply (ordinary_iff_side_triangle r a b o c d hr ha hb ho hc hd).1
  unfold rawCos
  apply (lt_div_iff₀ hp).2
  linarith

/-- The actual eight-cell owner atlas of the circulation, edge order 01,02,03,23,13,12. -/
def ownerRow : Fin 8 → Fin 6 → Fin 3 :=
  ![![0,1,1,0,2,1], ![0,0,1,0,1,2], ![2,0,0,2,0,0], ![1,0,0,1,1,0],
    ![0,0,0,1,0,2], ![1,1,0,0,0,0], ![1,2,0,1,1,0], ![0,1,1,1,1,1]]

/-- Physical edge slot (for distinct vertices), invariant under exchanging the endpoints. -/
def edgeSlot (v f : Fin 4) : Fin 6 :=
  if (v=0 ∧ f=1) ∨ (v=1 ∧ f=0) then 0
  else if (v=0 ∧ f=2) ∨ (v=2 ∧ f=0) then 1
  else if (v=0 ∧ f=3) ∨ (v=3 ∧ f=0) then 2
  else if (v=2 ∧ f=3) ∨ (v=3 ∧ f=2) then 3
  else if (v=1 ∧ f=3) ∨ (v=3 ∧ f=1) then 4
  else 5

/-- The actual corner raw cosine in a reframed tetrahedron (v,f,g,h). -/
def cornerRaw (X : Fin 3 → ℝ) (t : Fin 8) (v f g h : Fin 4) : ℝ :=
  let E := fun i j => X (ownerRow t (edgeSlot i j))
  rawCos (E v f) (E v g) (E v h) (E g h) (E f h) (E f g)

/-- Exact six-corner circulation: no positive owner coshes can realize the sole surviving state.
    Three ordinary rows and three flat rows use the actual reframe, not abstract side variables. -/
theorem literal_six_corner_circulation (X : Fin 3 → ℝ) (hX : ∀ i, 1 < X i)
    (h0 : -1 < cornerRaw X 0 1 3 0 2)
    (h2 : -1 < cornerRaw X 2 0 1 2 3)
    (h3 : -1 < cornerRaw X 3 0 3 1 2)
    (h40 : cornerRaw X 4 0 3 1 2 ≤ -1)
    (h41 : cornerRaw X 4 1 2 0 3 ≤ -1)
    (h42 : cornerRaw X 4 2 1 0 3 ≤ -1) : False := by
  let x := X 0
  let y := X 1
  let z := X 2
  have hx : 1 < x := hX 0
  have hy : 1 < y := hX 1
  have hz : 1 < z := hX 2
  change -1 < rawCos z x y y x y at h0
  change -1 < rawCos z x x z x x at h2
  change -1 < rawCos x y x x y y at h3
  change rawCos x x x z y x ≤ -1 at h40
  change rawCos z x x x y x ≤ -1 at h41
  change rawCos z x y x x x ≤ -1 at h42
  have a0 := (ordinary_iff_side_triangle z x y y x y hz hx hy hy hx hy).1 h0
  have a2 := (ordinary_iff_side_triangle z x x z x x hz hx hx hz hx hx).1 h2
  have a3 := (ordinary_iff_side_triangle x y x x y y hx hy hx hx hy hy).1 h3
  have b0 := (flat_iff_side_reverse_triangle x x x z y x hx hx hx hz hy hx).1 h40
  have b1 := (flat_iff_side_reverse_triangle z x x x y x hz hx hx hx hy hx).1 h41
  have b2 := (flat_iff_side_reverse_triangle z x y x x x hz hx hy hx hx hx).1 h42
  rw [sideLength_symm y x x] at a3
  rw [sideLength_symm z x y, sideLength_symm z y x] at a0
  rw [sideLength_symm z x x] at a2 b1 b2
  rw [sideLength_symm z x y] at b1
  rw [sideLength_symm z y x] at b2
  linarith

#print axioms actual_rawCos_side_ratio
#print axioms flat_iff_side_reverse_triangle
#print axioms literal_six_corner_circulation

end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPTruncationSideCirculation
