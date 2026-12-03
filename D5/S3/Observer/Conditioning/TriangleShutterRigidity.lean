/- GID: D5/S3/Observer/Conditioning/TriangleShutterRigidity
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/TriangleShutterRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A full-travel unit-circle shutter has Lipschitz gain at least two, with rigid triangular equality and uniform Haar output. -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.TriangleShutterRigidity
open Set MeasureTheory
open scoped NNReal
abbrev Phase := AddCircle (1 : ℝ)

/-- Twice the circle distance to the shutter's zero-reading phase. -/
def triangle (a x : Phase) : ℝ := 2*dist x a

/-- A full-travel shutter reaches zero and one and stays in the calibrated interval. -/
def fullTravel (g : Phase → ℝ) : Prop :=
  (∀ x, g x∈Icc (0:ℝ) 1) ∧ (∃ a, g a=0) ∧ ∃ b, g b=1

private def half : Phase := ((1/2 : ℝ) : Phase)

private theorem norm_on_short (t : ℝ) (ht : |t|≤1/2) : ‖(t : Phase)‖=|t| := by
  apply (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr
  simpa using ht

private theorem norm_halves (x : Phase) : ‖x‖+‖x-half‖=1/2 := by
  let u := AddCircle.equivIco 1 0 x
  have lo : 0≤(u:ℝ) := u.property.1
  have hi : (u:ℝ)≤1 := by have hh:=u.property.2; norm_num at hh; exact hh.le
  have represent : ((u:ℝ):Phase)=x := AddCircle.coe_equivIco
  rw [←represent]
  change ‖((u:ℝ):Phase)‖+‖((u:ℝ):Phase)-((1/2:ℝ):Phase)‖=1/2
  rw [←AddCircle.coe_sub]
  have mid : |(u:ℝ)-1/2|≤1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [norm_on_short _ mid]
  by_cases h : (u:ℝ)≤1/2
  · rw [norm_on_short _ (by rwa [abs_of_nonneg lo]),abs_of_nonneg lo,abs_of_nonpos (by linarith : (u:ℝ)-1/2≤0)]
    ring
  · have back : (((u:ℝ)-1 : ℝ):Phase)=((u:ℝ):Phase) := by rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
    rw [←back,norm_on_short _ (abs_le.mpr ⟨by linarith,by linarith⟩),abs_of_nonpos (by linarith : (u:ℝ)-1≤0),
      abs_of_nonneg (by linarith : 0≤(u:ℝ)-1/2)]
    ring

private theorem diam (x a : Phase) : dist x a≤1/2 := by
  rw [dist_eq_norm]
  simpa using AddCircle.norm_le_half_period (1:ℝ) (x:=x-a) (by norm_num)

private theorem half_distance (a : Phase) : dist (a+half) a=1/2 := by
  rw [dist_eq_norm,add_sub_cancel_left]; simpa [half] using AddCircle.norm_half_period_eq (1:ℝ)

private theorem split_dist (a x : Phase) : dist x a + dist x (a+half)=1/2 := by
  rw [dist_eq_norm,dist_eq_norm,←sub_sub]
  exact norm_halves (x-a)

private theorem triangle_lip (a : Phase) : LipschitzWith 2 (triangle a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,triangle,triangle,←mul_sub,abs_mul]
  norm_num
  exact abs_dist_sub_le x y a

private theorem calibration (a : Phase) : fullTravel (triangle a) := by
  refine ⟨fun x=>⟨by unfold triangle; positivity,by dsimp [triangle]; linarith [diam x a]⟩,
    ⟨a,by simp [triangle]⟩,a+half,?_⟩
  rw [triangle,half_distance];norm_num

private theorem lower (g : Phase → ℝ) (travel : fullTravel g) (L : ℝ≥0) (lip : LipschitzWith L g) :
    (2:ℝ)≤L := by
  obtain ⟨a,ha⟩ := travel.2.1
  obtain ⟨b,hb⟩ := travel.2.2
  have h := lip.dist_le_mul b a
  rw [ha,hb] at h
  norm_num [Real.dist_eq] at h
  have cap := mul_le_mul_of_nonneg_left (diam b a) L.property
  have bound : (1:ℝ)≤(L:ℝ)*(1/2) := h.trans cap
  calc
    (2:ℝ) = 2*1 := by ring
    _ ≤ 2*((L:ℝ)*(1/2)) := mul_le_mul_of_nonneg_left bound (by norm_num)
    _ = (L:ℝ) := by ring

private theorem rigid (g : Phase → ℝ) (travel : fullTravel g) (lip : LipschitzWith 2 g) :
    ∃ a, g=triangle a := by
  obtain ⟨a,ha⟩ := travel.2.1
  obtain ⟨b,hb⟩ := travel.2.2
  have length := lip.dist_le_mul b a
  rw [ha,hb] at length
  norm_num [Real.dist_eq] at length
  have opposite : b=a+half := dist_eq_zero.mp (by linarith [split_dist a b,(dist_nonneg : 0≤dist b (a+half))])
  subst b
  refine ⟨a,funext fun x=>?_⟩
  have low := lip.dist_le_mul x a
  have high := lip.dist_le_mul (a+half) x
  rw [ha,Real.dist_eq,sub_zero,abs_of_nonneg (travel.1 x).1] at low
  rw [hb,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (travel.1 x).2),dist_comm] at high
  norm_num at low high
  unfold triangle
  linarith [split_dist a x]

private theorem uniform (a : Phase) : Measure.map (triangle a) volume =
    (volume : Measure ℝ).restrict (Icc 0 1) := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (triangle_lip a).continuous.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  have sublevel : triangle a ⁻¹' Iic t = Metric.closedBall a (t/2) := by
    ext x
    change 2*dist x a≤t ↔ dist x a≤t/2
    constructor <;> intro h <;> linarith
  rw [sublevel,AddCircle.volume_closedBall]
  have clip : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 (min t 1) := by ext z; simp; tauto
  rw [clip,Real.volume_Icc,sub_zero,min_comm]
  congr 2
  ring

/-- The observation law compares every full-travel Lipschitz shutter with the explicit family
and gives the pushforward of circle volume at each triangle origin. -/
def shutterLaw (read : Phase → ℝ) : Prop :=
  (fullTravel read ∧ LipschitzWith 2 read ∧
    Measure.map read volume=(volume : Measure ℝ).restrict (Icc 0 1)) ∧
    ∀ (g : Phase → ℝ), fullTravel g →
      (∀ (L : ℝ≥0), LipschitzWith L g → (2:ℝ)≤L) ∧
      (LipschitzWith 2 g ↔ ∃ b, g=triangle b)

/-- Every orientation of the triangular shutter has uniform output and gain two; all
full-travel shutters with this least possible gain are its translates. -/
theorem triangle_shutter_rigidity (a : Phase) : shutterLaw (triangle a) := by
  refine ⟨⟨calibration a,triangle_lip a,uniform a⟩,fun g travel=>⟨lower g travel,rigid g travel,?_⟩⟩
  rintro ⟨b,rfl⟩
  exact triangle_lip b

end D5.S3.Observer.Conditioning.TriangleShutterRigidity
