/- GID: D5/S3/Estimation/ThreeApertureDeterminant
   generality: G
   mirror-B: D5/B/S3/Estimation/ThreeApertureDeterminant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The calibration determinant is a sum of squares detecting two positive atomic heights. -/
import Mathlib.Tactic

noncomputable section
open Finset
namespace D5.S3.Estimation.ThreeApertureDeterminant

variable {n : ℕ}

/-- Mean binary success probability at a fixed aperture. -/
def marginal (w y : Fin n → ℝ) (b : ℝ) : ℝ := ∑ i,w i*(y i/(y i+b))

/-- Determinant of the two sharing-calibration rows at three equispaced apertures. -/
def determinant (w y : Fin n → ℝ) (a d : ℝ) : ℝ :=
  let r := marginal w y
  (1-r a)*(r (a+2*d)*(r a-r (a+d))-r (a+d)*(r a-r (a+2*d))/2)

/-- Density factor in the symmetrized determinant kernel. -/
def factor (x a d : ℝ) : ℝ := x/((x+a)*(x+a+d)*(x+a+2*d))

private theorem sum_quadratic (v y : Fin n → ℝ) (c e : ℝ) :
    (∑ i,v i*(y i^2+c*y i+e)) =
    (∑ i,v i*y i^2)+c*(∑ i,v i*y i)+e*(∑ i,v i) := by
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · congr 1
    apply sum_congr rfl; intro i _; ring
  · apply sum_congr rfl; intro i _; ring

private theorem dispersion (v y : Fin n → ℝ) :
    (∑ i,∑ j,v i*v j*(y i-y j)^2) =
      2*((∑ i,v i)*(∑ i,v i*y i^2)-(∑ i,v i*y i)^2) := by
  have inner (i : Fin n) : (∑ j,v i*v j*(y i-y j)^2)=
      v i*y i^2*(∑ j,v j)-2*(v i*y i)*(∑ j,v j*y j)+v i*(∑ j,v j*y j^2) := by
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply sum_congr rfl; intro j _; ring
  simp_rw [inner]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum]
  ring

/-- The finite calibration determinant is a weighted sum of squared height differences.
Its strict positivity requires two distinct positive heights of positive probability. -/
theorem determinant_calibration (w y : Fin n → ℝ) (a d : ℝ)
    (hw : ∀ i,0≤w i) (hy : ∀ i,0≤y i) (mass : ∑ i,w i=1) (ha : 0<a) (hd : 0<d) :
    determinant w y a d = (1-marginal w y a)*d^2/2*
      (∑ i,∑ j,(w i*factor (y i) a d)*(w j*factor (y j) a d)*(y i-y j)^2) ∧
    (0<determinant w y a d ↔ ∃ i j,0<w i ∧ 0<w j ∧ 0<y i ∧ 0<y j ∧ y i≠y j) := by
  let v i := w i*factor (y i) a d
  have hbase (i : Fin n) : 0<y i+a := by linarith [hy i]
  have hstep (i : Fin n) : 0<y i+a+d := by linarith [hy i]
  have hend (i : Fin n) : 0<y i+a+2*d := by linarith [hy i]
  let b := ∑ i,v i
  let m := ∑ i,v i*y i
  let s := ∑ i,v i*y i^2
  have r0 : marginal w y a=s+(2*a+3*d)*m+((a+d)*(a+2*d))*b := by
    rw [show s+(2*a+3*d)*m+((a+d)*(a+2*d))*b=_ from (sum_quadratic v y _ _).symm]
    apply sum_congr rfl; intro i _
    dsimp [v,factor]; field_simp [(hbase i).ne',(hstep i).ne',(hend i).ne',show y i+a+d*2≠0 by linarith [hy i]]; ring
  have r1 : marginal w y (a+d)=s+(2*a+2*d)*m+(a*(a+2*d))*b := by
    rw [show s+(2*a+2*d)*m+(a*(a+2*d))*b=_ from (sum_quadratic v y _ _).symm]
    apply sum_congr rfl; intro i _
    dsimp [v,factor]; rw [←add_assoc]; field_simp [(hbase i).ne',(hstep i).ne',(hend i).ne',show y i+a+d*2≠0 by linarith [hy i]]; ring
  have r2 : marginal w y (a+2*d)=s+(2*a+d)*m+(a*(a+d))*b := by
    rw [show s+(2*a+d)*m+(a*(a+d))*b=_ from (sum_quadratic v y _ _).symm]
    apply sum_congr rfl; intro i _
    dsimp [v,factor]; rw [←add_assoc]; field_simp [(hbase i).ne',(hstep i).ne',(hend i).ne',show y i+a+d*2≠0 by linarith [hy i]]; ring
  have weighted : determinant w y a d=(1-marginal w y a)*d^2/2*
      (∑ i,∑ j,v i*v j*(y i-y j)^2) := by
    rw [dispersion]
    change (1-marginal w y a)*_=(1-marginal w y a)*d^2/2*(2*(b*s-m^2))
    rw [r0,r1,r2]
    ring
  refine ⟨weighted,?_⟩
  have hv (i : Fin n) : 0≤v i := mul_nonneg (hw i) (div_nonneg (hy i)
    (mul_nonneg (mul_nonneg (hbase i).le (hstep i).le) (hend i).le))
  have vp (i : Fin n) : 0<v i ↔ 0<w i ∧ 0<y i := by
    change 0<w i*(y i/_) ↔ _
    constructor
    · intro p
      refine ⟨lt_of_le_of_ne (hw i) ?_,lt_of_le_of_ne (hy i) ?_⟩
      · intro h; rw [←h,zero_mul] at p; linarith
      · intro h; rw [←h,zero_div,mul_zero] at p; linarith
    · rintro ⟨p,q⟩
      exact mul_pos p (div_pos q (mul_pos (mul_pos (hbase i) (hstep i)) (hend i)))
  have pref : 0<1-marginal w y a := by
    have ex : ∃ i,0<w i := by
      by_contra! h
      have wz (i) : w i=0 := le_antisymm (h i) (hw i)
      simp [wz] at mass
    obtain ⟨j,hj⟩:=ex
    rw [←mass, marginal,←Finset.sum_sub_distrib]
    apply Finset.sum_pos' _ ⟨j,mem_univ j,?_⟩
    · intro i _
      have ratio : y i/(y i+a)<1 := (div_lt_one (hbase i)).mpr (by linarith)
      nlinarith [mul_nonneg (hw i) (sub_pos.mpr ratio).le]
    · have ratio := (div_lt_one (hbase j)).mpr (show y j<y j+a by linarith)
      nlinarith [mul_pos hj (sub_pos.mpr ratio)]
  rw [weighted,mul_pos_iff_of_pos_left (by positivity : 0<(1-marginal w y a)*d^2/2)]
  have term (i j : Fin n) : 0≤v i*v j*(y i-y j)^2 := mul_nonneg (mul_nonneg (hv i) (hv j)) (sq_nonneg _)
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => term i j)).mp h
    obtain ⟨j,_,hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => term i j)).mp hi
    have vi : 0<v i := lt_of_le_of_ne (hv i) (fun z => by rw [←z,zero_mul,zero_mul] at hj; linarith)
    have vj : 0<v j := lt_of_le_of_ne (hv j) (fun z => by rw [←z,mul_zero,zero_mul] at hj; linarith)
    refine ⟨i,j,((vp i).mp vi).1,((vp j).mp vj).1,((vp i).mp vi).2,((vp j).mp vj).2,?_⟩
    intro e; simp [e] at hj
  · rintro ⟨i,j,wi,wj,yi,yj,neq⟩
    apply sum_pos' (fun i _ => sum_nonneg fun j _ => term i j)
    refine ⟨i,mem_univ _,sum_pos' (fun j _ => term i j) ⟨j,mem_univ _,?_⟩⟩
    exact mul_pos (mul_pos ((vp i).2 ⟨wi,yi⟩) ((vp j).2 ⟨wj,yj⟩)) (sq_pos_of_ne_zero (sub_ne_zero.mpr neq))

end D5.S3.Estimation.ThreeApertureDeterminant
