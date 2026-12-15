import NativePlaneFiber

namespace NativeWords.PlaneFiber
noncomputable section

def embedQ (q : Quaternion ℚ) : Quaternion ℝ := ⟨q.re,q.imI,q.imJ,q.imK⟩

def liftRat (b : Bool) (r t : ℚ) : Quaternion ℚ :=
  if b then ⟨-(r*t+1)/2,-(r*t-1)/2,t/2,t/2⟩
  else ⟨t/2,t/2,(r*t-1)/2,(r*t+1)/2⟩

theorem lift_formula (b : Bool) (r t : ℚ) (ht : t^2*(1+r^2) = 1) :
    let p := embedQ (liftRat b r t)
    Quaternion.normSq p = 1 ∧ planeHopf p = (sU b r,sW b r) ∧ (ray p).imK = t := by
  have h : (t:ℝ)^2*(1+(r:ℝ)^2) = 1 := by exact_mod_cast ht
  have h' : 1 / (1+(r:ℝ)^2) = (t:ℝ)^2 := (div_eq_iff (by positivity)).mpr h.symm
  have hu : sU b r = 1/2 + (if b then 1 else -1 : ℝ)*(r:ℝ)^2/2*(t:ℝ)^2 := by
    rw [← h',sU]
    field_simp
  have hw : sW b r = -(if b then 1 else -1 : ℝ)*(r:ℝ)/2*(t:ℝ)^2 := by
    rw [← h',sW]
    field_simp
  rw [hu,hw]
  cases b <;> simp [planeHopf,ray,axisI,embedQ,liftRat,Quaternion.normSq_def'] <;>
    refine ⟨?_,⟨?_,?_⟩,?_⟩ <;> linarith

theorem rational_iff (b : Bool) (r : ℚ) :
    (∃ q : Quaternion ℚ, Quaternion.normSq (embedQ q) = 1 ∧
      planeHopf (embedQ q) = (sU b r,sW b r)) ↔ ∃ t : ℚ, t^2*(1+r^2) = 1 := by
  constructor
  · rintro ⟨q,hn,hp⟩
    have hk := (s_split (embedQ q) b r hn hp).1
    have h : (ray (embedQ q)).imK = ((2*(q.imI*q.imK-q.re*q.imJ) : ℚ) : ℝ) := by
      simp [ray,axisI,embedQ]
      ring
    rw [h,eq_div_iff (by positivity)] at hk
    exact ⟨2*(q.imI*q.imK-q.re*q.imJ),by exact_mod_cast hk⟩
  · rintro ⟨t,ht⟩
    obtain ⟨hn,hp,_⟩ := lift_formula b r t ht
    exact ⟨_,hn,hp⟩

theorem no_mid (b : Bool) :
    ¬ ∃ q : Quaternion ℚ, Quaternion.normSq (embedQ q) = 1 ∧
      planeHopf (embedQ q) = (sU b 1,sW b 1) := by
  have he := rational_iff b 1
  simp only [Rat.cast_one] at he
  rw [he]
  rintro ⟨t,ht⟩
  have h : (t:ℝ)^2*(1+1^2) = 1 := by exact_mod_cast ht
  apply irrational_sqrt_two.ne_rat |2*t|
  push_cast
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  nlinarith

theorem pythagorean (b : Bool) (a : ℚ) (ha : a^2 ≠ 1) :
  let r : ℚ := 2*a/(1-a^2)
    ∃ q : Quaternion ℚ, Quaternion.normSq (embedQ q) = 1 ∧
      planeHopf (embedQ q) = (sU b r,sW b r) := by
  dsimp only
  rw [rational_iff]
  refine ⟨(1-a^2)/(1+a^2),?_⟩
  have hn : 1-a^2 ≠ 0 := sub_ne_zero.mpr ha.symm
  field_simp
  ring

#print axioms no_mid
#print axioms pythagorean
#print axioms lift_formula
#print axioms rational_iff
end
end NativeWords.PlaneFiber
