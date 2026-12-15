import NativeSlotShrinkLimit
namespace NativeSlotShrinkClosed
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSearch NativeSlotJoint
open NativeSlotArcCover NativeSlotShrink NativeSlotShrinkLimit
noncomputable section

theorem strictTie (x : R) (t : ℝ) (v : (arc t).1^2 = 1/2) :
    margin*((center (direct [2])).1-(arc t).1) ≠ A*((arc t).1-(embed x).1) := by
  intro h
  have u : (center (direct [2])).1 = 0 := by
    rw [center,direct,NativeSlotOrbit.read,show view (state [2]) = (0,0,-4) by decide]
    norm_num [scale]
  rw [u,margin] at h
  have j : A*(x.1:ℝ) = NativeSlotShrinkLimit.B*(arc t).1 := by
    simp only [embed] at h
    linarith
  have e := congrArg (fun t : ℝ => t^2) j
  rw [mul_pow,mul_pow,v,constants.2.1,constants.2.2.1] at e
  have p : (x.1:ℝ) ≠ 0 := by intro l; rw [l] at e; norm_num at e
  apply irrational_sqrt_two
  refine ⟨13/6-1/(2*x.1^2),?_⟩
  push_cast
  field_simp
  linarith

theorem tie (t : ℝ) (j : (arc t).1^2 = 1/2) (dist : d (center (direct [2])) (arc t) = A^2) (x : R) (b : d (arc t) (embed x) ≤ margin^2) :
    d (center (direct [2])) (embed x) < 3/2 := by
  obtain ⟨p,e,f,q⟩ := constants
  have k (i j l : ℝ) :
      A*margin*(i-l)^2 ≤ (A+margin)*(margin*(i-j)^2+A*(j-l)^2) := by
    linarith only [sq_nonneg (margin*(i-j)-A*(j-l))]
  have h : A*margin*d (center (direct [2])) (embed x) <
      (A+margin)*(margin*d (center (direct [2])) (arc t)+A*d (arc t) (embed x)) := by
    unfold d
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr (strictTie x t j)),
      k (center (direct [2])).2.1 (arc t).2.1 (embed x).2.1,
      k (center (direct [2])).2.2 (arc t).2.2 (embed x).2.2]
  apply lt_of_mul_lt_mul_left _ (mul_pos p q).le
  calc
    _ < _ := h
    _ ≤ (A+margin)*(margin*A^2+A*margin^2) := by
      rw [dist]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left b p.le))
        (add_pos p q).le
    _ = A*margin*(3/2) := by rw [← f]; unfold margin; ring


theorem interior (w : List Gate) (t : ℝ) (x : R)
    (a : d (center (direct w)) (arc t) < A^2) (b : d (arc t) (embed x) ≤ margin^2) :
    d (center (direct w)) (embed x) < 3/2 := by
  obtain ⟨p,e,f,q⟩ := constants
  have k (i j l : ℝ) :
      A*margin*(i-l)^2 ≤ (A+margin)*(margin*(i-j)^2+A*(j-l)^2) := by
    linarith only [sq_nonneg (margin*(i-j)-A*(j-l))]
  have h : A*margin*d (center (direct w)) (embed x) ≤
      (A+margin)*(margin*d (center (direct w)) (arc t)+A*d (arc t) (embed x)) := by
    unfold d
    linarith only [k (center (direct w)).1 (arc t).1 (embed x).1,
      k (center (direct w)).2.1 (arc t).2.1 (embed x).2.1,
      k (center (direct w)).2.2 (arc t).2.2 (embed x).2.2]
  apply lt_of_mul_lt_mul_left _ (mul_pos p q).le
  calc
    _ ≤ _ := h
    _ < (A+margin)*(margin*A^2+A*margin^2) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left a q)
        (mul_le_mul_of_nonneg_left b p.le)) (add_pos p q)
    _ = A*margin*(3/2) := by rw [← f]; unfold margin; ring

theorem uniform (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : R)
    (b : d (arc t) (embed x) ≤ margin^2) : works x (NativeSlotUniform.chooseGate t) := by
  obtain ⟨h,n⟩ := circle t ht
  have z : (arc t).2.1 = 0 := rfl
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  let w := NativeSlotUniform.chooseGate t
  have shift := shifted _ _ (unit w) (arcUnit t ht)
  have goal : d (center (direct w)) (embed x) < 3/2 → works x w := by
    intro l
    apply decodeOK (adjust x) w
    rw [active _ _ (arcUnit t ht) (b.trans_lt ball),rescaled]
    linarith
  apply goal
  unfold w NativeSlotUniform.chooseGate at shift ⊢
  by_cases a : Real.sqrt 2/2 < (arc t).1 <;> simp only [a, ↓reduceIte] at shift ⊢
  · apply interior _ _ _ _ b
    rw [shift,constants.2.1,show direct [] = (1,0,0) by norm_num [direct,image,axisQ,evalQ]]
    simp only [d,z]
    linarith
  by_cases c : (arc t).1 < -(Real.sqrt 2/2) <;> simp only [c, ↓reduceIte] at shift ⊢
  · apply interior _ _ _ _ b
    rw [shift,constants.2.1,direct,NativeSlotOrbit.read,show view (state [6]) = (-4,0,0) by decide]
    simp only [d,scale,z]
    push_cast
    linarith
  push Not at a c
  have p : (arc t).2.2 ≤ -(Real.sqrt 2/2) := by
    by_contra! j
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c),
      mul_pos (sub_pos.mpr j) (show 0 < Real.sqrt 2/2-(arc t).2.2 by
        linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)])]
  have e : d (direct [2]) (arc t) = 2+2*(arc t).2.2 := by
    rw [direct,NativeSlotOrbit.read,show view (state [2]) = (0,0,-4) by decide]
    simp only [d,scale,z]
    push_cast
    linarith
  rcases p.eq_or_lt with q|q
  · rw [q] at h
    exact tie t (by linarith) (by rw [shift,constants.2.1]; linarith) x b
  exact interior _ _ _ (by rw [shift,constants.2.1]; linarith) b


theorem sharp (D : ℝ) :
    (∃ select : ℝ → List Gate, ∀ t ∈ Set.Icc (0:ℝ) 1,
      d (direct (select t)) (arc t) ≤ 2-Real.sqrt 2 ∧
      ∀ x : R, d (arc t) (embed x) ≤ D → works x (select t)) ↔ D ≤ margin^2 := by
  constructor
  · rintro ⟨s,h⟩
    exact (sharpOpen D).mp ⟨s,fun t ht => ⟨(h t ht).1,fun x j => (h t ht).2 x j.le⟩⟩
  · exact fun p => ⟨NativeSlotUniform.chooseGate,fun t ht =>
      ⟨NativeSlotSelector.covers t ht,fun x j => uniform t ht x (j.trans p)⟩⟩

#print axioms strictTie
#print axioms tie
#print axioms interior
#print axioms uniform
#print axioms sharp
end
end NativeSlotShrinkClosed
