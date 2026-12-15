import NativeSlotUniform
namespace NativeSlotSelector
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSearch NativeSlotJoint
open NativeSlotArcExact NativeSlotArcBudget NativeSlotFailure NativeSlotArcCover NativeSlotInfimum
noncomputable section

def c := Real.sqrt 2/2
theorem points : arc mid = (c,0,-c) ∧ arc (1-mid) = (-c,0,-c) := by
  obtain ⟨h,n⟩ := circle mid inside
  have x : (arc mid).1 = c := by simp only [arc,mid,c]; ring
  have z : (arc mid).2.2 = -c := by
    rw [x] at h
    have a : c^2 = 1/2 := by unfold c; rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (arc mid).2.2^2 = c^2 by linarith) with p|p
    · linarith [show 0 ≤ c by unfold c; positivity]
    · exact p
  have r : (arc (1-mid)).2.2 = (arc mid).2.2 := by simp only [arc,sub_sub_cancel]; ring
  exact ⟨Prod.ext x (Prod.ext rfl z),Prod.ext (by simp only [arc,mid,c]; ring)
    (Prod.ext rfl (r.trans z))⟩

theorem options (w : List Gate) (h : d (direct w) (arc (1-mid)) ≤ 2-Real.sqrt 2) :
    direct w = (-1,0,0) ∨ direct w = (0,0,-1) := by
  have check : ∀ q ∈ NativeSlotGate.units,
      view q = (4,0,0) ∨ view q = (-4,0,0) ∨ view q = (0,4,0) ∨
      view q = (0,-4,0) ∨ view q = (0,0,4) ∨ view q = (0,0,-4) := by decide +kernel
  rw [points.2,direct,NativeSlotOrbit.read] at h
  rw [direct,NativeSlotOrbit.read]
  have p := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rcases check (state w) (NativeSlotGate.invariant _) with e|e|e|e|e|e <;>
    rw [e] at h ⊢ <;> norm_num [d,scale,c] at h ⊢ <;> linarith

theorem obstruction (w : List Gate) (h : d (direct w) (arc (1-mid)) ≤ 2-Real.sqrt 2)
    (D : ℝ) (p : margin^2 < D) :
    ∃ y : R, d (arc (1-mid)) (embed y) < D ∧ ¬success y w := by
  obtain ⟨x,a,b⟩ := approach D p
  have z : direct [] = (1,0,0) := by norm_num [direct,image,axisQ,evalQ]
  have k : direct [2] = (0,0,-1) := by
    rw [direct,NativeSlotOrbit.read,show view (state [2]) = (0,0,-4) by decide]
    norm_num [scale]
  rw [criterion x [2] (by rw [z,k]; norm_num),k] at b
  rw [points.1] at a
  rw [points.2]
  rcases options w h with e|e
  · refine ⟨(x.2.2,x.2.1,-x.1),?_,?_⟩
    · simp only [d,embed,Rat.cast_neg] at a ⊢
      linarith
    · rw [criterion _ w (by rw [z,e]; norm_num),e]
      simp only [d,embed,Rat.cast_neg] at b ⊢
      linarith
  · refine ⟨(-x.1,x.2.1,x.2.2),?_,?_⟩
    · simp only [d,embed,Rat.cast_neg] at a ⊢
      linarith
    · rw [criterion _ w (by rw [z,e]; norm_num),e]
      simp only [d,embed,Rat.cast_neg] at b ⊢
      linarith

open NativeSlotUniform

theorem covers (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    d (direct (chooseGate t)) (arc t) ≤ 2-Real.sqrt 2 := by
  obtain ⟨h,n⟩ := circle t ht
  have z : (arc t).2.1 = 0 := rfl
  unfold chooseGate
  split
  · rw [show direct [] = (1,0,0) by norm_num [direct,image,axisQ,evalQ]]
    simp only [d,z]
    linarith
  rename_i a
  split
  · rw [direct,NativeSlotOrbit.read,show view (state [6]) = (-4,0,0) by decide]
    simp only [d,scale,z]
    push_cast
    linarith
  rename_i b
  push Not at a b
  have r : (arc t).2.2 ≤ -(Real.sqrt 2/2) := by
    by_contra! j
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      mul_pos (sub_pos.mpr j) (show 0 < Real.sqrt 2/2-(arc t).2.2 by
        linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)]),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [direct,NativeSlotOrbit.read,show view (state [2]) = (0,0,-4) by decide]
  simp only [d,scale,z]
  push_cast
  linarith

theorem best (D : ℝ) :
    (∃ select : ℝ → List Gate, ∀ t ∈ Set.Icc (0:ℝ) 1,
      d (direct (select t)) (arc t) ≤ 2-Real.sqrt 2 ∧
      ∀ x : R, d (arc t) (embed x) ≤ D → success x (select t)) ↔ D ≤ margin^2 := by
  constructor
  · rintro ⟨select,h⟩
    by_contra! p
    have j : 1-mid ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr inside.2,sub_le_self _ inside.1⟩
    obtain ⟨a,b⟩ := h _ j
    obtain ⟨y,l,k⟩ := obstruction _ a D p
    exact k (b y l.le)
  · exact fun p => ⟨chooseGate,fun t ht => ⟨covers t ht,(exactUniform D).mpr p t ht⟩⟩

#print axioms covers
#print axioms best
#print axioms points
#print axioms options
#print axioms obstruction
end
end NativeSlotSelector
