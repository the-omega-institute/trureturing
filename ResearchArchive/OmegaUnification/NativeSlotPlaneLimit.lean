import NativeSlotPlane
import NativeSlotSelector
namespace NativeSlotPlaneLimit
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotJoint NativeSlotSearch
open NativeSlotArcExact NativeSlotArcCover NativeSlotTwoBits NativeSlotShrink NativeSlotPlane
open NativeSlotSelector NativeSlotFailure
noncomputable section

def r := Real.sqrt (2/3)
def radius := Real.sqrt 2-r

theorem facts : 0 < r ∧ r^2 = 2/3 ∧ 0 < radius ∧ (r+radius)^2 = 2 := by
  have a : 0 < r := by unfold r; positivity
  have b : r^2 = 2/3 := Real.sq_sqrt (by norm_num)
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨a,b,?_,?_⟩
  · unfold radius
    nlinarith [Real.sqrt_nonneg 2]
  · rw [radius,add_sub_cancel,h]

theorem small : radius^2 < 2/5 := by
  obtain ⟨a,b,c,e⟩ := facts
  have j : (4:ℝ)/5 < r := by nlinarith
  have k : radius < 63/100 := by nlinarith [mul_pos (sub_pos.mpr j) c]
  nlinarith

theorem apart (u v x : V) (h : d u v = 2) (q : d v x ≤ radius^2) :
    ¬ d u x < 2/3 := by
  obtain ⟨a,b,c,e⟩ := facts
  have k (i j l : ℝ) :
      r*radius*(i-j)^2 ≤ (r+radius)*(radius*(i-l)^2+r*(j-l)^2) := by
    linarith only [sq_nonneg (radius*(i-l)+r*(j-l))]
  have p : r*radius*d u v ≤ (r+radius)*(radius*d u x+r*d v x) := by
    unfold d
    linarith only [k u.1 v.1 x.1,k u.2.1 v.2.1 x.2.1,k u.2.2 v.2.2 x.2.2]
  intro j
  rw [← b] at j
  have l := p.trans_lt (mul_lt_mul_of_pos_left
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left j c) (mul_le_mul_of_nonneg_left q a.le))
    (add_pos a c))
  rw [h,← e] at l
  linarith

theorem direction (u v x : V) (b : energy v = 1)
    (p : d u v ≤ 2-Real.sqrt 2) (q : d v x ≤ radius^2) : 0 < dot u x := by
  have k (i j l : ℝ) : 2*i*(j-l) ≤ i^2+(j-l)^2 := by nlinarith [sq_nonneg (i-(j-l))]
  have r : (14:ℝ)/10 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have s := small
  unfold energy at *
  unfold dot
  unfold d at *
  linarith only [b,p,q,r,s,k u.1 v.1 x.1,k u.2.1 v.2.1 x.2.1,k u.2.2 v.2.2 x.2.2]

theorem arcSafe (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (w : W)
    (p : d (direct w) (arc t) ≤ 2-Real.sqrt 2)
    (x : R) (q : d (arc t) (embed x) ≤ radius^2) : good x w := by
  have h := (circle t ht).1
  have z : (arc t).2.1 = 0 := rfl
  have a : d (direct [8]) (arc t) = 2 := by rw [poles.1]; simp only [d,z]; linarith
  have b : d (direct [11]) (arc t) = 2 := by rw [poles.2]; simp only [d,z]; linarith
  have c : energy (arc t) = 1 := by simp only [energy,z]; linarith
  apply decodeOK (prep x) w
  have m : prep x = plane x := by
    unfold prep
    apply ite_eq_right
    simp only [Bool.or_eq_true,test,not_or]
    exact ⟨apart _ _ _ a q,apart _ _ _ b q⟩
  rw [m]
  apply planar _ _ (direction _ _ _ c p q)
  · intro e; rw [e,a] at p; linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]
  · intro e; rw [e,b] at p; linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]


theorem crossing (D : ℝ) (h : radius^2 < D) :
    ∃ x : R, d (arc (1-mid)) (embed x) < D ∧
      d (direct [11]) (embed x) < 2/3 ∧ x.1 = x.2.2 := by
  obtain ⟨a,b,g,f⟩ := facts
  have p : 0 ≤ D := (sq_nonneg radius).trans h.le
  have j : radius < Real.sqrt D := by nlinarith [Real.sq_sqrt p,Real.sqrt_nonneg D]
  obtain ⟨s,k,l⟩ := exists_between (lt_min j (show radius < r+radius by linarith))
  obtain ⟨l₁,l₂⟩ := lt_min_iff.mp l
  let L := r+radius
  have P : 0 < L := add_pos a g
  have F : L^2 = 2 := f
  have C : c^2 = 1/2 := by unfold c; rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  let v := fun z : ℝ × ℝ => (z.1,z.2,z.1)
  let y : ℝ × ℝ := (-c*(1-s/L),s/L)
  have d₁ : d (arc (1-mid)) (v y) < D := by
    calc
      _ = (2*c^2+1)*(s/L)^2 := by rw [points.2]; simp only [v,y,d]; ring
      _ = s^2 := by rw [C,show 2*(1/2:ℝ)+1 = L^2 by linarith,← mul_pow,mul_div_cancel₀ _ P.ne']
      _ < D := by nlinarith [Real.sq_sqrt p]
  have d₂ : d (direct [11]) (v y) < 2/3 := by
    calc
      _ = (2*c^2+1)*(1-s/L)^2 := by rw [poles.2]; simp only [v,y,d]; ring
      _ = (L-s)^2 := by
        rw [C,show 2*(1/2:ℝ)+1 = L^2 by linarith,← mul_pow,mul_sub,mul_one,mul_div_cancel₀ _ P.ne']
      _ < 2/3 := by unfold L; nlinarith
  have q : DenseRange (fun x : ℚ => (x:ℝ)) := Rat.denseRange_cast
  have m (u : V) : Continuous (fun z => d u (v z)) := by unfold d v; fun_prop
  obtain ⟨z,h₁,h₂⟩ := (q.prodMap q).exists_mem_open
    ((isOpen_lt (m (arc (1-mid))) continuous_const).inter (isOpen_lt (m (direct [11])) continuous_const))
    ⟨y,d₁,d₂⟩
  exact ⟨(z.1,z.2,z.1),h₁,h₂,rfl⟩

theorem failure (w : W) (p : d (direct w) (arc (1-mid)) ≤ 2-Real.sqrt 2)
    (D : ℝ) (h : radius^2 < D) :
    ∃ x : R, d (arc (1-mid)) (embed x) < D ∧ ¬good x w := by
  obtain ⟨x,j,k,l⟩ := crossing D h
  have a : prep x = x := by
    unfold prep
    exact ite_eq_left (by simp only [Bool.or_eq_true]; exact Or.inr ((test x [11]).mpr k))
  have o := options w p
  have z : direct w ≠ direct [] := by
    rw [show direct [] = (1,0,0) by norm_num [direct,image,axisQ,evalQ]]
    rcases o with e|e <;> rw [e] <;> norm_num
  refine ⟨x,j,?_⟩
  change ¬success (prep x) w
  rw [a,criterion _ _ z]
  have t := triple (embed x) (-1,0,0) (0,0,-1) (0,1,0)
  rw [poles.2] at k
  rcases o with e|e <;> rw [e] <;> simp only [d,embed,l] at k t ⊢ <;> linarith

theorem sharp (D : ℝ) :
    (∃ select : ℝ → W, ∀ t ∈ Set.Icc (0:ℝ) 1,
      d (direct (select t)) (arc t) ≤ 2-Real.sqrt 2 ∧
      ∀ x : R, d (arc t) (embed x) ≤ D → good x (select t)) ↔ D ≤ radius^2 := by
  constructor
  · rintro ⟨s,h⟩
    by_contra! p
    obtain ⟨a,b⟩ := h (1-mid) ⟨sub_nonneg.mpr inside.2,sub_le_self _ inside.1⟩
    obtain ⟨x,j,k⟩ := failure _ a D p
    exact k (b x j.le)
  · exact fun p => ⟨NativeSlotUniform.chooseGate,fun t ht =>
      ⟨covers t ht,fun x j => arcSafe t ht _ (covers t ht) x (j.trans p)⟩⟩

#print axioms failure
#print axioms sharp
#print axioms crossing
#print axioms facts
#print axioms small
#print axioms apart
#print axioms direction
#print axioms arcSafe
end
end NativeSlotPlaneLimit
