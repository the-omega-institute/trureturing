import NativeSlotShrink
import NativeSlotSelector
namespace NativeSlotShrinkLimit
open NativeSlotRational NativeSlotFiber NativeSlotJoint NativeSlotSearch NativeSlotArcExact
open NativeSlotShrink NativeSlotFailure NativeSlotInfimum NativeSlotTwoBits
noncomputable section

def A := Real.sqrt (13/4-3/2*Real.sqrt 2)
def B := Real.sqrt (3/2)
def margin := B-A
def center (u : V) : V := (3/2*u.1,3/2*u.2.1,3/2*u.2.2)

theorem constants : 0 < A ∧ A^2 = 13/4-3/2*Real.sqrt 2 ∧ B^2 = 3/2 ∧ 0 < margin := by
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have l : (14:ℝ)/10 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have p : 0 < 13/4-3/2*Real.sqrt 2 := by nlinarith
  have a : A^2 = 13/4-3/2*Real.sqrt 2 := Real.sq_sqrt p.le
  have b : B^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have u : 0 < A := Real.sqrt_pos.mpr p
  have v : 0 < B := by unfold B; positivity
  refine ⟨u,a,b,?_⟩
  unfold margin
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ A-B by linarith) (show 0 ≤ A+B by linarith)]

theorem small : margin < 1/5 := by
  obtain ⟨p,e,f,q⟩ := constants
  have l : Real.sqrt 2 < (142:ℝ)/100 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have j : 21/20 < A := by nlinarith
  have k : B < 5/4 := by nlinarith
  unfold margin
  linarith

theorem rescaled (u x : V) : d u (shrink x) = 4/9*d (center u) x := by
  simp only [d,center,shrink]
  ring

theorem shifted (u v : V) (a : energy u = 1) (b : energy v = 1) :
    d (center u) v = 3/2*d u v + 1/4 := by
  simp only [energy,d,center] at *
  linarith

theorem active (v : V) (x : R) (a : energy v = 1) (b : d v (embed x) < 1/25) :
    embed (adjust x) = shrink (embed x) := by
  have k (i j : ℝ) : i^2 ≤ 3/2*j^2+3*(i-j)^2 := by
    linarith only [sq_nonneg (2*i-3*j)]
  rw [adjustEq,ite_eq_left]
  unfold energy at *
  unfold d at b
  linarith only [a,b,k v.1 (embed x).1,k v.2.1 (embed x).2.1,k v.2.2 (embed x).2.2]

theorem bound (u v x : V) (a : d u v ≤ 13/4-3/2*Real.sqrt 2)
    (b : d v x < margin^2) : d u x < 3/2 := by
  obtain ⟨p,e,f,q⟩ := constants
  have k (i j l : ℝ) :
      A*margin*(i-l)^2 ≤ (A+margin)*(margin*(i-j)^2+A*(j-l)^2) := by
    linarith only [sq_nonneg (margin*(i-j)-A*(j-l))]
  have h : A*margin*d u x ≤ (A+margin)*(margin*d u v+A*d v x) := by
    unfold d
    linarith only [k u.1 v.1 x.1,k u.2.1 v.2.1 x.2.1,k u.2.2 v.2.2 x.2.2]
  rw [← e] at a
  apply lt_of_mul_lt_mul_left _ (mul_pos p q).le
  calc
    _ ≤ _ := h
    _ < (A+margin)*(margin*A^2+A*margin^2) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a q.le)
        (mul_lt_mul_of_pos_left b p)) (add_pos p q)
    _ = A*margin*(3/2) := by rw [← f]; unfold margin; ring


theorem approach (u v : V) (e : d u v = A^2) (D : ℝ) (p : margin^2 < D) :
    ∃ x : R, d v (embed x) < D ∧ 3/2 < d u (embed x) := by
  obtain ⟨a,_,b,m⟩ := constants
  have j : margin < Real.sqrt D := by
    nlinarith [Real.sq_sqrt (show 0 ≤ D from (sq_nonneg margin).trans p.le),Real.sqrt_nonneg D]
  obtain ⟨s,h,k⟩ := exists_between j
  let g := fun i l : ℝ => l+s/A*(l-i)
  let y := (g u.1 v.1,g u.2.1 v.2.1,g u.2.2 v.2.2)
  have t : s/A*A = s := div_mul_cancel₀ _ a.ne'
  have l : d v y < D := by
    calc
      _ = (s/A)^2*d u v := by unfold d y g; ring
      _ = s^2 := by rw [e,← mul_pow,t]
      _ < D := by nlinarith [Real.sq_sqrt (show 0 ≤ D from (sq_nonneg margin).trans p.le)]
  have r : 3/2 < d u y := by
    calc
      _ = B^2 := b.symm
      _ < (A+s)^2 := by
        unfold margin at h
        nlinarith [show 0 < B by unfold B; positivity]
      _ = (1+s/A)^2*d u v := by rw [e,← mul_pow,add_mul,one_mul,t]
      _ = _ := by unfold d y g; ring
  have hq : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have hd : DenseRange embed := hq.prodMap (hq.prodMap hq)
  have c (z : V) : Continuous (d z) := by unfold d; fun_prop
  exact hd.exists_mem_open ((isOpen_lt (c v) continuous_const).inter
    (isOpen_lt continuous_const (c u))) ⟨y,l,r⟩

theorem ball : margin^2 < 1/25 := by
  nlinarith [small,constants.2.2.2]

theorem arcUnit (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : energy (arc t) = 1 := by
  rw [energy,show (arc t).2.1 = 0 by rfl]
  simpa using (NativeSlotArcCover.circle t ht).1

theorem guarantee (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (w : W)
    (p : d (direct w) (arc t) ≤ 2-Real.sqrt 2) (x : R)
    (h : d (arc t) (embed x) < margin^2) : works x w := by
  have a := arcUnit t ht
  have j := shifted _ _ (unit w) a
  have l := bound (center (direct w)) _ _ (by linarith only [j,p]) h
  apply decodeOK (adjust x) w
  rw [active _ _ a (h.trans ball),rescaled]
  linarith

theorem fails (w : W) (p : d (direct w) (arc (1-mid)) ≤ 2-Real.sqrt 2)
    (D : ℝ) (h : margin^2 < D) :
    ∃ x : R, d (arc (1-mid)) (embed x) < D ∧ ¬works x w := by
  have a := arcUnit (1-mid) ⟨sub_nonneg.mpr inside.2,sub_le_self _ inside.1⟩
  have o := NativeSlotSelector.options w p
  have z : direct w ≠ direct [] := by
    rw [show direct [] = (1,0,0) by norm_num [direct,image,axisQ,evalQ]]
    rcases o with e|e <;> rw [e] <;> norm_num
  have e : d (center (direct w)) (arc (1-mid)) = A^2 := by
    rw [shifted _ _ (unit w) a,constants.2.1,NativeSlotSelector.points.2]
    rcases o with j|j <;> rw [j] <;> simp only [d,NativeSlotSelector.c] <;>
      linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨x,k,l⟩ := approach _ _ e (min D (1/25)) (lt_min h ball)
  obtain ⟨k₁,k₂⟩ := lt_min_iff.mp k
  refine ⟨x,k₁,?_⟩
  change ¬success (adjust x) w
  rw [criterion _ _ z,active _ _ a k₂,rescaled]
  linarith

theorem sharpOpen (D : ℝ) :
    (∃ select : ℝ → W, ∀ t ∈ Set.Icc (0:ℝ) 1,
      d (direct (select t)) (arc t) ≤ 2-Real.sqrt 2 ∧
      ∀ x : R, d (arc t) (embed x) < D → works x (select t)) ↔ D ≤ margin^2 := by
  constructor
  · rintro ⟨select,h⟩
    by_contra! p
    obtain ⟨a,b⟩ := h (1-mid) ⟨sub_nonneg.mpr inside.2,sub_le_self _ inside.1⟩
    obtain ⟨x,j,k⟩ := fails _ a D p
    exact k (b x j)
  · intro p
    refine ⟨NativeSlotUniform.chooseGate,fun t ht => ⟨NativeSlotSelector.covers t ht,?_⟩⟩
    exact fun x j => guarantee t ht _ (NativeSlotSelector.covers t ht) x (j.trans_le p)

#print axioms sharpOpen
#print axioms guarantee
#print axioms fails
#print axioms approach
#print axioms ball
#print axioms arcUnit
#print axioms constants
#print axioms small
#print axioms shifted
#print axioms active
#print axioms rescaled
#print axioms bound
end
end NativeSlotShrinkLimit
