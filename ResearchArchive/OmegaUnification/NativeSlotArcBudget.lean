import NativeSlotArcExact
namespace NativeSlotArcBudget
open NativeSlotRational NativeSlotFiber NativeSlotJoint NativeSlotSearch NativeSlotArcExact
noncomputable section

def A := Real.sqrt (2-Real.sqrt 2)
def B := Real.sqrt (2/3)
def margin := B-A

theorem constants : 0 < A ∧ A^2 = 2-Real.sqrt 2 ∧ B^2 = 2/3 ∧ 0 < margin := by
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have p : 0 < 2-Real.sqrt 2 := by nlinarith
  have a : A^2 = 2-Real.sqrt 2 := Real.sq_sqrt p.le
  have b : B^2 = 2/3 := Real.sq_sqrt (by norm_num)
  have u : 0 < A := Real.sqrt_pos.mpr p
  have v : 0 < B := by unfold B; positivity
  refine ⟨u,a,b,?_⟩
  unfold margin
  have l : (4:ℝ)/3 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ A-B by linarith) (show 0 ≤ A+B by linarith)]

theorem bound (u v x : V) (a : d u v ≤ 2-Real.sqrt 2)
    (b : d v x < margin^2) : d u x < 2/3 := by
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
    _ = A*margin*(2/3) := by rw [← f]; unfold margin; ring

theorem adverse (u : V) (h : 2-Real.sqrt 2 ≤ d u (arc mid)) :
    ∃ x, d (arc mid) x = margin^2 ∧ 2/3 ≤ d u x := by
  obtain ⟨p,e,f,q⟩ := constants
  let v := arc mid
  let R := Real.sqrt (d u v)
  have a : A^2 ≤ d u v := e.le.trans h
  have b : R^2 = d u v := Real.sq_sqrt ((sq_nonneg A).trans a)
  have n : 0 ≤ R := Real.sqrt_nonneg _
  have j : A ≤ R := by nlinarith
  have r := p.trans_le j
  let k := margin/R
  let g := fun i l : ℝ => l+k*(l-i)
  refine ⟨(g u.1 v.1,g u.2.1 v.2.1,g u.2.2 v.2.2),?_,?_⟩
  · change d v _ = _
    calc
      _ = k^2*d u v := by unfold d g; ring
      _ = margin^2 := by rw [← b,← mul_pow,show k*R = margin from div_mul_cancel₀ _ r.ne']
  · have c : B ≤ R+margin := by unfold margin; linarith
    calc
      _ = B^2 := f.symm
      _ ≤ (R+margin)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) c 2
      _ = (1+k)^2*d u v := by
        rw [← b,← mul_pow,add_mul,one_mul,show k*R = margin from div_mul_cancel₀ _ r.ne']
      _ = _ := by unfold d g; ring

theorem exactBudget (D : ℝ) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ w : List Gate, ∀ x : V,
      d (arc t) x ≤ D → d (direct w) x < 2/3) ↔ D < margin^2 := by
  constructor
  · intro h
    obtain ⟨w,k⟩ := h mid inside
    obtain ⟨x,e,b⟩ := adverse _ (lower w)
    by_contra! p
    exact (k x (e.le.trans p)).not_ge b
  · intro p t ht
    obtain ⟨w,_,a⟩ := upper t ht
    exact ⟨w,fun x j => bound _ _ _ a (j.trans_lt p)⟩

theorem decode (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w : List Gate, w.length ≤ 1 ∧ ∀ x : R, d (arc t) (embed x) < margin^2 →
      let v := decodeWord x (encode x w)
      evalQ w = evalQ v ∨ evalQ w = -evalQ v := by
  obtain ⟨w,h,a⟩ := upper t ht
  exact ⟨w,h,fun x j => decodeOK x w (bound _ _ _ a j)⟩

#print axioms exactBudget
#print axioms decode
#print axioms constants
#print axioms bound
#print axioms adverse
end
end NativeSlotArcBudget
