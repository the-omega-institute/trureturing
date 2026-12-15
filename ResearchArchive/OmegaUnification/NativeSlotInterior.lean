import NativeSlotRawProbe
namespace NativeSlotInterior
open NativeSlotEighteen NativeSlotRawProbe NativeSlotFiniteProbe NativeSlotDirect
open NativeSlotRobustHit NativeSlotIntegerGain NativeSlotIsolatedHit NativeSlotHeightLaw
noncomputable section

def test (k : Fin 18) (v : Vec) := delta (extend v) k

theorem stencil (k : Fin 18) (a : 0 < k.val) (b : k.val < 17) :
    ∃ i j : Fin 18, i ≠ k ∧ j ≠ k ∧ ∀ v : Vec, test k v = v i - 2*v k + v j := by
  let i : Fin 18 := ⟨k.val-1,by omega⟩
  let j : Fin 18 := ⟨k.val+1,by omega⟩
  refine ⟨i,j,by unfold i; intro e; have := congrArg Fin.val e; dsimp at this; omega,
    by unfold j; intro e; have := congrArg Fin.val e; dsimp at this; omega,?_⟩
  intro v
  have l := sample v i
  have u := sample v j
  simp only [i,j,Nat.cast_sub (show 1 ≤ k.val by omega),Nat.cast_add,Nat.cast_one] at l u
  unfold test delta
  rw [l,u,sample]

def Safe (B y h t r : ℝ) (k : Fin 18) :=
  ∀ (c : ℝ) (u v : Vec), |c-full y h| ≤ r*t →
    (∀ i, |u i-traceAt y h i t| ≤ r*t) →
    (∀ i, |v i-traceAt y h i (-t)| ≤ r*t) →
    (rule B (raw t c u v) k ↔ Hit y h k)

theorem interval (B y h t r : ℝ) (pt : 0 < t) (q : 0 ≤ r)
    (k : Fin 18) (a : 0 < k.val) (b : k.val < 17) :
    Safe B y h t r k ↔ ∀ s : ℝ, |s| ≤ 8*r →
      (level B/18 < |test k (probe y h t)+s| ↔ Hit y h k) := by
  obtain ⟨i,j,hi,hj,e⟩ := stencil k a b
  constructor
  · intro ok s hs
    let w (u : ℝ) : Vec := fun m => traceAt y h m u + if m = k then -(s*t/8) else s*t/8
    have l (u : ℝ) (m : Fin 18) : |w u m-traceAt y h m u| ≤ r*t := by
      have z := mul_le_mul_of_nonneg_right hs pt.le
      unfold w
      split <;> simp only [add_sub_cancel_left,abs_neg,abs_div,abs_mul,abs_of_pos pt,
        abs_of_pos (by norm_num : (0:ℝ)<8)] <;> linarith
    have f := ok (full y h) (w t) (w (-t)) (by simp [mul_nonneg q pt.le]) (l t) (l (-t))
    have g : test k (raw t (full y h) (w t) (w (-t))) = test k (probe y h t)+s := by
      rw [e,e]
      simp only [raw,w,hi,hj,ite_false,ite_true,NativeSlotRawProbe.identity]
      field_simp
      ring
    rw [← g]
    exact f
  intro ok c u v _ hu hv
  let w := fun m => u m - traceAt y h m t + (v m - traceAt y h m (-t))
  have l (m) : |w m| ≤ 2*(r*t) := by
    unfold w
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hu m),abs_le.mp (hv m)]
  have g : test k (raw t c u v) - test k (probe y h t) = (w i - 2*w k + w j)/t := by
    rw [e,e]
    simp only [raw,NativeSlotRawProbe.identity,w]
    ring
  have z := ok (test k (raw t c u v) - test k (probe y h t)) (by
    rw [g,abs_div,abs_of_pos pt,div_le_iff₀ pt,abs_le]
    constructor <;> linarith [abs_le.mp (l i),abs_le.mp (l k),abs_le.mp (l j)])
  rw [add_sub_cancel] at z
  exact z

theorem critical (B y h t r : ℝ) (pt : 0 < t) (q : 0 ≤ r)
    (k : Fin 18) (a : 0 < k.val) (b : k.val < 17) (eq : r = level B/144) :
    Safe B y h t r k ↔
      (Hit y h k → level B/9 < |test k (probe y h t)|) ∧
      (¬Hit y h k → test k (probe y h t) = 0) := by
  rw [interval B y h t r pt q k a b]
  generalize test k (probe y h t) = d
  constructor
  · intro ok
    have l := ok (8*r) (abs_of_nonneg (by positivity)).le
    have u := ok (-(8*r)) (by rw [abs_neg,abs_of_nonneg (by positivity)])
    constructor
    · intro hit
      have z := (ok 0 (by rw [abs_zero]; positivity)).mpr hit
      rw [add_zero,lt_abs] at z
      have x := lt_abs.mp (l.mpr hit)
      have y' := lt_abs.mp (u.mpr hit)
      rw [lt_abs]
      rcases z with h|h <;> rcases x with i|i <;> rcases y' with j|j <;> first | left; linarith | right; linarith
    intro miss
    linarith [abs_le.mp (le_of_not_gt (mt l.mp miss)),abs_le.mp (le_of_not_gt (mt u.mp miss))]
  rintro ⟨yes,no⟩ s hs
  by_cases h : Hit y h k
  · refine iff_of_true ?_ h
    have z := yes h
    linarith [abs_le.mp hs,abs_sub_abs_le_abs_sub d (d+s),
      show |d-(d+s)| ≤ 8*r by simpa using hs]
  rw [no h,zero_add]
  exact iff_of_false (by linarith) h

#print axioms interval
#print axioms critical
end
end NativeSlotInterior
