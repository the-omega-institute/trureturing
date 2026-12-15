import NativeSlotSuffix
namespace NativeSlotMargin
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSuffix
open NativeSlotGate (units step invariant)
noncomputable section

def obs (w : List Gate) := image (evalQ (63 :: w))
def scalar (a b c : ℝ) (w : List Gate) :=
  a*(obs w).1+b*(obs w).2.1+c*(obs w).2.2

theorem total (w : List Gate) :
    ((obs w).1+(obs w).2.1+(obs w).2.2)^2 = 1 := by
  have check : ∀ q ∈ units, let v := view q
    (v.1+v.2.1+v.2.2)^2 = 16 := by decide +kernel
  unfold obs
  rw [read]
  have h := check (state (63 :: w)) (invariant _)
  generalize view (state (63 :: w)) = v at h ⊢
  rcases v with ⟨a,b,c⟩
  simp only [scale] at h ⊢
  have j : ((a:ℝ)+b+c)^2 = 16 := by exact_mod_cast h
  linarith

def r := Real.sqrt (1/3)
theorem rsq : r^2 = 1/3 := Real.sq_sqrt (by norm_num)

theorem balanced (w : List Gate) : (scalar r r r w)^2 = 1/3 := by
  unfold scalar
  rw [← mul_add,← mul_add,mul_pow,total,rsq,mul_one]

theorem upper (a b c m : ℝ) (n : a^2+b^2+c^2 = 1)
    (h : ∀ w, m ≤ (scalar a b c w)^2) : m ≤ 1/3 := by
  have x := h []
  have y := h [1]
  have z := h [8]
  simp only [scalar,obs,read] at x y z
  rw [show view (state [63]) = (4,0,0) by decide] at x
  rw [show view (state [63,1]) = (0,0,-4) by decide] at y
  rw [show view (state [63,8]) = (0,-4,0) by decide] at z
  norm_num [scale] at x y z
  linarith

theorem optimal : IsGreatest {m : ℝ | ∃ a b c : ℝ, a^2+b^2+c^2 = 1 ∧
    ∀ w, m ≤ (scalar a b c w)^2} (1/3) := by
  refine ⟨⟨r,r,r,by linarith [rsq],fun w => (balanced w).ge⟩,?_⟩
  rintro m ⟨a,b,c,n,h⟩
  exact upper a b c m n h

theorem robust (w : List Gate) (e : ℝ) (h : |e| < r) :
    0 < scalar r r r w + e ↔ signBit (state w) = true := by
  have p : 0 < r := by unfold r; positivity
  have l : 0 < scalar r r r w ↔ signBit (state w) = true := by
    rw [bit,scalar,← mul_add,← mul_add,mul_pos_iff_of_pos_left p]
    rfl
  rw [← l]
  have j := abs_lt.mp h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((balanced w).trans rsq.symm) with a|a
  · constructor <;> intro _ <;> linarith
  · constructor <;> intro _ <;> linarith

theorem boundary :
    ∃ e : ℝ, |e| = r ∧ signBit (state []) = true ∧ scalar r r r [] + e = 0 := by
  refine ⟨-r,by rw [abs_neg,abs_of_nonneg (show 0 ≤ r by unfold r; positivity)],by decide,?_⟩
  simp only [scalar,obs,read]
  rw [show view (state [63]) = (4,0,0) by decide]
  norm_num [scale]

#print axioms boundary
#print axioms total
#print axioms rsq
#print axioms balanced
#print axioms upper
#print axioms optimal
#print axioms robust
end
end NativeSlotMargin
