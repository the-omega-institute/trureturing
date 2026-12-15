import NativeSlotOffset
namespace NativeSlotAllAngles
open Real Finset NativeSlotOffset NativeSlotFirst NativeSlotSpeed
noncomputable section

def low (x : ℝ) (i : Fin 18) := -2*cos (θ i.val+x)
def high (x : ℝ) (i : Fin 18) := speed (θ i.val+x) - low x i
def dot (u v : V) := ∑ i, u i*v i
def cost (v : V) := ∑ i, v i^2
def rem (low high v : V) (a : ℝ) : V := fun i => v i-a*(low i+high i)

theorem axesAt (x : ℝ) : cost (low x) = 36 ∧ cost (high x) = 153 ∧ dot (high x) (low x) = 0 := by
  have h1 := NativeSlotSpeed.pair x 1 1 le_rfl (by decide) (by decide)
  have h2 := NativeSlotSpeed.pair x 1 2 le_rfl (by decide) (by decide)
  have h3 := NativeSlotSpeed.pair x 1 3 le_rfl (by decide) (by decide)
  have h4 := NativeSlotSpeed.pair x 1 4 le_rfl (by decide) (by decide)
  have h5 := NativeSlotSpeed.pair x 1 5 le_rfl (by decide) (by decide)
  have h6 := NativeSlotSpeed.pair x 1 6 le_rfl (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5 h6
  have l : cost (low x) = 36 := by
    unfold cost low
    rw [Fin.sum_univ_eq_sum_range (fun i => (-2*cos (θ i+x))^2) 18]
    simp only [mul_pow,← mul_sum,← sq] at *
    linarith
  have j : dot (high x) (low x) = 0 := by
    unfold dot high low
    rw [Fin.sum_univ_eq_sum_range (fun i => (speed (θ i+x) - -2*cos (θ i+x))*(-2*cos (θ i+x))) 18]
    have expansion (t : ℝ) : (speed t - -2*cos t)*(-2*cos t) =
      -4*(cos t*cos (2*t)) + 4*(cos t*cos (3*t)) - 4*(cos t*cos (4*t)) +
      4*(cos t*cos (5*t)) - 2*(cos t*cos (6*t)) := by unfold speed; ring
    simp only [expansion,sum_add_distrib,sum_sub_distrib,← mul_sum,h2,h3,h4,h5,h6]
    norm_num
  have k := NativeSlotSpeed.energy x
  rw [← Fin.sum_univ_eq_sum_range (fun i => speed (θ i+x)^2) 18] at k
  have e (i : Fin 18) : speed (θ i.val+x)^2 =
      high x i ^2 + 2*(high x i*low x i) + low x i^2 := by unfold high; ring
  unfold dot at j
  unfold cost at l ⊢
  simp only [e,sum_add_distrib,← mul_sum,j,l] at k
  exact ⟨l,by linarith,j⟩

section
variable (low high : V) (axes : cost low = 36 ∧ cost high = 153 ∧ dot high low = 0)
include axes
theorem balance (v : V) (a : ℝ) (h : dot v low = 36*a) :
    17*(21*cost v-4*cost (rem low high v a)) =
      cost (fun i => 17*(v i-a*low i)+4*a*high i) := by
  obtain ⟨l,k,j⟩ := axes
  have t (i : Fin 18) :
      (17*(v i-a*low i)+4*a*high i)^2 =
      17*(21*v i^2-4*(rem low high v a i)^2) - 714*a*(v i*low i)
      + 357*a^2*low i^2 + 84*a^2*high i^2 := by
    unfold rem
    ring
  unfold dot at h
  unfold cost at *
  simp only [t,sum_add_distrib,sum_sub_distrib,← mul_sum,h,l,k]
  ring

theorem equality (v : V) (a : ℝ) (h : dot v low = 36*a) :
    cost (rem low high v a) = 21/4*cost v ↔
      ∀ i, 17*(v i-a*low i)+4*a*high i = 0 := by
  have b := balance low high axes v a h
  let q := fun i => 17*(v i-a*low i)+4*a*high i
  change 17*(21*cost v-4*cost (rem low high v a)) = cost q at b
  constructor
  · intro e i
    have t : cost q = 0 := by linarith
    have j : q i ^ 2 ≤ cost q :=
      single_le_sum (f := fun k => q k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    change q i = 0
    nlinarith
  · intro e
    have t : cost q = 0 := by simp [cost,q,e]
    linarith

theorem witness :
    ∃ v : V, dot v low = 36*(-17) ∧ cost v = 12852 ∧
      cost (rem low high v (-17)) = 21/4*cost v := by
  have eqv := equality low high axes
  obtain ⟨l,k,j⟩ := axes
  let v : V := fun i => 4*high i-17*low i
  unfold cost at l k
  unfold dot at j
  have h : dot v low = 36*(-17) := by
    simp only [dot,v,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,j,← sq,l]
    norm_num
  refine ⟨v,h,?_,(eqv v (-17) h).mpr (by intro i; unfold v; ring)⟩
  have t (i : Fin 18) : v i^2 = 16*high i^2+289*low i^2-136*(high i*low i) := by
    unfold v
    ring
  simp only [cost,t,sum_sub_distrib,sum_add_distrib,← mul_sum,l,k,j]
  norm_num
end

theorem sharp (x : ℝ) : IsLeast {K : ℝ | ∀ v a, dot v (low x) = 36*a →
    cost (rem (low x) (high x) v a) ≤ K*cost v} (21/4) := by
  constructor
  · intro v a h
    have j := balance _ _ (axesAt x) v a h
    have l (w : V) : 0 ≤ cost w := sum_nonneg fun _ _ => sq_nonneg _
    linarith [l (fun i => 17*(v i-a*low x i)+4*a*high x i)]
  · intro K h
    obtain ⟨v,j,c,e⟩ := witness _ _ (axesAt x)
    have t := h v (-17) j
    rw [e,c] at t
    linarith

#print axioms sharp
#print axioms witness
#print axioms balance
#print axioms axesAt
#print axioms equality
end
end NativeSlotAllAngles
