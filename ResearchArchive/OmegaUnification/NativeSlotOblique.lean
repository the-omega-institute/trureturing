import NativeSlotPilotSharp
namespace NativeSlotOblique
open Real Finset NativeSlotOffset NativeSlotFirst NativeSlotSpeed NativeSlotPilotSharp
noncomputable section

def low (i : Fin 18) := -2*cos (θ i.val)
def high (i : Fin 18) := hi i.val
def dot (u v : V) := ∑ i, u i*v i
def cost (v : V) := ∑ i, v i^2
def rem (v : V) (a : ℝ) : V := fun i => v i-a*(low i+high i)

theorem axes : cost low = 36 ∧ cost high = 153 ∧ dot high low = 0 := by
  have a := NativeSlotSpeed.pair 0 1 1 le_rfl le_rfl (by decide)
  have b := orth 0
  norm_num at a b
  have c := moments.1
  simp only [mul_pow,← mul_sum] at c
  unfold cost dot low high
  rw [Fin.sum_univ_eq_sum_range (fun k => (-2*cos (θ k))^2) 18,
    Fin.sum_univ_eq_sum_range (fun k => hi k*(-2*cos (θ k))) 18]
  simp only [mul_pow,mul_left_comm (hi _) (-2:ℝ),← mul_sum,b,mul_zero,← sq] at *
  exact ⟨by linarith,by linarith,trivial⟩

theorem balance (v : V) (a : ℝ) (h : dot v low = 36*a) :
    17*(21*cost v-4*cost (rem v a)) =
      cost (fun i => 17*(v i-a*low i)+4*a*high i) := by
  obtain ⟨l,k,j⟩ := axes
  have t (i : Fin 18) :
      (17*(v i-a*low i)+4*a*high i)^2 =
      17*(21*v i^2-4*(rem v a i)^2) - 714*a*(v i*low i)
      + 357*a^2*low i^2 + 84*a^2*high i^2 := by
    unfold rem
    ring
  unfold dot at h
  unfold cost at *
  simp only [t,sum_add_distrib,sum_sub_distrib,← mul_sum,h,l,k]
  ring

theorem equality (v : V) (a : ℝ) (h : dot v low = 36*a) :
    cost (rem v a) = 21/4*cost v ↔
      ∀ i, 17*(v i-a*low i)+4*a*high i = 0 := by
  have b := balance v a h
  let q := fun i => 17*(v i-a*low i)+4*a*high i
  change 17*(21*cost v-4*cost (rem v a)) = cost q at b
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

theorem fractions :
    cost low / cost (fun i => low i+high i) = 4/21 ∧
    cost (fun i => low i+high i) / cost low = 21/4 := by
  obtain ⟨l,k,j⟩ := axes
  have t : cost (fun i => low i+high i) = 189 := by
    unfold cost
    simp only [low,high,hi]
    convert NativeSlotSpeed.energy 0 using 1
    rw [Fin.sum_univ_eq_sum_range (fun i => (-2*cos (θ i)+(speed (θ i)+2*cos (θ i)))^2) 18]
    apply sum_congr rfl
    intro i _
    rw [add_zero]
    ring
  rw [l,t]
  norm_num

def witness : V := fun i => 21*hi i.val - 17*speed (θ i.val)

theorem sharp : IsLeast {K : ℝ | ∀ v a, dot v low = 36*a →
    cost (rem v a) ≤ K*cost v} (21/4) := by
  constructor
  · intro v a h
    have j := balance v a h
    have l (w : V) : 0 ≤ cost w := sum_nonneg fun _ _ => sq_nonneg _
    linarith [l (fun i => 17*(v i-a*low i)+4*a*high i)]
  · intro K h
    have e : witness = fun i => 4*high i-17*low i := by
      funext i
      unfold witness high hi low
      ring
    have j : dot witness low = 36*(-17) := by
      obtain ⟨a,_,b⟩ := axes
      unfold cost at a
      unfold dot at b ⊢
      rw [e]
      simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,b,← sq,a]
      norm_num
    have t := h witness (-17) j
    have w : cost witness = 12852 := moments.2
    rw [(equality witness (-17) j).mpr (by intro i; rw [e]; ring),w] at t
    linarith

#print axioms sharp
#print axioms fractions
#print axioms equality
#print axioms axes
#print axioms balance
end
end NativeSlotOblique
