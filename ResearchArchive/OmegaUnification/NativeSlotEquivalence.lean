import NativeSlotAngle
namespace NativeSlotEquivalence
open Real NativeSlotTangent NativeSlotAngle Finset
noncomputable section

def dot (x : ℝ) (w : V) := ∑ i, w i*tangent x i
def proj (x : ℝ) (w : V) : V := fun i => dot x w/189*tangent x i
def cost (w : V) := ∑ i, w i^2

theorem retains (x : ℝ) (w : V) : dot x (proj x w) = dot x w := by
  have h : ∑ i, tangent x i ^ 2 = 189 := by
    have j := NativeSlotSpeed.energy x
    rw [← Fin.sum_univ_eq_sum_range (fun k => NativeSlotSpeed.speed (NativeSlotFirst.θ k+x)^2) 18] at j
    exact j
  simp only [dot,proj,mul_assoc,← sq,← mul_sum,h]
  ring

theorem twice (x : ℝ) (w : V) : proj x (proj x w) = proj x w := by
  funext i
  simp only [proj,retains]

theorem same (x : ℝ) (w v : V) : proj x w = proj x v ↔ dot x (w-v) = 0 := by
  have e : dot x (w-v) = dot x w-dot x v := by
    simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [e,sub_eq_zero]
  constructor
  · intro h
    rw [← retains x w,h,retains]
  · intro h
    funext i
    simp only [proj,h]

theorem split (x : ℝ) (w : V) :
    cost w = cost (proj x w)+cost (w-proj x w) := by
  have e := (same x w (proj x w)).mp (twice x w).symm
  have h : ∑ i, (w-proj x w) i*proj x w i = 0 := by
    convert congrArg (fun a : ℝ => dot x w/189*a) e using 1
    · unfold dot
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold proj dot
      ring
    · ring
  have j (i : Fin 18) : w i^2 = proj x w i^2 + (w-proj x w) i^2 +
      2*((w-proj x w) i*proj x w i) := by rw [Pi.sub_apply]; ring
  unfold cost
  conv_lhs => enter [2,i]; rw [j i]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,h,mul_zero,add_zero]

theorem minimum (x : ℝ) (w v : V) (h : proj x v = proj x w) :
    cost (proj x w) ≤ cost v ∧ (cost (proj x w) = cost v ↔ v = proj x w) := by
  rw [← h]
  have a := split x v
  have p : 0 ≤ cost (v-proj x v) := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith,?_⟩
  constructor
  · intro e
    have z : cost (v-proj x v) = 0 := by linarith
    apply sub_eq_zero.mp
    funext i
    have b := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((v-proj x v) j))).mp z i
      (mem_univ _)
    simpa using b
  · intro e
    exact congrArg cost e.symm

theorem equivalent (F G : V → ℝ) (x : ℝ)
    (e : ∀ t, F (graph t) = sin (6*t) ∧ G (graph t) = cos (6*t))
    (g : ∀ u v, (F u-F v)^2+(G u-G v)^2 ≤ 4/21*∑ i, (u i-v i)^2)
    (u v : ℝ → V) (w z : V) (h : u 0 = graph x) (k : v 0 = graph x)
    (d : ∀ i, HasDerivAt (fun t => u t i) (w i) 0)
    (r : ∀ i, HasDerivAt (fun t => v t i) (z i) 0) :
    deriv (fun t => phase F G x (u t)) 0 = deriv (fun t => phase F G x (v t)) 0 ↔
      proj x w = proj x z := by
  rw [(localPhase F G x e g u w h d).2.deriv,(localPhase F G x e g v z k r).2.deriv,same]
  simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
  constructor <;> intro a <;> linarith

#print axioms minimum
#print axioms equivalent
#print axioms retains
#print axioms twice
#print axioms same
#print axioms split
end
end NativeSlotEquivalence
