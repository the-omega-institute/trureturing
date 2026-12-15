import NativeSlotAllAngles
namespace NativeSlotRepresentatives
open Finset NativeSlotOffset NativeSlotAllAngles
noncomputable section
variable (x : ℝ)
def T : V := fun i => low x i + high x i
def shift (v : V) (s : ℝ) : V := fun i => v i - s*T x i
def A (v : V) := dot v (low x)/36
def B (v : V) := dot v (T x)/189
def P (v : V) := shift x v (A x v)
def Q (v : V) := shift x v (B x v)

theorem scale : dot (T x) (low x) = 36 ∧ cost (T x) = 189 := by
  obtain ⟨l,k,j⟩ := axesAt x
  unfold cost at l k
  unfold dot at j
  simp only [T,cost,dot,add_mul,add_sq,sum_add_distrib,← sq,l,k,j]
  have m : (∑ i, 2*low x i*high x i) = 0 := by
    simp only [mul_assoc,← mul_sum,mul_comm (low x _) (high x _),j,mul_zero]
  norm_num [m]

theorem rates (v : V) (s : ℝ) :
    A x (shift x v s) = A x v - s ∧ B x (shift x v s) = B x v - s := by
  obtain ⟨a,b⟩ := scale x
  unfold dot at a
  unfold cost at b
  simp only [A,B,dot,shift,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,a,← sq,b]
  constructor <;> ring

theorem stable (v : V) (s : ℝ) :
    P x (shift x v s) = P x v ∧ Q x (shift x v s) = Q x v := by
  rw [P,P,Q,Q,(rates x v s).1,(rates x v s).2]
  constructor <;> funext i <;> unfold shift <;> ring

theorem compose (v : V) :
    P x (Q x v) = P x v ∧ Q x (P x v) = Q x v :=
  ⟨(stable x v (B x v)).1,(stable x v (A x v)).2⟩

theorem classes (u v : V) :
    (P x u = P x v ↔ Q x u = Q x v) ∧
    (P x u = P x v ↔ ∃ s, u = shift x v s) := by
  constructor
  · constructor
    · intro h
      rw [← (compose x u).2,h,(compose x v).2]
    · intro h
      rw [← (compose x u).1,h,(compose x v).1]
  · constructor
    · intro h
      refine ⟨A x v-A x u,?_⟩
      funext i
      have e := congrFun h i
      unfold P shift at e
      unfold shift
      linarith
    · rintro ⟨s,rfl⟩
      exact (stable x v s).1

theorem energy (v : V) (s : ℝ) :
    cost (shift x v s) = cost (Q x v) + 189*(s-B x v)^2 := by
  have e (t : ℝ) : cost (shift x v t) =
      cost v - 2*t*dot v (T x) + t^2*cost (T x) := by
    have m (i : Fin 18) : shift x v t i ^ 2 =
        v i^2 - 2*t*(v i*T x i) + t^2*T x i^2 := by unfold shift; ring
    simp only [cost,dot,m,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [Q,e,e,(scale x).2,B]
  ring

theorem minimum (v : V) (s : ℝ) :
    cost (Q x v) ≤ cost (shift x v s) ∧
    (cost (shift x v s) = cost (Q x v) ↔ s = B x v) := by
  rw [energy]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · simp [sub_eq_zero]

theorem distinct : P x (high x) ≠ Q x (high x) := by
  have a : A x (high x) = 0 := by rw [A,(axesAt x).2.2]; norm_num
  have b : B x (high x) = 153/189 := by
    obtain ⟨_,k,j⟩ := axesAt x
    unfold cost at k
    unfold dot at j
    simp only [B,T,dot,mul_add,sum_add_distrib,← sq,j,k,zero_add]
  intro e
  have m := (minimum x (high x) (A x (high x))).2.mp (congrArg cost e)
  rw [a,b] at m
  norm_num at m

#print axioms minimum
#print axioms distinct
#print axioms classes
#print axioms energy
#print axioms compose
end
end NativeSlotRepresentatives
