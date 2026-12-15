import NativeSlotRepresentatives
namespace NativeSlotDual
open Finset NativeSlotOffset NativeSlotAllAngles NativeSlotRepresentatives
noncomputable section

def perp (S : Set V) : Set V := {w | ∀ z ∈ S, dot w z = 0}
def axis (x : ℝ) : Set V := {v | ∃ a : ℝ, ∀ i, v i = a*T x i}
variable (x : ℝ)

theorem probes (w : V) : w ∈ perp (axis x) ↔ dot w (T x) = 0 := by
  constructor
  · intro h
    exact h _ ⟨1,fun i => (one_mul _).symm⟩
  · rintro h z ⟨a,e⟩
    unfold dot at h ⊢
    simp only [e,mul_left_comm (w _) a,← mul_sum,h,mul_zero]

theorem read (v w : V) (h : w ∈ perp (axis x)) (a : ℝ) :
    dot w (shift x v a) = dot w v := by
  have e := (probes x w).mp h
  unfold dot at e ⊢
  simp only [shift,mul_sub,mul_left_comm (w _) a,sum_sub_distrib,← mul_sum,e,mul_zero,sub_zero]

theorem probe (v : V) : Q x v ∈ perp (axis x) := by
  rw [probes]
  have h := (rates x v (B x v)).2
  rw [sub_self] at h
  change B x (Q x v) = 0 at h
  unfold B at h
  linarith

theorem double : perp (perp (axis x)) = axis x := by
  ext v
  constructor
  · intro h
    have a := h _ (probe x v)
    have b : dot (Q x v) v = 0 := by
      unfold dot at a ⊢
      simpa only [mul_comm] using a
    have c : cost (Q x v) = 0 := by
      have j := read x v _ (probe x v) (B x v)
      rw [b] at j
      change dot (Q x v) (Q x v) = 0 at j
      simpa only [cost,dot,← sq] using j
    refine ⟨B x v,fun i => ?_⟩
    have k : (Q x v i)^2 ≤ cost (Q x v) :=
      single_le_sum (f := fun t => (Q x v t)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have z : Q x v i = 0 := by nlinarith
    exact sub_eq_zero.mp z
  · intro h w hw
    have a := hw v h
    unfold dot at a ⊢
    simpa only [mul_comm] using a

theorem observes (u v : V) :
    (∀ w ∈ perp (axis x), dot w u = dot w v) ↔ P x u = P x v := by
  rw [(classes x u v).2]
  constructor
  · intro h
    have j : u-v ∈ perp (perp (axis x)) := by
      intro w hw
      have a := h w hw
      unfold dot at a ⊢
      simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
      simpa only [mul_comm,sub_eq_zero] using a
    rw [double] at j
    obtain ⟨s,e⟩ := j
    refine ⟨-s,?_⟩
    funext i
    have t := e i
    simp only [Pi.sub_apply] at t
    unfold shift
    linarith
  · rintro ⟨s,rfl⟩ w hw
    exact read x v w hw s

theorem separation (u v : V) :
    dot (Q x (u-v)) u - dot (Q x (u-v)) v = cost (Q x (u-v)) := by
  have h := read x (u-v) _ (probe x (u-v)) (B x (u-v))
  change dot (Q x (u-v)) (Q x (u-v)) = _ at h
  simpa only [dot,cost,Pi.sub_apply,mul_sub,sum_sub_distrib,← sq] using h.symm

#print axioms separation
#print axioms double
#print axioms observes
#print axioms probe
#print axioms read
#print axioms probes
end
end NativeSlotDual
