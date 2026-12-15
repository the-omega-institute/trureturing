import NativeSlotSpeed
namespace NativeSlotTangent
open Real Filter Finset NativeSlotFirst NativeSlotSpeed
open scoped Topology
noncomputable section
abbrev V := Fin 18 → ℝ

def graph (x : ℝ) : V := fun i => signal (θ i.val+x)
def tangent (x : ℝ) : V := fun i => speed (θ i.val+x)

theorem compare (u v : ℝ → V) (P Q : ℝ → ℝ) (a b : ℝ) (w : V)
    (h : ∀ t, P t ^ 2 + Q t ^ 2 ≤ 4/21 * ∑ i, (u t i-v t i)^2)
    (e : u 0 = v 0) (p : P 0 = 0) (q : Q 0 = 0)
    (hp : HasDerivAt P a 0) (hq : HasDerivAt Q b 0)
    (d : ∀ i, HasDerivAt (fun t => u t i-v t i) (w i) 0) :
    a^2 + b^2 ≤ 4/21 * ∑ i, w i ^ 2 := by
  have l := (hp.tendsto_slope_zero_right.pow 2).add (hq.tendsto_slope_zero_right.pow 2)
  have r := (tendsto_finsetSum univ (fun i _ => (d i).tendsto_slope_zero_right.pow 2)).const_mul (4/21)
  apply le_of_tendsto_of_tendsto l r
  filter_upwards with t
  simp only [zero_add,e,p,q,sub_self,sub_zero,smul_eq_mul,mul_pow,← mul_add,← mul_sum]
  rw [mul_left_comm (4/21 : ℝ)]
  exact mul_le_mul_of_nonneg_left (h t) (sq_nonneg _)

theorem forced (F G : V → ℝ) (x : ℝ)
    (e : ∀ t, F (graph t) = sin (6*t) ∧ G (graph t) = cos (6*t))
    (g : ∀ u v, (F u-F v)^2+(G u-G v)^2 ≤ 4/21*∑ i, (u i-v i)^2)
    (u : ℝ → V) (w : V) (a b : ℝ) (h : u 0 = graph x)
    (d : ∀ i, HasDerivAt (fun t => u t i) (w i) 0)
    (p : HasDerivAt (fun t => F (u t)) a 0) (q : HasDerivAt (fun t => G (u t)) b 0) :
    a*cos (6*x)-b*sin (6*x) = 2/63*∑ i, w i*tangent x i := by
  have energy : ∑ i, tangent x i ^ 2 = 189 := by
    have j := NativeSlotSpeed.energy x
    rw [← Fin.sum_univ_eq_sum_range (fun k => speed (θ k+x)^2) 18] at j
    exact j
  have bound (c : ℝ) :
      (a-cos (6*x)*(6*c))^2+(b- -sin (6*x)*(6*c))^2 ≤
        4/21 * ∑ i, (w i - tangent x i*c)^2 := by
    have t : HasDerivAt (fun t : ℝ => x+c*t) c 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul c).const_add x)
        |>.congr_of_eventuallyEq (f₁ := fun t => x+c*t) (Eventually.of_forall fun t => by dsimp)
    apply compare u (fun t => graph (x+c*t))
      (fun t => F (u t)-sin (6*(x+c*t))) (fun t => G (u t)-cos (6*(x+c*t)))
    · intro y
      simpa only [(e _).1,(e _).2] using g (u y) (graph (x+c*y))
    · simpa using h
    · simp [h,(e x).1]
    · simp [h,(e x).2]
    · have hp := p.sub (t.const_mul 6).sin
      simp only [mul_zero,add_zero] at hp
      exact hp
    · have hq := q.sub (t.const_mul 6).cos
      simp only [mul_zero,add_zero] at hq
      exact hq
    · intro i
      have j := (derivative (θ i.val+(x+c*0))).comp 0 (t.const_add (θ i.val))
      simp only [mul_zero,add_zero] at j
      exact (d i).sub j
  have v (c : ℝ) :
      c*(4/21*(∑ i, w i*tangent x i) - 6*(a*cos (6*x)-b*sin (6*x))) ≤
      2/21*(∑ i, w i^2) := by
    have r := bound c
    have j (i : Fin 18) : (w i - tangent x i*c)^2 =
        w i^2 - 2*c*(w i*tangent x i) + c^2*tangent x i^2 := by ring
    simp only [j,sum_add_distrib,sum_sub_distrib,← mul_sum,energy] at r
    nlinarith only [r,sq_nonneg a,sq_nonneg b,
      congrArg (fun z : ℝ => c^2*z) (sin_sq_add_cos_sq (6*x))]
  have zero (y B : ℝ) (hy : ∀ c : ℝ, c*y ≤ B) : y = 0 := by
    by_contra z
    have j := hy ((B+1)/y)
    rw [div_mul_cancel₀ _ z] at j
    linarith
  linarith [zero _ _ v]

theorem orthogonal (F G : V → ℝ) (x : ℝ)
    (e : ∀ t, F (graph t) = sin (6*t) ∧ G (graph t) = cos (6*t))
    (g : ∀ u v, (F u-F v)^2+(G u-G v)^2 ≤ 4/21*∑ i, (u i-v i)^2)
    (u : ℝ → V) (w : V) (a b : ℝ) (h : u 0 = graph x)
    (d : ∀ i, HasDerivAt (fun t => u t i) (w i) 0)
    (p : HasDerivAt (fun t => F (u t)) a 0) (q : HasDerivAt (fun t => G (u t)) b 0) 
    (perp : ∑ i, w i*tangent x i = 0) :
    a*cos (6*x)-b*sin (6*x) = 0 := by
  rw [forced F G x e g u w a b h d p q,perp,mul_zero]

#print axioms orthogonal
#print axioms forced

#print axioms compare
end
end NativeSlotTangent
