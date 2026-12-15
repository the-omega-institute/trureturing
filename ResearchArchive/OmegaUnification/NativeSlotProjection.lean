import NativeSlotTangent
namespace NativeSlotProjection
open Real Filter Finset NativeSlotFirst NativeSlotSpeed NativeSlotTangent
open scoped Topology
noncomputable section

theorem squeeze (f : ℝ → ℝ) (A B : ℝ)
    (h : ∀ c : ℝ, ∃ g : ℝ → ℝ, Tendsto g (𝓝[≠] 0) (𝓝 (c*A-B)) ∧
      ∀ t, g t ≤ c*f t) :
    Tendsto f (𝓝[≠] 0) (𝓝 A) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let c := (|B|+1)/(A-b)
    have p : 0 < c := div_pos (by positivity) (by linarith)
    obtain ⟨g,l,e⟩ := h c
    have r : c*b < c*A-B := by
      have j : c*(A-b) = |B|+1 := div_mul_cancel₀ _ (by linarith)
      linarith [le_abs_self B]
    filter_upwards [l.eventually (lt_mem_nhds r)] with t ht
    exact lt_of_mul_lt_mul_left (ht.trans_le (e t)) p.le
  · intro b hb
    let c := (|B|+1)/(b-A)
    have p : 0 < c := div_pos (by positivity) (by linarith)
    obtain ⟨g,l,e⟩ := h (-c)
    have r : -c*b < -c*A-B := by
      have j : c*(b-A) = |B|+1 := div_mul_cancel₀ _ (by linarith)
      linarith [le_abs_self B]
    filter_upwards [l.eventually (lt_mem_nhds r)] with t ht
    apply lt_of_mul_lt_mul_left _ p.le
    linarith [ht.trans_le (e t)]

theorem directional (H : V → ℝ) (x : ℝ)
    (e : ∀ t, H (graph t) = sin (6*(t-x)))
    (g : ∀ u v, (H u-H v)^2 ≤ 4/21*∑ i, (u i-v i)^2)
    (u : ℝ → V) (w : V) (h : u 0 = graph x)
    (d : ∀ i, HasDerivAt (fun t => u t i) (w i) 0) :
    HasDerivAt (fun t => H (u t)) (2/63*∑ i, w i*tangent x i) 0 := by
  have energy : ∑ i, tangent x i ^ 2 = 189 := by
    have j := NativeSlotSpeed.energy x
    rw [← Fin.sum_univ_eq_sum_range (fun k => speed (θ k+x)^2) 18] at j
    exact j
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply squeeze _ _ ((1/63)*∑ i, w i^2)
  intro c
  have t : HasDerivAt (fun t : ℝ => x+c*t) c 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul c).const_add x)
  have j (i : Fin 18) : HasDerivAt (fun y => u y i-graph (x+c*y) i)
      (w i-tangent x i*c) 0 := by
    have b := (derivative (θ i.val+(x+c*0))).comp 0 (t.const_add (θ i.val))
    simp only [mul_zero,add_zero] at b
    exact (d i).sub b
  have a := hasDerivAt_iff_tendsto_slope_zero.mp
    (((hasDerivAt_id' (0:ℝ)).const_mul (6*c)).sin)
  have b := tendsto_finsetSum univ (fun i _ =>
    ((hasDerivAt_iff_tendsto_slope_zero.mp (j i)).pow 2))
  have r := ((a.const_mul c).sub_const (3*c^2)).sub (b.const_mul (1/63))
  simp only [zero_add,mul_zero,cos_zero,one_mul,sin_zero,sub_zero,h,add_zero,sub_self,
    smul_eq_mul,mul_pow,← mul_sum] at r
  have val : c*(6*c*1)-3*c^2-1/63*(∑ i, (w i-tangent x i*c)^2) =
      c*(2/63*∑ i, w i*tangent x i)-1/63*(∑ i, w i^2) := by
    have z (i : Fin 18) : (w i-tangent x i*c)^2 =
        w i^2-2*c*(w i*tangent x i)+c^2*tangent x i^2 := by ring
    simp only [z,sum_add_distrib,sum_sub_distrib,← mul_sum,energy]
    ring
  rw [val] at r
  refine ⟨_,r,?_⟩
  intro y
  simp only [zero_add,h,e,sub_self,mul_zero,sin_zero,sub_zero,smul_eq_mul]
  have l := mul_le_mul_of_nonneg_left (g (u y) (graph (x+c*y))) (sq_nonneg y⁻¹)
  rw [e,show 6*(x+c*y-x) = 6*c*y by ring] at l
  nlinarith only [l,sq_nonneg (y⁻¹*(H (u y)-sin (6*c*y))+6*c)]

variable (F G : V → ℝ) (x : ℝ)
    (e : ∀ t, F (graph t) = sin (6*t) ∧ G (graph t) = cos (6*t))
    (g : ∀ u v, (F u-F v)^2+(G u-G v)^2 ≤ 4/21*∑ i, (u i-v i)^2)
    (u : ℝ → V) (w : V) (h : u 0 = graph x)
    (d : ∀ i, HasDerivAt (fun t => u t i) (w i) 0)
include e g h d

theorem projected :
    HasDerivAt (fun t => F (u t)*cos (6*x)-G (u t)*sin (6*x))
      (2/63*∑ i, w i*tangent x i) 0 := by
  apply directional (fun v => F v*cos (6*x)-G v*sin (6*x)) x _ _ u w h d
  · intro t
    rw [(e t).1,(e t).2,mul_sub,sin_sub]
  intro v z
  refine le_trans ?_ (g v z)
  have r := sq_nonneg ((F v-F z)*sin (6*x)+(G v-G z)*cos (6*x))
  have s := congrArg (fun y : ℝ => ((F v-F z)^2+(G v-G z)^2)*y) (sin_sq_add_cos_sq (6*x))
  nlinarith only [s,r]

theorem orthogonal (perp : ∑ i, w i*tangent x i = 0) :
    HasDerivAt (fun t => F (u t)*cos (6*x)-G (u t)*sin (6*x)) 0 0 := by
  simpa only [perp,mul_zero] using projected F G x e g u w h d

#print axioms projected
#print axioms orthogonal
#print axioms directional
#print axioms squeeze
end
end NativeSlotProjection
