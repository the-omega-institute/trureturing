import NativeSlotWave
import NativeSlotAsymptotic
namespace NativeSlotZero
open Real Filter NativeSlotTail NativeSlotWave NativeSlotQuadratic NativeSlotLag
open NativeSlotAllocation NativeSlotMask NativeSlotAsymptotic
open scoped Topology
noncomputable section

theorem positiveZ : 0 < Z := by
  obtain ⟨t,h,v⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (NativeSlotTail.tail.eventually (lt_mem_nhds (by positivity : (0:ℝ) < 1/(2*π))))).exists
  have p := zero_lt_one.trans h
  have r := (lt_div_iff₀ (log_pos h)).mp v
  rw [zero_mul] at r
  have m : 0 ≤ M t := Finset.sum_nonneg fun _ _ => by positivity
  exact m.trans_lt (sub_pos.mp (pos_of_mul_pos_left r p.le))

theorem uniform : TendstoUniformly (fun t x => F x t) G atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε e
  have h := converges.const_sub Z
  rw [sub_self] at h
  filter_upwards [h.eventually (gt_mem_nhds e)] with t a
  intro x
  rw [Real.dist_eq]
  exact (NativeSlotWave.bound x t).trans_lt a

theorem moving (T x : ℕ → ℝ) (ht : Tendsto T atTop atTop) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n => F (x n) (T n)) atTop (𝓝 Z) := by
  have c : Continuous G := uniform.continuous (Eventually.frequently (Eventually.of_forall fun t => by unfold F; fun_prop))
  have z : G 0 = Z := tendsto_nhds_unique (limit 0)
    (by rw [show F 0 = M by funext t; simp [F,M,NativeSlotShell.mass]]; exact converges)
  have h := c.continuousAt.tendsto.comp hx
  rw [z] at h
  have r := (converges.comp ht).const_sub Z
  rw [sub_self] at r
  have e : Tendsto (fun n => G (x n)-F (x n) (T n)) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs]; exact NativeSlotWave.bound _ _) r
  simpa [Function.comp_def] using h.sub e

def samples (T D : ℕ → ℝ) (n j : ℕ) := F (j*D n) (T n)
def deficit (T D : ℕ → ℝ) (n : ℕ) := -weight (M (T n)) (samples T D n) 6
def zero (T D : ℕ → ℝ) (n : ℕ) :=
  weight (M (T n)) (adjusted (M (T n)) (deficit T D n) (samples T D n)) 0

theorem modes (T D : ℕ → ℝ) (ht : Tendsto T atTop atTop) (hd : Tendsto D atTop (𝓝 0))
    (k : ℤ) :
    Tendsto (fun n => weight (M (T n)) (samples T D n) k) atTop
      (𝓝 (weight Z (fun _ => Z) k)) := by
  have z := converges.comp ht
  have h (j : ℕ) : Tendsto (fun n => samples T D n j) atTop (𝓝 Z) :=
    moving T _ ht (by simpa using hd.const_mul (j:ℝ))
  have hz := positiveZ
  unfold weight row
  refine Tendsto.div (z.add ?_) (z.const_mul 12) (by positivity)
  repeat' first | apply Tendsto.add | apply Tendsto.div_const | apply Tendsto.mul_const | exact h _

theorem small (T D : ℕ → ℝ) (ht : Tendsto T atTop atTop) (hd : Tendsto D atTop (𝓝 0)) :
    Tendsto (deficit T D) atTop (𝓝 0) := by
  have e : weight Z (fun _ => Z) 6 = 0 := by
    norm_num [weight,row,NativeSlotCosine.ev,NativeSlotSpectralOrbit.cos2]
    left
    ring
  have r := (modes T D ht hd 6).neg
  rw [e,neg_zero] at r
  exact r

theorem unit (T D : ℕ → ℝ) (ht : Tendsto T atTop atTop) (hd : Tendsto D atTop (𝓝 0)) :
    Tendsto (zero T D) atTop (𝓝 1) := by
  have e : weight Z (fun _ => Z) 0 = 1 := by
    have := positiveZ
    norm_num [weight,row,NativeSlotCosine.ev,NativeSlotSpectralOrbit.cos2]
    field_simp
    ring
  have r := (modes T D ht hd 0).add ((small T D ht hd).mul_const (row 0 square/6))
  rw [e,zero_mul,add_zero] at r
  apply r.congr'
  filter_upwards [(converges.comp ht).eventually (lt_mem_nhds positiveZ)] with n h
  exact (changeWeight _ _ h _ _).symm

theorem allocated (T D : ℕ → ℝ) (ht : Tendsto T atTop atTop) (hd : Tendsto D atTop (𝓝 0))
    (C : ℝ) (hc : 0 < C) (hs : 15 < C*√C) (hp : ∀ᶠ n in atTop, 0 < deficit T D n) :
    ∀ᶠ n in atTop, ∀ N : Mask,
      let g := deficit T D n
      let p := rate C g
      0 ≤ allocation p g (30*g*(1-2*p)^2/√(p*(1-p))) (zero T D n) N :=
  feasible C hc hs _ _ hp (small T D ht hd) (unit T D ht hd)

#print axioms allocated
#print axioms positiveZ
#print axioms uniform
#print axioms modes
#print axioms small
#print axioms unit
#print axioms moving
end
end NativeSlotZero
