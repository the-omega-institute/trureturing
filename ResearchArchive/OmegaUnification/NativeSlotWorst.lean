import NativeSlotOffset
import NativeSlotStereoGain
namespace NativeSlotWorst
open NativeSlotOffset NativeSlotFirst NativeSlotStereoGain Real Finset
noncomputable section

def spike (t : ℝ) : V := fun i =>
  if i = 0 then 20 + √(21/8)*t else if i = 1 then -(20 + √(21/8)*t) else 0

theorem centered (t : ℝ) : remove (spike t) = spike t := by
  have h : avg (spike t) = 0 := by
    norm_num [avg,spike,Fin.sum_univ_succ]
  funext i
  simp [remove,h]

def d (u v : V) := ∑ i, (u i-v i)^2

theorem along (t s : ℝ) : d (spike t) (spike s) = 21/4*(t-s)^2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21/8)
  unfold d spike
  generalize √(21/8) = a at h ⊢
  norm_num [Fin.sum_univ_succ]
  linear_combination 2*(t-s)^2*h

def goal (x : ℝ) : ℂ := ⟨cos (6*x),sin (6*x)⟩
abbrev I := Set.Icc (0:ℝ) 1

theorem cross (t : I) (x : ℝ) :
    ‖(t.val : ℂ)-goal x‖^2 ≤ 4/21*d (spike t) (data x) := by
  have a : data x 0 ≤ 6 := by
    let z := x+θ 0
    change signal z ≤ 6
    unfold signal
    linarith [neg_one_le_sin z,sin_le_one (2*z),neg_one_le_sin (3*z),
      sin_le_one (4*z),neg_one_le_sin (5*z),sin_le_one (6*z)]
  have b : 20 ≤ spike t 0 := by
    simp [spike,t.property.1]
  have c : (spike t 0-data x 0)^2 ≤ d (spike t) (data x) :=
    single_le_sum (f := fun i => (spike t i-data x i)^2) (fun _ _ => sq_nonneg _) (mem_univ 0)
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [goal,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [sin_sq_add_cos_sq (6*x),mul_nonneg t.property.1
    (show 0 ≤ cos (6*x)+1 by linarith [neg_one_le_cos (6*x)]),
    t.property.2,t.property.1]

def Good (f : V → ℂ) :=
  (∀ x, f (data x) = goal x) ∧
  (∀ u c, f (fun i => u i+c) = f u) ∧
  ∀ u v, ‖f u-f v‖^2 ≤ 4/21*d u v

theorem build : ∃ f, Good f ∧ ∀ t : I, f (spike t) = (t.val : ℂ) := by
  let X : ℝ ⊕ I → V := Sum.elim data (fun t => spike t)
  let Y : ℝ ⊕ I → ℂ := Sum.elim goal (fun t => t.val)
  let A := fun j => WithLp.toLp 2 (X j)
  have e (i j) : ‖A i-A j‖^2 = d (X i) (X j) := by
    simp only [A,d,EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  have b (i j) : ‖Y i-Y j‖^2 ≤ 4/21*‖A i-A j‖^2 := by
    rcases i with x|t <;> rcases j with y|s
    · obtain ⟨g,h,k⟩ := NativeSlotCenter.decoder
      have m := k (A (.inl x)) (A (.inl y))
      change ‖g (WithLp.toLp 2 (data x))-g (WithLp.toLp 2 (data y))‖^2 ≤ _ at m
      unfold data at m
      rw [h,h] at m
      exact m
    · rw [norm_sub_rev,norm_sub_rev (A _),e]
      exact cross s x
    · rw [e]
      exact cross t y
    · rw [e]
      change ‖(t.val : ℂ)-s.val‖^2 ≤ 4/21*d (spike t) (spike s)
      rw [along,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact le_of_eq (by ring)
  obtain ⟨g,h,k⟩ := NativeSlotCenter.extend A Y _ (by norm_num) b
  refine ⟨fun u => g (WithLp.toLp 2 (remove u)),⟨?_,?_,?_⟩,?_⟩
  · intro x
    dsimp only
    rw [show remove (data x) = data x by funext i; simp [remove,zeroMean]]
    exact h (.inl x)
  · intro u c
    dsimp only
    rw [invariant]
  · intro u v
    have m := k (WithLp.toLp 2 (remove u)) (WithLp.toLp 2 (remove v))
    simp only [EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,
      energy] at m
    unfold d
    exact m.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num))
  · intro t
    dsimp only
    rw [centered]
    exact h (.inr t)

open Filter NativeSlotStereo
open scoped Topology

def Gain (f : V → ℂ) (K : ℝ) := ∀ u v,
  gap (f u).re (f u).im (f v).re (f v).im ≤ K*d u v

theorem worst : ∃ f, Good f ∧ IsLeast {K | Gain f K} (16/21) := by
  obtain ⟨f,h,a⟩ := build
  refine ⟨f,h,NativeSlotStereoGain.composite f h.2.2,?_⟩
  intro K k
  have lim : Tendsto (fun t : ℝ => K*(21/4)*(1+t^2)) (𝓝[>] 0) (𝓝 (K*(21/4))) := by
    have l : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((l.pow 2).const_add 1).const_mul (K*(21/4))
  have m : 4 ≤ K*(21/4) := by
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
    change 0 < t at ht
    have j := k (spike t) (spike 0)
    rw [a ⟨t,ht.le,le_of_lt ht'⟩,a ⟨0,le_rfl,zero_le_one⟩,along,chord] at j
    norm_num [den] at j
    have z := (div_le_iff₀ (by positivity)).mp j
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    linarith
  linarith

#print axioms worst
#print axioms build
#print axioms along
#print axioms cross
end
end NativeSlotWorst
