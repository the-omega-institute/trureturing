import NativePrimeAnalytic
import Mathlib.Analysis.Analytic.IsolatedZeros
namespace NativePrimeFactor
open NativePrimeAnalytic NativePrimeInvariant NativePrimeOrderNoise NativePrimeSignedOrder
open NativeHopfRigidity NativeHopfStability Quaternion Real Filter Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def sweep (z s t : ℝ) := joinQ (√2*cos z*cos s) (√2*cos z*sin s)
  (√2*sin z*cos t) (√2*sin z*sin t)

theorem chart (m s t : ℝ) (hm : |m| ≤ 1) :
    sweep (arccos m/2) s t = torus m s t := by
  obtain ⟨l,r⟩ := abs_le.mp hm
  have a := arccos_nonneg m
  have b := arccos_le_pi m
  have c := cos_two_mul (arccos m/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_arccos l r] at c
  have p := cos_nonneg_of_mem_Icc (show arccos m/2 ∈ Set.Icc (-(π/2)) (π/2) by
    constructor <;> linarith [pi_pos])
  have q := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ arccos m/2 by linarith) (by linarith)
  have u : √2*cos (arccos m/2) = √(1+m) := by
    rw [← sqrt_sq (show 0 ≤ √2*cos (arccos m/2) by positivity),mul_pow,sq_sqrt (by norm_num)]
    congr 1
    linarith
  have v : √2*sin (arccos m/2) = √(1-m) := by
    rw [← sqrt_sq (show 0 ≤ √2*sin (arccos m/2) by positivity),mul_pow,sq_sqrt (by norm_num)]
    congr 1
    linarith [sin_sq_add_cos_sq (arccos m/2)]
  rw [sweep,torus,u,v]

theorem regularSweep (s t z : ℝ) :
    AnalyticAt ℝ (fun w => obs (sweep w s t)) z := by
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i <;> simp [obs,sweep,joinQ,tag,leftRead,rightRead,H,axis] <;> fun_prop

theorem propagate (F : (Fin 5 → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ F Set.univ)
    (m : ℕ → ℝ) (hm : Tendsto m atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, m n ≠ 0 ∧ |m n| ≤ 1 ∧
      ∃ k : ℝ, ∀ p : Q, normSq p = 1 → tag p = m n → F (obs p) = k)
    (s t z : ℝ) : F (obs (sweep z s t)) = F (obs (sweep z 0 0)) := by
  have reg (a b : ℝ) : AnalyticOnNhd ℝ (fun w => F (obs (sweep w a b))) Set.univ :=
    fun w _ => (hf _ (Set.mem_univ _)).comp (regularSweep a b w)
  have ev : ∃ᶠ w in 𝓝[≠] (arccos 0/2), F (obs (sweep w s t)) = F (obs (sweep w 0 0)) := by
    by_contra! bad
    have l : Tendsto (fun n => arccos (m n)/2) atTop (𝓝 (arccos 0/2)) :=
      ((continuous_arccos.tendsto _).comp hm).div_const 2
    have d : Tendsto (fun n => arccos (m n)/2) atTop (𝓝[≠] (arccos 0/2)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨l,?_⟩
      filter_upwards [h] with n a
      change arccos (m n)/2 ≠ arccos 0/2
      intro e
      obtain ⟨u,v⟩ := abs_le.mp a.2.1
      apply a.1
      have b := congrArg cos (show arccos (m n) = arccos 0 by linarith)
      rwa [cos_arccos u v,cos_arccos (by norm_num : -(1:ℝ) ≤ 0) (by norm_num)] at b
    obtain ⟨n,⟨_,b,k,e⟩,ne⟩ := (h.and (d.eventually bad)).exists
    apply ne
    rw [chart _ _ _ b,chart _ _ _ b]
    exact (e _ (level _ s t b).1 (level _ s t b).2).trans
      (e _ (level _ 0 0 b).1 (level _ 0 0 b).2).symm
  exact (reg s t).eqOn_of_preconnected_of_frequently_eq (reg 0 0)
    isPreconnected_univ (Set.mem_univ _) ev (Set.mem_univ z)

theorem bound (q : Q) (hq : normSq q = 1) : |tag q| ≤ 1 := by
  simp [tag,H,axis,abs_le]
  rw [normSq_def'] at hq
  constructor <;> linarith [sq_nonneg (q.re+q.imK),sq_nonneg (q.re-q.imK),
    sq_nonneg (q.imI+q.imJ),sq_nonneg (q.imI-q.imJ)]

def line (m : ℝ) : Fin 5 → ℝ := ![m,0,0,0,0]

theorem base (m : ℝ) (hm : |m| ≤ 1) : obs (torus m 0 0) = line m := by
  funext i
  fin_cases i
  · exact (level m 0 0 hm).2
  all_goals simp [obs,torus,joinQ,leftRead,rightRead,H,axis,line]

theorem factor (F : (Fin 5 → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ F Set.univ)
    (x y : ℕ → ℝ) (hm : Tendsto (fun n => mid (x n) (y n)) atTop (𝓝 0))
    (hxy : ∀ᶠ n in atTop, |x n| ≤ 1/4 ∧ |y n| ≤ 1/4 ∧ x n ≠ 0 ∧ y n ≠ 0) :
    (∀ᶠ n in atTop, ∃ k : ℝ, ∀ p : Q, fits (x n) (y n) |mid (x n) (y n)| p →
      F (obs p) = k) ↔
    (∀ p : Q, normSq p = 1 → F (obs p) = F (line (tag p))) := by
  constructor
  · intro h p hp
    obtain ⟨s,t,e⟩ := cover p hp _ rfl
    have b := bound p hp
    have g : ∀ᶠ n in atTop, mid (x n) (y n) ≠ 0 ∧ |mid (x n) (y n)| ≤ 1 ∧
        ∃ k : ℝ, ∀ q : Q, normSq q = 1 → tag q = mid (x n) (y n) → F (obs q) = k := by
      filter_upwards [hxy,h,hm.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))]
        with n a u v
      obtain ⟨hx,hy,nx,ny⟩ := a
      obtain ⟨k,hk⟩ := u
      refine ⟨?_,le_of_lt v,k,(extension _ _ hx hy nx ny F hf k).mp hk⟩
      exact div_ne_zero (mul_ne_zero (mt (zero _ (by linarith : |x n| ≤ 1/2)).mp nx)
        (mt (zero _ (by linarith : |y n| ≤ 1/2)).mp ny)) (by norm_num)
    have u := propagate F hf _ hm g s t (arccos (tag p)/2)
    rwa [chart _ _ _ b,chart _ _ _ b,e,base _ b] at u
  · intro h
    filter_upwards with n
    refine ⟨F (line (mid (x n) (y n))),fun p hp => ?_⟩
    rw [h p hp.1,lock hp]

#print axioms factor
#print axioms propagate
#print axioms chart
end
end NativePrimeFactor
