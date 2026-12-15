import NativePrimeLinearTag
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
namespace NativePrimeAnalytic
open NativePrimeMany NativePrimeInvariant NativePrimeOrderNoise NativePrimeSigned
open NativePrimeSignedOrder NativeHopfOrderPeak NativeHopfRigidity NativeHopfStability
open NativePrimeLinearTag Quaternion Real Filter Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def joinQ (a b c d : ℝ) : Q := ⟨(a+c)/2,(b+d)/2,(b-d)/2,(c-a)/2⟩
def torus (m s t : ℝ) := joinQ (√(1+m)*cos s) (√(1+m)*sin s)
  (√(1-m)*cos t) (√(1-m)*sin t)

theorem polar (a b : ℝ) :
    ∃ t : ℝ, √(a^2+b^2)*cos t = a ∧ √(a^2+b^2)*sin t = b := by
  let z : ℂ := ⟨a,b⟩
  have e : √(a^2+b^2) = ‖z‖ := by
    rw [Complex.norm_def]
    simp [z,Complex.normSq_apply,sq]
  rw [e]
  exact ⟨z.arg,Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩

theorem cover (q : Q) (hq : normSq q = 1) (m : ℝ) (hm : tag q = m) :
    ∃ s t, torus m s t = q := by
  obtain ⟨s,a,b⟩ := polar (q.re-q.imK) (q.imI+q.imJ)
  obtain ⟨t,c,d⟩ := polar (q.re+q.imK) (q.imI-q.imJ)
  simp [tag,H,axis] at hm
  rw [normSq_def'] at hq
  rw [show (q.re-q.imK)^2+(q.imI+q.imJ)^2 = 1+m by linarith] at a b
  rw [show (q.re+q.imK)^2+(q.imI-q.imJ)^2 = 1-m by linarith] at c d
  refine ⟨s,t,?_⟩
  rw [torus,a,b,c,d]
  ext <;> simp [joinQ]

theorem level (m s t : ℝ) (h : |m| ≤ 1) :
    normSq (torus m s t) = 1 ∧ tag (torus m s t) = m := by
  obtain ⟨l,r⟩ := abs_le.mp h
  have c (z x : ℝ) (hz : 0 ≤ z) :
      (√z*cos x)^2+(√z*sin x)^2 = z := by
    rw [mul_pow,mul_pow,sq_sqrt hz,← mul_add,cos_sq_add_sin_sq,mul_one]
  have a := c (1+m) s (by linarith)
  have b := c (1-m) t (by linarith)
  simp [tag,torus,joinQ,H,axis,normSq_def']
  constructor <;> linarith

def curve (m a b c d t : ℝ) := torus m (a+t*(c-a)) (b+t*(d-b))

theorem regular (m a b c d t : ℝ) :
    AnalyticAt ℝ (fun z => obs (curve m a b c d z)) t := by
  rw [analyticAt_pi_iff]
  intro i
  fin_cases i <;> simp [obs,curve,torus,joinQ,tag,leftRead,rightRead,H,axis] <;> fun_prop

theorem interior (x y : ℝ) (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4)
    (nx : x ≠ 0) (ny : y ≠ 0) : ∃ q, room x y q := by
  let a := cos x*cos y
  let u := sin x*cos y
  let v := cos x*sin y
  let w := sin x*sin y
  have sx := small x hx
  have sy := small y hy
  have px : 0 < cos x := by linarith [abs_nonneg (sin x)]
  have py : 0 < cos y := by linarith [abs_nonneg (sin y)]
  have h : |u|+|v| < a := by
    unfold u v a
    rw [abs_mul,abs_mul,abs_of_nonneg px.le,abs_of_nonneg py.le]
    linarith [mul_lt_mul_of_pos_right sx py,mul_lt_mul_of_pos_left sy px]
  have nz (z : ℝ) (hz : |z| ≤ 1/4) (ne : z ≠ 0) : sin z ≠ 0 := by
    have b := mt (NativePrimeSignedOrder.zero z (by linarith)).mp ne
    intro l
    simp [formula,sin_two_mul,l] at b
  have hw : w ≠ 0 := mul_ne_zero (nz x hx nx) (nz y hy ny)
  have n : a^2+u^2+v^2+w^2 = 1 := by
    unfold a u v w
    linear_combination (cos y^2+sin y^2)*cos_sq_add_sin_sq x + cos_sq_add_sin_sq y
  have f : rotor x y = (⟨a,u,v,w⟩ : Q) := by
    ext <;> simp [rotor,X,Y,a,u,v,w]
  have g : rev x y = (⟨a,u,v,-w⟩ : Q) := by
    ext <;> simp [rev,X,Y,a,u,v,w] <;> ring
  have z : |signed x*signed y|/2 = 2*a*|w| := by
    rw [formula,formula,sin_two_mul,sin_two_mul,
      show 2*sin x*cos x*(2*sin y*cos y) = 4*a*w by unfold a w; ring,
      abs_mul,abs_of_nonneg (by unfold a; positivity : 0 ≤ 4*a)]
    ring
  have l := near a u v w h hw n
  have r := near a u v (-w) h (neg_ne_zero.mpr hw) (by rw [neg_sq]; exact n)
  simp only [abs_neg] at r
  have sl := slack a u v w h hw n
  have sr := slack a u v (-w) h (neg_ne_zero.mpr hw) (by rw [neg_sq]; exact n)
  simp only [abs_neg] at sr
  obtain ⟨b,c,d,j⟩ := (l.and (r.and (sl.and sr))).self_of_nhds
  refine ⟨path u v 1,⟨b.2.2.1,fun i => ?_⟩,fun i hi => ?_⟩
  · rw [f,g,mid,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),z]
    exact ⟨b.2.2.2 i,c.2.2.2 i⟩
  · rw [f,g,mid,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),z]
    exact ⟨d.2.2.2 i hi,j.2.2.2 i hi⟩

theorem localFit {x y : ℝ} (q : ℝ → Q) (h : room x y (q 0))
    (n : ∀ t, normSq (q t) = 1 ∧ tag (q t) = mid x y)
    (c : ContinuousAt (fun t => obs (q t)) 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), fits x y |mid x y| (q t) := by
  have b (i : Fin 5) : ∀ᶠ t in 𝓝 (0:ℝ),
      |obs (rotor x y) i-obs (q t) i| ≤ |mid x y| ∧
      |obs (rev x y) i-obs (q t) i| ≤ |mid x y| := by
    by_cases hi : i = 0
    · subst i
      exact Eventually.of_forall fun t => by
        have e : obs (q t) 0 = obs (q 0) 0 := (n t).2.trans (n 0).2.symm
        rw [e]
        exact h.1.2 0
    have a (p : Q) : ContinuousAt (fun t => |obs p i-obs (q t) i|) 0 :=
      (continuousAt_const.sub ((continuous_apply i).continuousAt.comp c)).abs
    filter_upwards [(a (rotor x y)).eventually (gt_mem_nhds (h.2 i hi).1),
      (a (rev x y)).eventually (gt_mem_nhds (h.2 i hi).2)] with t u v using ⟨le_of_lt u,le_of_lt v⟩
  filter_upwards [eventually_all.mpr b] with t e using ⟨(n t).1,e⟩

theorem extension (x y : ℝ) (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4)
    (nx : x ≠ 0) (ny : y ≠ 0) (F : (Fin 5 → ℝ) → ℝ)
    (hf : AnalyticOnNhd ℝ F Set.univ) (k : ℝ) :
    (∀ p : Q, fits x y |mid x y| p → F (obs p) = k) ↔
    (∀ p : Q, normSq p = 1 → tag p = mid x y → F (obs p) = k) := by
  refine ⟨?_,fun h p hp => h p hp.1 (lock hp)⟩
  intro h p hp ht
  obtain ⟨q,hq⟩ := interior x y hx hy nx ny
  obtain ⟨a,b,e⟩ := cover q hq.1.1 _ (lock hq.1)
  obtain ⟨c,d,f⟩ := cover p hp _ ht
  let m := mid x y
  have hm : |m| ≤ 1 := by
    unfold m mid
    rw [formula,formula,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul (abs_sin_le_one (2*x)) (abs_sin_le_one (2*y))
      (abs_nonneg _) zero_le_one]
  let g := curve m a b c d
  have z : g 0 = q := by simpa [g,curve,m] using e
  have o : g 1 = p := by simpa [g,curve,m] using f
  have reg (t : ℝ) : AnalyticAt ℝ (fun u => obs (g u)) t := regular m a b c d t
  have l := localFit g (x := x) (y := y) (by rwa [z])
    (fun _ => level _ _ _ hm) (reg 0).continuousAt
  have hg : AnalyticOnNhd ℝ (fun t => F (obs (g t))) Set.univ :=
    fun t _ => (hf _ (Set.mem_univ _)).comp (reg t)
  have ev : (fun t => F (obs (g t))) =ᶠ[𝓝 (0:ℝ)] (fun _ => k) :=
    l.mono (fun t u => h _ u)
  rw [← o]
  exact congrFun (hg.eq_of_eventuallyEq analyticOnNhd_const ev) 1

#print axioms extension
#print axioms regular
#print axioms cover
#print axioms level
end
end NativePrimeAnalytic
