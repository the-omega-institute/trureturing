import NativePrimeUnequal
namespace NativePrimeMany
open NativePrimeOrderNoise NativePrimeSigned NativePrimeSignedOrder NativeHopfOrderPeak
open NativeHopfRigidity NativeHopfStability Quaternion Real Filter Topology
local notation "Q" => Quaternion ℝ
noncomputable section

theorem strictMove (a u v w r : ℝ) (h : |u|+|v| < a) (d : |a-r| ≤ |w|)
    (hw : w ≠ 0) (i : Fin 5) (hi : i ≠ 0) :
    |obs ⟨a,u,v,w⟩ i-obs ⟨r,u,v,0⟩ i| < 2*a*|w| := by
  have p := (abs_nonneg u).trans ((le_add_of_nonneg_right (abs_nonneg v)).trans h.le)
  have m := mul_lt_mul_of_pos_right h (abs_pos.mpr hw)
  have b (s : ℝ) : |s*(a-r)| ≤ |s| * |w| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left d (abs_nonneg _)
  have e (s : ℝ) := abs_le.mp (le_of_eq (abs_mul s w))
  have j := abs_le.mp (b u)
  have k := abs_le.mp (b v)
  have z := abs_le.mp (le_of_eq (abs_mul a w))
  rw [abs_of_nonneg p] at z
  have l := e u
  have n := e v
  fin_cases i <;> try contradiction
  all_goals simp [obs,tag,leftRead,rightRead,H,axis,abs_lt]; constructor <;> linarith


def rad (u v t : ℝ) := √(1-(t*u)^2-(v/t)^2)
def path (u v t : ℝ) : Q := ⟨rad u v t,t*u,v/t,0⟩

theorem coords (u v t : ℝ) :
    obs (path u v t) = ![2*(t*u)*(v/t),2*(t*u)*rad u v t,2*(v/t)*rad u v t,
      2*(t*u)*rad u v t,2*(v/t)*rad u v t] := by
  funext i
  fin_cases i <;> simp [path,obs,tag,leftRead,rightRead,H,axis] <;> ring

theorem distinct (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hr : 0 < rad u v s)
    (h : obs (path u v s) = obs (path u v t)) : s = t := by
  rw [coords,coords] at h
  have a : 2*(s*u)*rad u v s = 2*(t*u)*rad u v t := congrFun h 1
  have b : 2*(v/s)*rad u v s = 2*(v/t)*rad u v t := congrFun h 2
  field_simp at a b
  have e : s^2*rad u v s = t^2*rad u v s := by
    linear_combination s*a - t*b
  have := mul_right_cancel₀ hr.ne' e
  nlinarith

theorem near (a u v w : ℝ) (h : |u|+|v| < a) (hw : w ≠ 0)
    (hn : a^2+u^2+v^2+w^2 = 1) :
    ∀ᶠ t in 𝓝 (1:ℝ), 0 < t ∧ 0 < rad u v t ∧ normSq (path u v t) = 1 ∧
      ∀ i, |obs ⟨a,u,v,w⟩ i-obs (path u v t) i| ≤ 2*a*|w| := by
  have pa : 0 < a := lt_of_le_of_lt (by positivity) h
  have ep : 0 < 1-(1*u)^2-(v/1)^2 := by nlinarith [sq_pos_of_ne_zero hw]
  have sq : rad u v 1 ^ 2 = a^2+w^2 := by
    rw [rad,sq_sqrt ep.le]
    linarith
  have rp : 0 ≤ rad u v 1 := sqrt_nonneg _
  have d : |a-rad u v 1| ≤ |w| := by
    rw [abs_le]
    constructor <;> nlinarith [sq_abs w,abs_nonneg w,mul_nonneg pa.le (abs_nonneg w),sq_nonneg w]
  have f : ∀ i : Fin 5, ∀ᶠ t in 𝓝 (1:ℝ),
      |obs ⟨a,u,v,w⟩ i-obs (path u v t) i| ≤ 2*a*|w| := by
    intro i
    by_cases hi : i = 0
    · subst i
      filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
      have z : t*u*(v/t) = u*v := by field_simp
      rw [coords]
      change |tag ⟨a,u,v,w⟩ - 2*(t*u)*(v/t)| ≤ _
      rw [mul_assoc,z]
      simp [tag,H,axis,abs_le]
      have b := abs_le.mp (le_of_eq (abs_mul a w))
      rw [abs_of_pos pa] at b
      constructor <;> linarith
    have c : ContinuousAt (fun t => |obs ⟨a,u,v,w⟩ i-obs (path u v t) i|) (1:ℝ) := by
      simp only [coords]
      fin_cases i <;> simp [rad] <;> fun_prop (disch := norm_num)
    have e := strictMove a u v w _ h d hw i hi
    have q : path u v 1 = ⟨rad u v 1,u,v,0⟩ := by simp [path]
    rw [← q] at e
    exact (c.eventually (gt_mem_nhds e)).mono (fun _ b => le_of_lt b)
  have c : ContinuousAt (fun t : ℝ => 1-(t*u)^2-(v/t)^2) 1 := by
    fun_prop (disch := norm_num)
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num),
    c.eventually (lt_mem_nhds ep),eventually_all.mpr f] with t ht e b
  change 0 < 1-(t*u)^2-(v/t)^2 at e
  refine ⟨ht,sqrt_pos.mpr e,?_,b⟩
  simp [path,normSq_def',rad]
  linarith [sq_sqrt e.le]

theorem small (x : ℝ) (h : |x| ≤ 1/4) : 2*|sin x| < cos x := by
  have b : |sin x| ≤ 1/4 := abs_sin_le_abs.trans h
  have p : 0 ≤ cos x := cos_nonneg_of_mem_Icc (by
    obtain ⟨u,v⟩ := abs_le.mp h
    constructor <;> linarith [pi_gt_three])
  have d := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at d
  nlinarith [sin_sq_add_cos_sq x]

theorem many (x y : ℝ) (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ (p : ℝ → Q) (S : Set ℝ), S ∈ 𝓝 (1:ℝ) ∧ Set.InjOn (fun t => obs (p t)) S ∧
      ∀ t ∈ S, normSq (p t) = 1 ∧ ∀ i,
        |obs (rotor x y) i-obs (p t) i| ≤ |signed x*signed y|/2 ∧
        |obs (rev x y) i-obs (p t) i| ≤ |signed x*signed y|/2 := by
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
  refine ⟨path u v,_,(l.and r),?_,?_⟩
  · intro s hs t ht b
    exact distinct u v (mul_ne_zero (nz x hx nx) py.ne') (mul_ne_zero px.ne' (nz y hy ny))
      s t hs.1.1 ht.1.1 hs.1.2.1 b
  · intro t ht
    refine ⟨ht.1.2.2.1,fun i => ?_⟩
    rw [f,g,z]
    exact ⟨ht.1.2.2.2 i,ht.2.2.2.2 i⟩

#print axioms many
#print axioms near
#print axioms distinct
end
end NativePrimeMany
