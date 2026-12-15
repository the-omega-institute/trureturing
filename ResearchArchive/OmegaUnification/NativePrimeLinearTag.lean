import NativePrimeOnlyTag
namespace NativePrimeLinearTag
open NativePrimeMany NativePrimeInvariant NativePrimeOrderNoise NativePrimeSigned
open NativePrimeSignedOrder NativeHopfOrderPeak NativeHopfRigidity NativeHopfStability
open Quaternion Real Filter Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def room (x y : ℝ) (p : Q) := fits x y |mid x y| p ∧ ∀ i : Fin 5, i ≠ 0 →
  |obs (rotor x y) i-obs p i| < |mid x y| ∧ |obs (rev x y) i-obs p i| < |mid x y|

def turn (q : Q) (t : ℝ) := q * Y (cos t) (sin t)

theorem around {x y : ℝ} {q : Q} (h : room x y q) :
    ∀ᶠ t in 𝓝 (0:ℝ), room x y (turn q t) := by
  have z : turn q 0 = q := by
    have e : Y (cos 0) (sin 0) = 1 := by ext <;> simp [Y]
    rw [turn,e,mul_one]
  have f : ∀ i : Fin 5, ∀ᶠ t in 𝓝 (0:ℝ), i ≠ 0 →
      |obs (rotor x y) i-obs (turn q t) i| < |mid x y| ∧
      |obs (rev x y) i-obs (turn q t) i| < |mid x y| := by
    intro i
    by_cases hi : i = 0
    · exact Eventually.of_forall (fun _ b => (b hi).elim)
    have c (p : Q) : ContinuousAt (fun t => |obs p i-obs (turn q t) i|) (0:ℝ) := by
      fin_cases i <;> simp [obs,leftRead,rightRead,tag,H,axis,turn,Y] <;> fun_prop
    have e := h.2 i hi
    rw [← z] at e
    filter_upwards [(c (rotor x y)).eventually (gt_mem_nhds e.1),
      (c (rev x y)).eventually (gt_mem_nhds e.2)] with t a b using fun _ => ⟨a,b⟩
  filter_upwards [eventually_all.mpr f] with t b
  have a : tag (turn q t) = tag q := by
    simp [tag,turn,Y,H,axis]
    linear_combination (2*q.imI*q.imJ-2*q.re*q.imK)*sin_sq_add_cos_sq t
  refine ⟨⟨?_,fun i => ?_⟩,b⟩
  · rw [turn,map_mul,h.1.1,one_mul]
    simpa [Y,normSq_def',sq] using cos_sq_add_sin_sq t
  by_cases hi : i = 0
  · subst i
    have e : obs (turn q t) 0 = obs q 0 := a
    rw [e]
    exact h.1.2 0
  exact ⟨(b i hi).1.le,(b i hi).2.le⟩

def lin (A B C D : ℝ) (q : Q) :=
  A*(leftRead q).1 + B*(leftRead q).2 + C*(rightRead q).1 + D*(rightRead q).2

theorem eliminate {x y r u v A B C D k : ℝ}
    (h : room x y ⟨r,u,v,0⟩) (hr : 0 < r)
    (hc : ∀ q, fits x y |mid x y| q → lin A B C D q = k) :
    A*(2*u*r) = k ∧ (B+D)*v+C*u = 0 ∧
    B*(r^2+u^2-v^2)-C*2*u*v+D*(r^2-u^2-v^2) = 0 := by
  let q : Q := ⟨r,u,v,0⟩
  let L := (B+D)*v+C*u
  let M := B*(r^2+u^2-v^2)-C*2*u*v+D*(r^2-u^2-v^2)
  have eq (t : ℝ) : lin A B C D (turn q t) =
      A*(2*u*r)+2*r*L*(cos t^2-sin t^2)+M*(2*sin t*cos t) := by
    simp [lin,turn,q,leftRead,rightRead,H,Y,axis,L,M]
    linear_combination 2*A*u*r * sin_sq_add_cos_sq t
  have e : ∀ᶠ t in 𝓝 (0:ℝ),
      A*(2*u*r)+2*r*L*(cos t^2-sin t^2)+M*(2*sin t*cos t) = k := by
    filter_upwards [around h] with t b
    rw [← eq]
    exact hc _ b.1
  have z := e.self_of_nhds
  simp only [sin_zero,cos_zero] at z
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg
  obtain ⟨t,⟨⟨a,b⟩,d⟩,p⟩ := (((e.and (neg.eventually e)).and
    (gt_mem_nhds (by positivity : (0:ℝ) < π/2))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).and self_mem_nhdsWithin |>.exists
  change 0 < t at p
  change t < π/2 at d
  simp only [cos_neg,sin_neg,neg_sq] at b
  have s := sin_pos_of_pos_of_lt_pi p (by linarith)
  have c := cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,d⟩)
  have m : M = 0 := by
    apply mul_right_cancel₀ (show 2*sin t*cos t ≠ 0 by positivity)
    linarith
  have l : L = 0 := by
    apply mul_right_cancel₀ (show r*sin t^2 ≠ 0 by positivity)
    linarith [congrArg (fun x => r*L*x) (sin_sq_add_cos_sq t)]
  exact ⟨by rw [l] at z; linarith,l,m⟩

theorem slack (a u v w : ℝ) (h : |u|+|v| < a) (hw : w ≠ 0)
    (hn : a^2+u^2+v^2+w^2 = 1) :
    ∀ᶠ t in 𝓝 (1:ℝ), 0 < t ∧ 0 < rad u v t ∧ normSq (path u v t) = 1 ∧
      ∀ i : Fin 5, i ≠ 0 → |obs ⟨a,u,v,w⟩ i-obs (path u v t) i| < 2*a*|w| := by
  have pa : 0 < a := lt_of_le_of_lt (by positivity) h
  have ep : 0 < 1-(1*u)^2-(v/1)^2 := by nlinarith [sq_pos_of_ne_zero hw]
  have sq : rad u v 1 ^ 2 = a^2+w^2 := by
    rw [rad,sq_sqrt ep.le]
    linarith
  have rp : 0 ≤ rad u v 1 := sqrt_nonneg _
  have d : |a-rad u v 1| ≤ |w| := by
    rw [abs_le]
    constructor <;> nlinarith [sq_abs w,abs_nonneg w,mul_nonneg pa.le (abs_nonneg w),sq_nonneg w]
  have f : ∀ i : Fin 5, ∀ᶠ t in 𝓝 (1:ℝ), i ≠ 0 →
      |obs ⟨a,u,v,w⟩ i-obs (path u v t) i| < 2*a*|w| := by
    intro i
    by_cases hi : i = 0
    · exact Eventually.of_forall (fun _ b => (b hi).elim)
    have c : ContinuousAt (fun t => |obs ⟨a,u,v,w⟩ i-obs (path u v t) i|) (1:ℝ) := by
      simp only [coords]
      fin_cases i <;> simp [rad] <;> fun_prop (disch := norm_num)
    have e := strictMove a u v w _ h d hw i hi
    have q : path u v 1 = ⟨rad u v 1,u,v,0⟩ := by simp [path]
    rw [← q] at e
    exact (c.eventually (gt_mem_nhds e)).mono (fun _ b _ => b)
  have c : ContinuousAt (fun t : ℝ => 1-(t*u)^2-(v/t)^2) 1 := by
    fun_prop (disch := norm_num)
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num),
    c.eventually (lt_mem_nhds ep),eventually_all.mpr f] with t ht e b
  change 0 < 1-(t*u)^2-(v/t)^2 at e
  refine ⟨ht,sqrt_pos.mpr e,?_,b⟩
  simp [path,normSq_def',rad]
  linarith [sq_sqrt e.le]

theorem rigidity (x y : ℝ) (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4)
    (nx : x ≠ 0) (ny : y ≠ 0) (A B C D k : ℝ)
    (hc : ∀ q, fits x y |mid x y| q → lin A B C D q = k) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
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
  have e : ∀ᶠ t in 𝓝 (1:ℝ), A*(2*(t*u)*rad u v t) = k ∧
      (B+D)*(v/t)+C*(t*u) = 0 ∧
      B*((rad u v t)^2+(t*u)^2-(v/t)^2)-C*2*(t*u)*(v/t)+
      D*((rad u v t)^2-(t*u)^2-(v/t)^2) = 0 := by
    filter_upwards [l,r,sl,sr] with t b c d j
    apply eliminate _ b.2.1 hc
    change room x y (path u v t)
    refine ⟨⟨b.2.2.1,fun i => ?_⟩,fun i hi => ?_⟩
    · rw [f,g,mid,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),z]
      exact ⟨b.2.2.2 i,c.2.2.2 i⟩
    · rw [f,g,mid,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),z]
      exact ⟨d.2.2.2 i hi,j.2.2.2 i hi⟩
  have un := mul_ne_zero (nz x hx nx) py.ne'
  have vn := mul_ne_zero px.ne' (nz y hy ny)
  have bu : |u| ≤ 1/4 := by
    unfold u
    rw [abs_mul,abs_of_pos py]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cos_le_one y)).trans (abs_sin_le_abs.trans hx)
  have bv : |v| ≤ 1/4 := by
    unfold v
    rw [abs_mul,abs_of_pos px,mul_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cos_le_one x)).trans (abs_sin_le_abs.trans hy)
  have az : A = 0 := by
    by_contra ne
    apply NativePrimeOnlyTag.varies u v un bu bv (k/A)
    filter_upwards [e] with t b
    rw [eq_div_iff ne,mul_comm]
    exact b.1
  have b := e.self_of_nhds.2
  simp only [one_mul,div_one] at b
  obtain ⟨t,et,gt⟩ := ((e.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))).and self_mem_nhdsWithin).exists
  change 1 < t at gt
  have f := et.2.1
  have tn : t ≠ 0 := by linarith
  field_simp at f
  have cz : C = 0 := by
    apply mul_right_cancel₀ (show u*(t^2-1) ≠ 0 from
      mul_ne_zero un (by nlinarith))
    linarith [b.1]
  have bd : B+D = 0 := by
    apply mul_right_cancel₀ (show v ≠ 0 from vn)
    rw [cz] at b
    linarith [b.1]
  have bz : B = 0 := by
    have g := b.2
    rw [cz,show D = -B by linarith] at g
    apply mul_right_cancel₀ (show u^2 ≠ 0 from pow_ne_zero 2 un)
    linarith
  exact ⟨az,bz,cz,by linarith⟩

theorem classification (x y : ℝ) (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4)
    (nx : x ≠ 0) (ny : y ≠ 0) (T A B C D : ℝ) :
    (∃ k : ℝ, ∀ p : Q, fits x y |mid x y| p →
      T*tag p + lin A B C D p = k) ↔ A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  constructor
  · rintro ⟨k,h⟩
    apply rigidity x y hx hy nx ny A B C D (k-T*mid x y)
    intro p hp
    have e := h p hp
    rw [lock hp] at e
    linarith
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨T*mid x y, fun p hp => by simp [lin,lock hp]⟩

#print axioms classification
#print axioms rigidity
end
end NativePrimeLinearTag
