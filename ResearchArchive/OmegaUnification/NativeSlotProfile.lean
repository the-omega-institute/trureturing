import NativeSlotCancel
namespace NativeSlotProfile
open Real Filter NativeSlotTail NativeSlotShell NativeSlotWave NativeSlotKernel
open scoped Topology
noncomputable section

def W (T a : ℝ) := (Z-M (a*T))*T/log T
def V (T x a : ℝ) := (G (x/T)-F (x/T) (a*T))*T/log T

theorem segment (T x a b R : ℝ) (t : 1 < T) (p : 0 < a) (q : a ≤ b) (r : |x| ≤ R) :
    |V T x a - V T x b - cos (x*a)*(W T a-W T b)| ≤ R*(b-a)*(W T a-W T b) := by
  have ht := zero_lt_one.trans t
  have i : 0 ≤ a*T := by positivity
  have j := mul_le_mul_of_nonneg_right q ht.le
  have g : |F (x/T) (b*T)-F (x/T) (a*T) - cos (x*a)*(M (b*T)-M (a*T))| ≤
      R*(b-a)*(M (b*T)-M (a*T)) := by
    rw [NativeSlotCancel.block _ _ _ i j,NativeSlotTail.add _ _ i j,add_sub_cancel_left]
    unfold mass
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro ρ hr
    simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at hr
    have l := (le_div_iff₀ ht).mpr hr.2.1.le
    have u := (div_le_iff₀ ht).mpr hr.2.2
    have e : |cos (x/T*ρ.im)-cos (x*a)| ≤ R*(b-a) := by
      apply (Real.abs_cos_sub_cos_le _ _).trans
      rw [show x/T*ρ.im-x*a=x*(ρ.im/T-a) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr l)]
      exact mul_le_mul r (by linarith) (by linarith) ((abs_nonneg _).trans r)
    unfold kernel w
    convert mul_le_mul_of_nonneg_right e (show 0 ≤ (Zeta23.zeroMult ρ : ℝ)/(ρ.im^2+1/4) by positivity) using 1
    conv_rhs => rw [← abs_of_nonneg (show 0 ≤ (Zeta23.zeroMult ρ : ℝ)/(ρ.im^2+1/4) by positivity),← abs_mul]
    congr 1
    ring
  unfold V W
  rw [← sub_div,← sub_mul,sub_sub_sub_cancel_left,← sub_div,← sub_mul,sub_sub_sub_cancel_left]
  convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g ht.le) (log_pos t).le using 1
  · have e (v : ℝ) : |v| * T/log T = |v*T/log T| := by rw [abs_div,abs_mul,abs_of_pos ht,abs_of_pos (log_pos t)]
    rw [e]
    congr 1
    ring
  · ring

theorem compareSeg (T U x a b R : ℝ) (t : 1 < T) (u : 1 < U)
    (p : 0 < a) (q : a ≤ b) (r : |x| ≤ R) :
    |(V T x a-V U x a)-(V T x b-V U x b)| ≤
      R*(b-a)*((W T a-W T b)+(W U a-W U b)) +
      |(W T a-W T b)-(W U a-W U b)| := by
  have i := abs_le.mp (segment T x a b R t p q r)
  have j := abs_le.mp (segment U x a b R u p q r)
  have k := mul_le_of_le_one_left
    (abs_nonneg ((W T a-W T b)-(W U a-W U b))) (abs_cos_le_one (x*a))
  rw [← abs_mul,abs_le] at k
  rw [abs_le]
  constructor <;> linarith

theorem grid (T U x : ℕ → ℝ) (R δ : ℝ) (p : 0 < δ) (r : ∀ n, |x n| ≤ R)
    (t : Tendsto T atTop atTop) (u : Tendsto U atTop atTop)
    (m : ℕ) (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ n in atTop, |(V (T n) (x n) 1-V (U n) (x n) 1) -
      (V (T n) (x n) (1+m*δ)-V (U n) (x n) (1+m*δ))| ≤
      R*δ*((W (T n) 1-W (T n) (1+m*δ))+(W (U n) 1-W (U n) (1+m*δ))) + ε := by
  induction m generalizing ε with
  | zero => simp [e.le]
  | succ m ih =>
    let a : ℝ := 1+m*δ
    let b := a+δ
    have pa : 0 < a := by unfold a; positivity
    have pb : 0 < b := by unfold b; positivity
    have v := ((((far a pa).comp t).sub ((far b pb).comp t)).sub
      (((far a pa).comp u).sub ((far b pb).comp u))).abs
    rw [sub_self,abs_zero] at v
    have half := half_pos e
    filter_upwards [ih _ half,v.eventually_lt_const half,t.eventually (eventually_gt_atTop 1),
      u.eventually (eventually_gt_atTop 1)] with n j k tn un
    change |(W (T n) a-W (T n) b)-(W (U n) a-W (U n) b)| < ε/2 at k
    have g := compareSeg _ _ _ a b R tn un pa (by unfold b; linarith) (r n)
    rw [show b-a=δ by unfold b; ring] at g
    rw [Nat.cast_succ,show 1+((m:ℝ)+1)*δ=b by unfold b a; ring]
    apply (abs_sub_le _ (V (T n) (x n) a - V (U n) (x n) a) _).trans
    unfold a at *
    linarith

theorem tailBound (T x a : ℝ) (t : 1 < T) : |V T x a| ≤ W T a := by
  have p := zero_lt_one.trans t
  unfold V W
  rw [abs_div,abs_mul,abs_of_pos p,abs_of_pos (log_pos t)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (NativeSlotWave.bound _ _) p.le) (log_pos t).le

theorem universal (T U x : ℕ → ℝ) (R : ℝ) (rp : 0 < R) (r : ∀ n, |x n| ≤ R)
    (t : Tendsto T atTop atTop) (u : Tendsto U atTop atTop) :
    Tendsto (fun n => V (T n) (x n) 1 - V (U n) (x n) 1) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have cp : 0 < C := by unfold C; positivity
  let δ := ε/(16*R*C)
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨m,j⟩ := exists_nat_gt ((8*C/ε)/δ)
  let b : ℝ := 1+m*δ
  have bp : 0 < b := by unfold b; positivity
  have k : C/b < ε/8 := by
    have l := (div_lt_iff₀ p).mp j
    have h : 8*C/ε < b := by unfold b; linarith
    rw [div_lt_iff₀ bp]
    linarith [(div_lt_iff₀ e).mp h]
  have upper (A : ℕ → ℝ) (ha : Tendsto A atTop atTop) :
      ∀ᶠ n in atTop, W (A n) 1 < 2*C ∧ W (A n) b < ε/8 :=
    (((far 1 one_pos).comp ha).eventually_lt_const (show C/1 < 2*C by linarith)).and
      (((far b bp).comp ha).eventually_lt_const k)
  filter_upwards [grid T U x R δ p r t u m (ε/4) (by positivity),
    upper T t,upper U u,t.eventually (eventually_gt_atTop 1),
    u.eventually (eventually_gt_atTop 1)] with n g a c tn un
  rw [Real.dist_eq,sub_zero]
  have i := tailBound (T n) (x n) b tn
  have j' := tailBound (U n) (x n) b un
  have f : R*δ*((W (T n) 1-W (T n) b)+(W (U n) 1-W (U n) b)) ≤ ε/4 := by
    have d : R*δ*(4*C) = ε/4 := by unfold δ; field_simp; ring
    apply le_trans _ d.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [a.1,c.1,(abs_nonneg _).trans i,(abs_nonneg _).trans j']
  have z := abs_sub_le (V (T n) (x n) 1-V (U n) (x n) 1)
    (V (T n) (x n) b-V (U n) (x n) b) 0
  rw [sub_zero,sub_zero] at z
  have l := abs_sub (V (T n) (x n) b) (V (U n) (x n) b)
  unfold b at *
  linarith [a.2,c.2]

#print axioms universal
#print axioms grid
end
end NativeSlotProfile
