/- GID: D5/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth
   generality: I
   mirror-B: D5/B/S1/Recurrence/Asymptotic/LipkaUlasDyadicGrowth
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The literal Lipka Ulas signed Fibonacci recurrence has a positive nth root growth limit by aligned dyadic matrix block bounds and a Cauchy logarithmic mean. -/
import D5.S1.Words.ThueMorseDyadic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Cauchy

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace D5.S1.Recurrence.Asymptotic.LipkaUlasDyadicGrowth
open D5.S1.Words.Complexity
open D5.S1.Words.ThueMorseDyadic
def t (n : ℕ) : ℤ := if thueMorse n then -1 else 1
theorem t_sq (n : ℕ) : t n * t n = 1 := by unfold t; split <;> norm_num
theorem t_two (n : ℕ) : t (2*n) = t n := by simp [t, thueMorse_two_mul]
theorem t_two_add (n : ℕ) : t (2*n+1) = - t n := by
  simp only [t, thueMorse_two_mul_add_one]
  cases thueMorse n <;> norm_num
theorem t_block (m i j : ℕ) (hj : j < 2 ^ m) :
    t (i * 2 ^ m + j) = t i * t j := by
  rw [t,dyadic_block m i j hj]
  unfold t
  cases thueMorse i <;> cases thueMorse j <;> norm_num
def h : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => t (n+2) * h (n+1) + h n
theorem h_odd (n : ℕ) : h (2*(n+1)+1) = -t (n+1) * h (2*n) := by
  rw [show 2*(n+1)+1 = 2*n+3 by omega, show h (2*n+3) = t (2*(n+1)+1) * h (2*n+2) + h (2*n+1) by
    rw [show 2*n+3 = (2*n+1)+2 by omega, h]; congr 2]
  rw [show h (2*n+2) = t (2*(n+1)) * h (2*n+1) + h (2*n) by
    rw [h]; congr 2, t_two_add, t_two]
  calc
    _ = (1-t (n+1)*t (n+1))*h (2*n+1) - t (n+1)*h (2*n) := by ring
    _ = _ := by rw [t_sq]; ring
def H (n : ℕ) : ℤ := - h (2*n)
theorem H_recur (n : ℕ) :
    H (n+2) = H (n+1) - t (n+2)*t (n+1)*H n := by
  unfold H
  rw [show h (2*(n+2)) = t (2*(n+2))*h (2*(n+1)+1)+h (2*(n+1)) by
    rw [show 2*(n+2)=2*(n+1)+2 by omega,h],
    h_odd,t_two]
  ring
def a (k : ℕ) : ℤ := 1 + t k * t (k-1)
theorem a_zero_two (k : ℕ) : a k = 0 ∨ a k = 2 := by
  unfold a t
  split <;> split <;> norm_num
theorem a_one : a 1 = 0 := by decide
theorem a_block (m i j : ℕ) (hj0 : 0 < j) (hj : j < 2^m) :
    a (i*2^m+j) = a j := by
  unfold a
  rw [show i*2^m+j-1 = i*2^m+(j-1) by omega,t_block m i j hj,
    t_block m i (j-1) (by omega)]
  calc
    _ = 1 + (t i * t i) * (t j * t (j-1)) := by ring
    _ = _ := by rw [t_sq]; ring
def step (b : ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (b*v.1+v.2, v.1+v.2)
def V : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | k+1 => step (a (k+1)) (V k)
theorem V_actual (k : ℕ) : V (k+1) = (H (2*(k+1)), H (2*(k+1)-1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [V,ih]
    have hodd : H (2*(k+1)+1) = H (2*(k+1)) + H (2*(k+1)-1) := by
      have hh := H_recur (2*k+1)
      rw [show 2*k+1+2 = 2*(k+1)+1 by omega,show 2*k+1+1=2*(k+1) by omega,t_two_add,t_two] at hh
      rw [show 2*(k+1)-1=2*k+1 by omega]
      calc
        _ = _ := hh
        _ = _ := by rw [neg_mul,t_sq]; ring
    have heven := H_recur (2*(k+1))
    rw [show 2*(k+1)+2=2*(k+1+1) by omega,show 2*(k+1)+1=2*(k+1)+1 by rfl,t_two_add,t_two] at heven
    rw [show 2*(k+1+1)-1 = 2*(k+1)+1 by omega]
    unfold step a
    simp only
    rw [heven,hodd,show k+1+1-1=k+1 by omega]
    ring_nf
theorem V_bounds (k : ℕ) : 0 ≤ (V k).1 ∧ 0 < (V k).2 ∧
    (V k).1 ≤ 2*(V k).2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [V]
    unfold step
    rcases a_zero_two (k+1) with ha|ha <;> rw [ha] <;> omega
theorem V_ratio_lower (k : ℕ) : (V (k+1)).2 ≤ 3*(V (k+1)).1 := by
  rcases V_bounds k with ⟨hx,hy,hxy⟩
  rw [V]
  unfold step
  rcases a_zero_two (k+1) with ha|ha <;> rw [ha] <;> omega
def run (offset : ℕ) : ℕ → (ℤ × ℤ) → (ℤ × ℤ)
  | 0, v => v
  | n+1, v => step (a (offset+n+1)) (run offset n v)
theorem run_V (offset n : ℕ) : run offset n (V offset) = V (offset+n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,ih,show offset+(n+1)=offset+n+1 by omega,V]
theorem run_shift (m i n : ℕ) (hn : n < 2^m) (v : ℤ × ℤ) :
    run (i*2^m) n v = run 0 n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Nat.zero_add]
    rw [show i*2^m+n+1=i*2^m+(n+1) by omega,a_block m i (n+1) (by omega) hn, ih (by omega)]
theorem run_block_second (m i : ℕ) (v : ℤ × ℤ) :
    (run (i*2^m) (2^m) v).2 = (run 0 (2^m) v).2 := by
  have hp : 0 < 2^m := Nat.two_pow_pos m
  let n := 2^m-1
  have he : 2^m=n+1 := by dsimp [n]; omega
  conv_lhs => rw [he,run]
  conv_rhs => rw [he,run]
  unfold step
  simp only
  rw [←he,run_shift m i n (by dsimp [n]; omega)]
def combine (x y : ℤ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (x*u.1+y*v.1, x*u.2+y*v.2)
theorem step_combine (b x y : ℤ) (u v : ℤ × ℤ) :
    step b (combine x y u v) = combine x y (step b u) (step b v) := by
  unfold step combine
  simp only
  apply Prod.ext <;> simp only <;> ring
theorem run_combine (o n : ℕ) (x y : ℤ) (u v : ℤ × ℤ) :
    run o n (combine x y u v) = combine x y (run o n u) (run o n v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run,ih,step_combine]
def c (m : ℕ) : ℤ := (run 0 (2^m) (1,0)).2
def d (m : ℕ) : ℤ := (run 0 (2^m) (0,1)).2
theorem run_block_linear (m i : ℕ) (v : ℤ × ℤ) :
    (run (i*2^m) (2^m) v).2 = c m*v.1+d m*v.2 := by
  rw [run_block_second]
  have hv : v = combine v.1 v.2 (1,0) (0,1) := by
    simp [combine]
  conv_lhs => rw [hv, run_combine]
  simp [combine,c,d,mul_comm]
theorem run_monotone (o n : ℕ) (u v : ℤ × ℤ)
    (h1 : u.1 ≤ v.1) (h2 : u.2 ≤ v.2) :
    (run o n u).1 ≤ (run o n v).1 ∧ (run o n u).2 ≤ (run o n v).2 := by
  induction n with
  | zero => exact ⟨h1,h2⟩
  | succ n ih =>
    simp only [run,step]
    rcases a_zero_two (o+n+1) with ha|ha <;> rw [ha] <;> omega
theorem run_nonneg (o n : ℕ) (v : ℤ × ℤ) (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2) :
    0 ≤ (run o n v).1 ∧ 0 ≤ (run o n v).2 := by
  induction n with
  | zero => exact ⟨h1,h2⟩
  | succ n ih =>
    simp only [run,step]
    rcases a_zero_two (o+n+1) with ha|ha <;> rw [ha] <;> omega
theorem run_second_ge (o n : ℕ) (v : ℤ × ℤ) (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2) :
    v.2 ≤ (run o n v).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run,step]
    have hh := run_nonneg o n v h1 h2
    omega
theorem run_first (o n : ℕ) (v : ℤ × ℤ) :
    run o (n+1) v = run (o+1) n (step (a (o+1)) v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih,run]
    congr 2; omega
theorem c_d_order (m : ℕ) : 0 < c m ∧ c m ≤ d m := by
  have hp : 0 < 2^m := Nat.two_pow_pos m
  let n := 2^m-1
  have he : 2^m=n+1 := by dsimp [n]; omega
  unfold c d
  rw [he,run_first,run_first]
  simp only [a_one,step,zero_mul,zero_add,add_zero]
  constructor
  · have hh := run_second_ge 1 n (0,1) (by decide) (by decide)
    omega
  · exact (run_monotone 1 n (0,1) (1,1) (by decide) (by decide)).2
theorem V_aligned_block (m i : ℕ) :
    (V ((i+1)*2^m)).2 = c m*(V (i*2^m)).1+d m*(V (i*2^m)).2 := by
  rw [show (i+1)*2^m=i*2^m+2^m by ring,←run_V,run_block_linear]
theorem V_aligned_bounds (m i : ℕ) :
    let y := (V (i*2^m)).2
    d m*y ≤ (V ((i+1)*2^m)).2 ∧
    (V ((i+1)*2^m)).2 ≤ (2*c m+d m)*y ∧
    (2*c m+d m)*y ≤ 3*d m*y := by
  simp only [V_aligned_block]
  rcases V_bounds (i*2^m) with ⟨hx,hy,hxy⟩
  rcases c_d_order m with ⟨hc,hcd⟩
  constructor
  · have := mul_nonneg (le_of_lt hc) hx
    linarith
  constructor
  · have := mul_le_mul_of_nonneg_left hxy (le_of_lt hc)
    nlinarith
  · have := mul_le_mul_of_nonneg_right hcd (le_of_lt hy)
    nlinarith
theorem V_positive (k : ℕ) : 0 < (V (k+1)).1 := by
  have hh := V_bounds (k+1)
  have hr := V_ratio_lower k
  omega
theorem t_abs (n : ℕ) : |t n| = 1 := by unfold t; split <;> norm_num
theorem abs_h_even_a (k : ℕ) : |h (4*(k+1))| = (V (k+1)).1 := by
  have hp := V_positive k
  rw [V_actual] at hp ⊢
  simp only at hp ⊢
  unfold H at hp ⊢
  rw [show 2*(2*(k+1))=4*(k+1) by omega] at hp ⊢
  exact abs_of_nonpos (by omega)
theorem abs_h_even_b (k : ℕ) : |h (4*(k+1)-2)| = (V (k+1)).2 := by
  have hp := (V_bounds (k+1)).2.1
  rw [V_actual] at hp ⊢
  simp only at hp ⊢
  unfold H at hp ⊢
  rw [show 2*(2*(k+1)-1)=4*(k+1)-2 by omega] at hp ⊢
  exact abs_of_nonpos (by omega)
theorem abs_h_odd_a (k : ℕ) : |h (4*(k+1)+3)| = (V (k+1)).1 := by
  rw [show 4*(k+1)+3=2*(2*(k+1)+1)+1 by omega,h_odd,abs_mul,abs_neg,t_abs,one_mul,
    show 2*(2*(k+1))=4*(k+1) by omega,abs_h_even_a]
theorem abs_h_odd_b (k : ℕ) : |h (4*(k+1)+1)| = (V (k+1)).2 := by
  rw [show 4*(k+1)+1=2*((2*k+1)+1)+1 by omega,h_odd,abs_mul,abs_neg,t_abs,one_mul,
    show 2*(2*k+1)=4*(k+1)-2 by omega,abs_h_even_b]
open Filter
open scoped Topology
noncomputable def logY (k : ℕ) : ℝ := Real.log ((V k).2 : ℝ)
theorem y_pos (k : ℕ) : (0:ℝ) < (V k).2 := by exact_mod_cast (V_bounds k).2.1
theorem d_pos (m : ℕ) : (0:ℝ) < d m := by
  have hh := c_d_order m
  exact_mod_cast (show 0 < d m by omega)
theorem logY_zero : logY 0 = 0 := by simp [logY,V]
theorem logY_step (k : ℕ) : logY k ≤ logY (k+1) ∧
    logY (k+1) ≤ logY k+Real.log 3 := by
  have hb := V_bounds k
  have hv : (V (k+1)).2 = (V k).1+(V k).2 := by rw [V]; rfl
  unfold logY
  constructor
  · apply Real.log_le_log (y_pos k)
    exact_mod_cast (show (V k).2 ≤ (V (k+1)).2 by omega)
  · have hm : ((V (k+1)).2:ℝ) ≤ 3*((V k).2:ℝ) := by
      exact_mod_cast (show (V (k+1)).2 ≤ 3*(V k).2 by omega)
    have hh := Real.log_le_log (y_pos (k+1)) hm
    rw [Real.log_mul (by norm_num) (ne_of_gt (y_pos k))] at hh
    linarith
theorem logY_interval (k s : ℕ) : logY k ≤ logY (k+s) ∧
    logY (k+s) ≤ logY k+(s:ℝ)*Real.log 3 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hh := logY_step (k+s)
    rw [show k+(s+1)=k+s+1 by omega]
    push_cast
    constructor <;> linarith [ih.1,ih.2,hh.1,hh.2]
theorem logY_block (m i : ℕ) :
    logY (i*2^m) + Real.log (d m) ≤ logY ((i+1)*2^m) ∧
    logY ((i+1)*2^m) ≤ logY (i*2^m) + Real.log (d m) + Real.log 3 := by
  have hb := V_aligned_bounds m i
  have hp : (0:ℝ) < (d m:ℝ)*((V (i*2^m)).2:ℝ) := mul_pos (d_pos m) (y_pos _)
  unfold logY
  constructor
  · have hh : (d m:ℝ)*((V (i*2^m)).2:ℝ) ≤ (V ((i+1)*2^m)).2 := by exact_mod_cast hb.1
    have hi := Real.log_le_log hp hh
    rw [Real.log_mul (ne_of_gt (d_pos m)) (ne_of_gt (y_pos _))] at hi
    linarith
  · have hh : ((V ((i+1)*2^m)).2:ℝ) ≤ 3*(d m:ℝ)*((V (i*2^m)).2:ℝ) := by exact_mod_cast (hb.2.1.trans hb.2.2)
    have hi := Real.log_le_log (y_pos _) hh
    rw [Real.log_mul (mul_ne_zero (by norm_num) (ne_of_gt (d_pos m))) (ne_of_gt (y_pos _)),
        Real.log_mul (by norm_num) (ne_of_gt (d_pos m))] at hi
    linarith
theorem logY_many_blocks (m q : ℕ) :
    (q:ℝ)*Real.log (d m) ≤ logY (q*2^m) ∧
    logY (q*2^m) ≤ (q:ℝ)*(Real.log (d m)+Real.log 3) := by
  induction q with
  | zero => simp [logY_zero]
  | succ q ih =>
    have hh := logY_block m q
    push_cast
    constructor <;> linarith [ih.1,ih.2,hh.1,hh.2]
noncomputable def meanLog (k : ℕ) : ℝ := logY k / k
noncomputable def blockLog (m : ℕ) : ℝ := Real.log (d m) / (2^m:ℕ)
theorem blockLog_bounds (m : ℕ) : 0 ≤ blockLog m ∧ blockLog m ≤ Real.log 3 := by
  have hd : (1:ℝ) ≤ d m := by
    have hh := c_d_order m
    exact_mod_cast (show 1 ≤ d m by omega)
  have hp : (0:ℝ) < ((2^m:ℕ):ℝ) := by exact_mod_cast Nat.two_pow_pos m
  have hl := (logY_many_blocks m 1).1
  simp only [Nat.cast_one,one_mul] at hl
  have hh := (logY_interval 0 (2^m)).2
  simp [logY_zero] at hh
  unfold blockLog
  exact ⟨div_nonneg (Real.log_nonneg hd) (le_of_lt hp), (div_le_iff₀ hp).2 (hl.trans (by simpa [mul_comm] using hh))⟩
theorem meanLog_block_approx (m k : ℕ) (hk : 0 < k) :
    |meanLog k-blockLog m| ≤ Real.log 3 / (2^m:ℕ) + (2^m:ℕ)*Real.log 3 / k := by
  let P := 2^m
  let q := k/P
  let s := k%P
  have hp : 0 < P := Nat.two_pow_pos m
  have hs : s < P := Nat.mod_lt _ hp
  have hks : k = q*P+s := by dsimp [q,s]; rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hpR : (0:ℝ) < P := by exact_mod_cast hp
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hsR : (s:ℝ) ≤ P := by exact_mod_cast (le_of_lt hs)
  have hksR : (k:ℝ) = q*P+s := by exact_mod_cast hks
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hb := logY_many_blocks m q
  change (q:ℝ)*Real.log (d m) ≤ logY (q*P) ∧ logY (q*P) ≤ (q:ℝ)*(Real.log (d m)+Real.log 3) at hb
  have hi := logY_interval (q*P) s
  rw [←hks] at hi
  have hB := blockLog_bounds m
  have hlog : Real.log (d m) = blockLog m * P := by
    unfold blockLog
    change Real.log (d m) = Real.log (d m) / (P:ℝ) * P
    field_simp
  rw [hlog] at hb
  have hlow : blockLog m*(k:ℝ)-P*Real.log 3 ≤ logY k := by
    have hmul := mul_le_mul_of_nonneg_left hsR hB.1
    have hmul2 := mul_le_mul_of_nonneg_right hB.2 (le_of_lt hpR)
    rw [hksR]
    nlinarith [hb.1,hi.1]
  have hupp : logY k ≤ blockLog m*(k:ℝ)+(q:ℝ)*Real.log 3+P*Real.log 3 := by
    have hmul := mul_nonneg hB.1 (Nat.cast_nonneg s)
    have hmul2 := mul_le_mul_of_nonneg_right hsR hl3
    rw [hksR]
    nlinarith [hb.2,hi.2]
  have hq : (q:ℝ) ≤ k/P := by
    apply (le_div_iff₀ hpR).2
    rw [hksR]
    linarith [(show 0 ≤ (s:ℝ) by positivity)]
  have hq2 := mul_le_mul_of_nonneg_right hq hl3
  unfold meanLog
  change |logY k/(k:ℝ)-blockLog m| ≤ Real.log 3/(P:ℝ)+(P:ℝ)*Real.log 3/(k:ℝ)
  rw [abs_le]
  constructor
  · apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ hkR).2
    have hd := div_nonneg hl3 (le_of_lt hpR)
    have hmul := mul_nonneg hd (le_of_lt hkR)
    field_simp [ne_of_gt hpR,ne_of_gt hkR] at *
    nlinarith
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hkR).2
    field_simp [ne_of_gt hpR,ne_of_gt hkR] at *
    nlinarith
theorem meanLog_cauchy : CauchySeq meanLog := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (8*Real.log 3/ε) (show (1:ℝ)<2 by norm_num)
  let P := 2^m
  have hP : (0:ℝ) < (P:ℕ) := by exact_mod_cast Nat.two_pow_pos m
  have hm' : 8*Real.log 3/ε < (P:ℕ) := by
    dsimp [P]
    push_cast
    exact hm
  have h1 : Real.log 3/(P:ℕ) < ε/8 := by
    apply (div_lt_iff₀ hP).2
    have h := (div_lt_iff₀ hε).1 hm'
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (8*(P:ℕ)*Real.log 3/ε)
  refine ⟨N+1,?_⟩
  intro i hi j hj
  have estimate (k : ℕ) (hk : N+1 ≤ k) :
      |meanLog k-blockLog m| < ε/4 := by
    have hk0 : 0 < k := by omega
    have hkR : (0:ℝ) < k := by exact_mod_cast hk0
    have hkN : (N:ℝ) ≤ k := by exact_mod_cast (show N≤k by omega)
    have h2 : (P:ℕ)*Real.log 3/k < ε/8 := by
      apply (div_lt_iff₀ hkR).2
      have hh := (div_lt_iff₀ hε).1 (hN.trans_le hkN)
      linarith
    have hb := meanLog_block_approx m k hk0
    change |meanLog k-blockLog m| ≤ Real.log 3/(P:ℕ)+(P:ℕ)*Real.log 3/k at hb
    linarith
  rw [Real.dist_eq]
  have hh := abs_sub_le (meanLog i) (blockLog m) (meanLog j)
  rw [abs_sub_comm (blockLog m) (meanLog j)] at hh
  linarith [estimate i hi,estimate j hj]
theorem meanLog_exists : ∃ L : ℝ, Tendsto meanLog atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete meanLog_cauchy
def indexK (n : ℕ) : ℕ := n/4 + if n%4=2 then 1 else 0
theorem indexK_bounds (n : ℕ) : 4*indexK n ≤ n+2 ∧ n ≤ 4*indexK n+3 := by
  unfold indexK
  split <;> omega
theorem abs_h_index (n : ℕ) (hn : 8 ≤ n) :
    |h n| = (V (indexK n)).1 ∨ |h n| = (V (indexK n)).2 := by
  unfold indexK
  have hdiv : 0 < n/4 := by omega
  have hq : n/4=(n/4-1)+1 := by omega
  by_cases h0 : n%4=0
  · left
    simp [show n%4≠2 by omega]
    have e : n=4*((n/4-1)+1) := by omega
    rw [e,abs_h_even_a]
    congr
    omega
  by_cases h1 : n%4=1
  · right
    simp [show n%4≠2 by omega]
    have e : n=4*((n/4-1)+1)+1 := by omega
    conv_lhs => rw [e,abs_h_odd_b]
    congr
    omega
  by_cases h2 : n%4=2
  · right
    simp [h2]
    have e : n=4*(n/4+1)-2 := by omega
    conv_lhs => rw [e,abs_h_even_b]
  · left
    simp [h2]
    have e : n=4*((n/4-1)+1)+3 := by omega
    conv_lhs => rw [e,abs_h_odd_a]
    congr
    omega
noncomputable def hMean (n : ℕ) : ℝ := Real.log (|h n|:ℤ)/n
theorem hLog_approx (n : ℕ) (hn : 8≤n) :
    |Real.log (|h n|:ℤ)-logY (indexK n)| ≤ Real.log 3 := by
  have hk : 0 < indexK n := by have := indexK_bounds n; omega
  have hb := V_bounds (indexK n)
  have hr : (V (indexK n)).2 ≤ 3*(V (indexK n)).1 := by
    have e : indexK n=(indexK n-1)+1 := by omega
    conv_lhs => rw [e]
    conv_rhs => rw [e]
    exact V_ratio_lower _
  have hx : (0:ℝ)<(V (indexK n)).1 := by exact_mod_cast (show 0 < (V (indexK n)).1 by omega)
  have hy := y_pos (indexK n)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rcases abs_h_index n hn with ha|ha
  · rw [ha]
    unfold logY
    rw [abs_le]
    constructor
    · have hh : ((V (indexK n)).2:ℝ) ≤ 3*((V (indexK n)).1:ℝ) := by exact_mod_cast hr
      have hi := Real.log_le_log hy hh
      rw [Real.log_mul (by norm_num) (ne_of_gt hx)] at hi
      linarith
    · have hh : ((V (indexK n)).1:ℝ) ≤ 3*((V (indexK n)).2:ℝ) := by exact_mod_cast (show (V (indexK n)).1 ≤ 3*(V (indexK n)).2 by omega)
      have hi := Real.log_le_log hx hh
      rw [Real.log_mul (by norm_num) (ne_of_gt hy)] at hi
      linarith
  · rw [ha]
    simp [logY,hl3]
theorem meanLog_bounds (k : ℕ) : 0 ≤ meanLog k ∧ meanLog k ≤ Real.log 3 := by
  have hh := logY_interval 0 k
  simp [logY_zero] at hh
  have hR : (0:ℝ)≤k := by positivity
  unfold meanLog
  constructor
  · exact div_nonneg hh.1 hR
  · by_cases h0 : k=0
    · subst k
      simp [Real.log_nonneg (show (1:ℝ)≤3 by norm_num)]
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h0)).2 (by simpa [mul_comm] using hh.2)
theorem hMean_approx (n : ℕ) (hn : 8≤n) :
    |hMean n-meanLog (indexK n)/4| ≤ 2*Real.log 3/n := by
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let k := indexK n
  have hk : 0<k := by have := indexK_bounds n; dsimp [k]; omega
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hb := indexK_bounds n
  have hb1 : 4*(k:ℝ)≤n+2 := by exact_mod_cast hb.1
  have hb2 : (n:ℝ)≤4*k+3 := by exact_mod_cast hb.2
  have hl := hLog_approx n hn
  change |Real.log (|h n|:ℤ)-logY k| ≤ Real.log 3 at hl
  have hm := meanLog_bounds k
  have he : logY k = meanLog k * k := by
    unfold meanLog
    field_simp
  rw [he,abs_le] at hl
  have hdiff1 : -(3:ℝ) ≤ 4*(k:ℝ)-n := by linarith
  have hdiff2 : 4*(k:ℝ)-n ≤ 2 := by linarith
  have hprod1 := mul_le_mul_of_nonneg_right hdiff1 hm.1
  have hprod2 := mul_le_mul_of_nonneg_right hdiff2 hm.1
  unfold hMean
  change |Real.log (|h n|:ℤ)/(n:ℝ)-meanLog k/4| ≤ 2*Real.log 3/(n:ℝ)
  rw [abs_le]
  constructor
  · apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ hnR).2
    field_simp [ne_of_gt hnR]
    nlinarith [hl.1,hl.2,hm.2]
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hnR).2
    field_simp [ne_of_gt hnR]
    nlinarith [hl.1,hl.2,hm.2]
theorem hMean_limit : ∃ L : ℝ, Tendsto hMean atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := meanLog_exists
  refine ⟨L/4,?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨K,hK⟩ := hL ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (4*Real.log 3/ε)
  refine ⟨max (max 8 (4*K+3)) (N+1),?_⟩
  intro n hn
  have h8 : 8≤n := by omega
  have hkn : K ≤ indexK n := by have hh := indexK_bounds n; omega
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hNn : (N:ℝ)≤n := by exact_mod_cast (show N≤n by omega)
  have h2 : 2*Real.log 3/(n:ℝ)<ε/2 := by
    apply (div_lt_iff₀ hnR).2
    have hh := (div_lt_iff₀ hε).1 (hN.trans_le hNn)
    linarith
  have hh := hMean_approx n h8
  have hi := hK (indexK n) hkn
  rw [Real.dist_eq] at hi ⊢
  have hsplit := abs_sub_le (hMean n) (meanLog (indexK n)/4) (L/4)
  have he : |meanLog (indexK n)/4-L/4| = |meanLog (indexK n)-L|/4 := by
    rw [←sub_div,abs_div]
    norm_num
  rw [he] at hsplit
  linarith
noncomputable def hRoot (n : ℕ) : ℝ :=
  ((|h n|:ℤ):ℝ)^((1:ℝ)/n)
theorem result : ∃ g : ℝ, 0 < g ∧ Tendsto hRoot atTop (𝓝 g) := by
  obtain ⟨L,hL⟩ := hMean_limit
  refine ⟨Real.exp L,Real.exp_pos L,?_⟩
  have hE : Tendsto (fun n => Real.exp (hMean n)) atTop (𝓝 (Real.exp L)) :=
    (Real.continuous_exp.continuousAt.tendsto).comp hL
  apply hE.congr'
  filter_upwards [eventually_ge_atTop (8:ℕ)] with n hn
  have hk : 0 < indexK n := by have := indexK_bounds n; omega
  have hx : 0 < |h n| := by
    obtain ⟨k,hk'⟩ : ∃ k, indexK n=k+1 := ⟨indexK n-1,by omega⟩
    rcases abs_h_index n hn with ha|ha
    · rw [ha,hk']; exact V_positive k
    · rw [ha]; exact (V_bounds _).2.1
  have hxR : (0:ℝ)<(|h n|:ℤ) := by exact_mod_cast hx
  unfold hRoot hMean
  rw [Real.rpow_def_of_pos hxR]
  congr 1
  ring
end D5.S1.Recurrence.Asymptotic.LipkaUlasDyadicGrowth
