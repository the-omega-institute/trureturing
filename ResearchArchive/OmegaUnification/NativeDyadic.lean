import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace NativeWords
open Real Filter
open scoped Topology
noncomputable section

def windowRate (n : ℕ) : ℝ := log n ^ 2 / n
def delta2 (f : ℕ → ℝ) (n : ℕ) := f n - f (2*n)
def controlled (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |f n| ≤ C*windowRate n

theorem rate_contract : ∀ᶠ n in atTop, 4*windowRate (2*n) ≤ 3*windowRate n := by
  filter_upwards [eventually_ge_atTop 32] with n hn
  have hn' : (32:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hlog : 5*log 2 ≤ log n := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^5)
      (show (2:ℝ)^5 ≤ n by norm_num; exact hn)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold windowRate
  push_cast
  rw [Real.log_mul (by norm_num) hp.ne']
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog)
    (show 0 ≤ log n + log 2 by linarith)]

theorem twice_top : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [eventually_ge_atTop b] with n hn
  omega

theorem delta_zero (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (delta2 f) atTop (𝓝 0) := by
  unfold delta2
  simpa [Function.comp_def] using hf.sub (hf.comp twice_top)

theorem recover (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (hd : controlled (delta2 f)) : controlled f := by
  obtain ⟨C,hC,h⟩ := hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  by_contra! hbad
  let excess (m : ℕ) := |f m| - 4*C*windowRate m
  have pos : 0 < excess n := sub_pos.mpr hbad
  have step (m : ℕ) (hm : N ≤ m) : excess m ≤ excess (2*m) := by
    obtain ⟨h1,h2⟩ := hN m hm
    unfold delta2 at h1
    unfold excess
    linarith [abs_sub_abs_le_abs_sub (f m) (f (2*m)),mul_le_mul_of_nonneg_left h2 hC]
  have reach (k : ℕ) : ∃ m, n+k ≤ m ∧ excess n ≤ excess m := by
    induction k with
    | zero => exact ⟨n,le_rfl,le_rfl⟩
    | succ k ih =>
      obtain ⟨m,hm,he⟩ := ih
      exact ⟨2*m,by omega,he.trans (step m (by omega))⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hf.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < excess n by simpa using pos)))
  obtain ⟨m,hm,he⟩ := reach K
  have hu : |f m| < excess n := hK m (by omega)
  have hr : 0 ≤ 4*C*windowRate m := by unfold windowRate; positivity
  exact (hu.trans_le he).not_ge (sub_le_self _ hr)

theorem forward (f : ℕ → ℝ) (h : controlled f) : controlled (delta2 f) := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hf, twice_top.eventually hf, rate_contract] with n h1 h2 h3
  have h4 : 0 ≤ C*windowRate n := (abs_nonneg _).trans h1
  unfold delta2
  linarith [abs_sub (f n) (f (2*n)),mul_le_mul_of_nonneg_left h3 hC]

def threeScale (f : ℕ → ℝ) (n : ℕ) := f n - 2*f (2*n) + f (4*n)

theorem three_scale_rate (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    controlled (threeScale f) ↔ controlled f := by
  have he : threeScale f = delta2 (delta2 f) := by
    funext n
    unfold threeScale delta2
    rw [show 2*(2*n) = 4*n by omega]
    ring
  rw [he]
  exact ⟨fun h => recover f hf (recover _ (delta_zero f hf) h),
    fun h => forward _ (forward _ h)⟩

def centered (U : ℕ → ℝ) (c : ℝ) (n : ℕ) := U n - 2*log n - c

theorem cancel_trend (U : ℕ → ℝ) (c : ℝ) :
    threeScale U =ᶠ[atTop] threeScale (centered U c) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold threeScale centered
  push_cast
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hn',
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hn',
      show log 4 = 2*log 2 by
        rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring]
  ring

theorem raw_rate (U : ℕ → ℝ) (c : ℝ) (h : Tendsto (centered U c) atTop (𝓝 0)) :
    Tendsto (threeScale U) atTop (𝓝 0) ∧
    (controlled (threeScale U) ↔ controlled (centered U c)) := by
  have eq := cancel_trend U c
  constructor
  · apply Tendsto.congr' eq.symm
    have he : threeScale (centered U c) = delta2 (delta2 (centered U c)) := by
      funext n
      unfold threeScale delta2
      rw [show 2*(2*n) = 4*n by omega]
      ring
    rw [he]
    exact delta_zero _ (delta_zero _ h)
  · rw [← three_scale_rate _ h]
    constructor
    · rintro ⟨C,hC,hb⟩
      exact ⟨C,hC,(eq.and hb).mono fun _ hn => by rw [← hn.1]; exact hn.2⟩
    · rintro ⟨C,hC,hb⟩
      exact ⟨C,hC,(eq.and hb).mono fun _ hn => by rw [hn.1]; exact hn.2⟩

def circular (x : ℝ) : ℝ := ⨅ m : ℤ, |x - 256*(m:ℝ)|

theorem circular_small (x : ℝ) (hx : |x| ≤ 128) : circular x = |x| := by
  unfold circular
  apply le_antisymm
  · have hb : BddBelow (Set.range (fun m : ℤ => |x - 256*(m:ℝ)|)) :=
      ⟨0,by rintro _ ⟨m,rfl⟩; exact abs_nonneg _⟩
    simpa using ciInf_le hb (0 : ℤ)
  · apply le_ciInf
    intro m
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have hu : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      exact hx.trans ((show 128 ≤ x-256*(m:ℝ) by linarith [(abs_le.mp hx).1]).trans
        (le_abs_self _))
    · simp [hm]
    · have hl : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      exact hx.trans ((show 128 ≤ -(x-256*(m:ℝ)) by linarith [(abs_le.mp hx).2]).trans
        (neg_le_abs _))

theorem circular_shift (x : ℝ) (k : ℤ) :
    circular (x+256*(k:ℝ)) = circular x := by
  unfold circular
  let f := fun m : ℤ => |x+256*(k:ℝ)-256*(m:ℝ)|
  have he : (⨅ m, f ((Equiv.addRight k) m)) = ⨅ m, f m :=
    (Equiv.addRight k).iInf_comp
  refine he.symm.trans ?_
  apply iInf_congr
  intro m
  simp only [f,Equiv.coe_addRight,Int.cast_add]
  congr 1
  ring

theorem three_shift (U : ℕ → ℝ) (k : ℕ → ℤ) (n : ℕ) :
    circular (threeScale (fun j => U j+256*(k j:ℝ)) n) = circular (threeScale U n) := by
  rw [← circular_shift (threeScale U n) (k n-2*k (2*n)+k (4*n))]
  unfold threeScale
  push_cast
  congr 1
  ring

theorem modular_rate (U : ℕ → ℝ) (c : ℝ) (k : ℕ → ℤ)
    (h : Tendsto (centered U c) atTop (𝓝 0)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      circular (threeScale (fun j => U j+256*(k j:ℝ)) n) ≤ C*windowRate n) ↔
      controlled (centered U c) := by
  obtain ⟨hz,hr⟩ := raw_rate U c h
  have he : ∀ᶠ n in atTop,
      circular (threeScale (fun j => U j+256*(k j:ℝ)) n) = |threeScale U n| := by
    filter_upwards [hz.abs.eventually (gt_mem_nhds
      (show |(0:ℝ)| < 128 by norm_num))] with n hn
    rw [three_shift, circular_small _ hn.le]
  rw [← hr]
  constructor
  · rintro ⟨C,hC,hb⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [he,hb] with n en bn
    exact en.ge.trans bn
  · rintro ⟨C,hC,hb⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [he,hb] with n en bn
    exact en.le.trans bn

theorem paired_log (n d : ℝ) (hn : 2 ≤ n) (hd : d^2 ≤ n) :
    |log (n+d) + log (n-d) - 2*log n| ≤ 2/n := by
  have hp : 0 < n := by linarith
  have ha : 0 < n+d := by nlinarith
  have hb : 0 < n-d := by nlinarith
  have hq : 0 < n^2-d^2 := by nlinarith
  have he : log (n+d) + log (n-d) - 2*log n = log ((n^2-d^2)/n^2) := by
    rw [← Real.log_mul ha.ne' hb.ne', Real.log_div hq.ne' (by positivity),
      Real.log_pow, show (n+d)*(n-d) = n^2-d^2 by ring]
    norm_num
  rw [he, abs_le]
  have hpos : 0 < (n^2-d^2)/n^2 := by positivity
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos hpos)
    rw [inv_div]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hd hp.le]
  · apply le_trans (Real.log_le_sub_one_of_pos hpos)
    have h : (n^2-d^2)/n^2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [show 0 < 2/n by positivity]

open Finset

def windowLog (n : ℝ) (h : ℕ) : ℝ :=
  (∑ i ∈ range h, ∑ j ∈ range h, log (n+((i:ℝ)-j))) / (h:ℝ)^2

theorem window_log_bound (n : ℝ) (h : ℕ) (hn : 2 ≤ n)
    (hh : 0 < h) (hw : (h:ℝ)^2 ≤ n) :
    |windowLog n h - log n| ≤ 1/n := by
  let F := fun i j : ℕ => log (n+((i:ℝ)-j))
  have aux (i : ℕ) (hi : i ∈ range h) (j : ℕ) (hj : j ∈ range h) :
      |F i j + F j i - 2*log n| ≤ 2/n := by
    have hi' : (i:ℝ) < h := by exact_mod_cast mem_range.mp hi
    have hj' : (j:ℝ) < h := by exact_mod_cast mem_range.mp hj
    have hd : ((i:ℝ)-j)^2 ≤ n := by
      apply le_trans _ hw
      have ha : - (h:ℝ) ≤ (i:ℝ)-j := by linarith [Nat.cast_nonneg (α:=ℝ) i]
      have hb : (i:ℝ)-j ≤ h := by linarith [Nat.cast_nonneg (α:=ℝ) j]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    unfold F
    rw [show n+((j:ℝ)-i) = n-((i:ℝ)-j) by ring]
    exact paired_log _ _ hn hd
  have tot : |∑ i ∈ range h, ∑ j ∈ range h, (F i j + F j i - 2*log n)| ≤
      ∑ _i ∈ range h, ∑ _j ∈ range h, (2/n) := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    exact sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (aux i hi))
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at tot
  rw [sum_comm (f := fun i j => F j i)] at tot
  unfold windowLog
  change |(∑ i ∈ range h, ∑ j ∈ range h, F i j) / (h:ℝ)^2 - log n| ≤ _
  rw [abs_le] at tot ⊢
  rw [show 2/n = 2*(1/n) by ring] at tot
  have hp : 0 < (h:ℝ)^2 := by positivity
  rw [le_sub_iff_add_le, le_div_iff₀ hp,sub_le_iff_le_add,div_le_iff₀ hp]
  constructor <;> linarith

theorem dyadic_window_log (m n : ℕ) (hn : 2 ≤ n) (hm : 2^m ≤ n) :
    |windowLog n (Nat.sqrt (2^m)) - log n| ≤ 1/n := by
  apply window_log_bound
  · exact_mod_cast hn
  · exact Nat.sqrt_pos.mpr (by positivity)
  · exact_mod_cast (Nat.sqrt_le' (2^m)).trans hm

def symmetricMean (f : ℕ → ℝ) (n h : ℕ) : ℝ :=
  (∑ i ∈ range h, ∑ j ∈ range h, f (n+i-j)) / (h:ℝ)^2

theorem mean_bound (f : ℕ → ℝ) (n h : ℕ) (b : ℝ) (hh : 0 < h)
    (hf : ∀ i ∈ range h, ∀ j ∈ range h, |f (n+i-j)| ≤ b) :
    |symmetricMean f n h| ≤ b := by
  have hm : |∑ i ∈ range h, ∑ j ∈ range h, f (n+i-j)| ≤
      ∑ _i ∈ range h, ∑ _j ∈ range h, b := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    exact sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hf i hi))
  simp only [sum_const,card_range,nsmul_eq_mul] at hm
  rw [symmetricMean,abs_div,abs_of_nonneg (sq_nonneg (h:ℝ)),
    div_le_iff₀ (by positivity)]
  exact hm.trans_eq (by ring)

theorem mean_zero (f : ℕ → ℝ) (H : ℕ → ℕ)
    (hf : Tendsto f atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, 0 < H n ∧ (H n)^2 ≤ n) :
    Tendsto (fun n => symmetricMean f n (H n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hf ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hf (ε/2) (by positivity))
  filter_upwards [hw,eventually_ge_atTop (2*N+2)] with n hn hn'
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (mean_bound f n (H n) (ε/2) hn.1 ?_) (by linarith)
  intro i hi j hj
  have hd : 2*H n ≤ n+1 := by nlinarith [hn.2]
  have hj' := mem_range.mp hj
  have ht := hN (n+i-j) (by omega)
  rw [Real.dist_eq,sub_zero] at ht
  exact ht.le

theorem window_transfer (U f e : ℕ → ℝ) (H : ℕ → ℕ) (c : ℝ)
    (hf : Tendsto f atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, 0 < H n ∧ (H n)^2 ≤ n)
    (hu : ∀ᶠ n in atTop, centered U c n = symmetricMean f n (H n) + e n) :
    Tendsto (centered U c) atTop (𝓝 0) ∧
    (controlled (threeScale U) ↔ controlled (centered U c)) := by
  have hlim : Tendsto (centered U c) atTop (𝓝 0) := by
    have eq : centered U c =ᶠ[atTop] (fun n => symmetricMean f n (H n) + e n) := hu
    apply Tendsto.congr' eq.symm
    simpa using (mean_zero f H hf hw).add he
  exact ⟨hlim, (raw_rate U c hlim).2⟩

def diff (f : ℕ → ℝ) (n : ℕ) := f (n+1) - f n

theorem backward_sum (f : ℕ → ℝ) (n h : ℕ) (hn : h ≤ n) :
    (∑ j ∈ range h, diff f (n-j)) = f (n+1) - f (n+1-h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih (by omega), diff,
      show n-h+1 = n+1-h by omega, show n+1-(h+1) = n-h by omega]
    ring

theorem forward_sum (f : ℕ → ℝ) (n h : ℕ) :
    (∑ i ∈ range h, diff f (n+i)) = f (n+h) - f n := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, ih, diff, ← Nat.add_assoc]
    ring

theorem feedback_corners (f : ℕ → ℝ) (n h : ℕ) (hn : h ≤ n) :
    symmetricMean (diff (diff f)) n h =
      (f (n+1+h) - 2*f (n+1) + f (n+1-h)) / (h:ℝ)^2 := by
  have row (i : ℕ) : (∑ j ∈ range h, diff (diff f) (n+i-j)) =
      diff f (n+1+i) - diff f (n+1-h+i) := by
    rw [backward_sum (diff f) (n+i) h (by omega),
      show n+i+1-h = n+1-h+i by omega, show n+i+1 = n+1+i by omega]
  unfold symmetricMean
  simp only [row, sum_sub_distrib, forward_sum, show n+1-h+h = n+1 by omega]
  ring

theorem feedback_bound (f : ℕ → ℝ) (B : ℝ) (hb : ∀ j, |f j| ≤ B)
    (n h : ℕ) (hn : h ≤ n) :
    |symmetricMean (diff (diff f)) n h| ≤ 4*B/(h:ℝ)^2 := by
  rw [feedback_corners f n h hn,abs_div,abs_of_nonneg (sq_nonneg (h:ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [abs_le]
  have ha := abs_le.mp (hb (n+1+h))
  have hc := abs_le.mp (hb (n+1))
  have hd := abs_le.mp (hb (n+1-h))
  constructor <;> linarith

theorem dyadic_feedback (f : ℕ → ℝ) (B : ℝ) (hb : ∀ j, |f j| ≤ B)
    (n X : ℕ) (hx : 0 < X) (hl : X ≤ n) (hu : n < 2*X) :
    |symmetricMean (diff (diff f)) n (Nat.sqrt X)| ≤ 32*B/n := by
  have hs := Nat.sqrt_pos.mpr hx
  have ht := Nat.lt_succ_sqrt X
  have hc : n ≤ 8*(Nat.sqrt X)^2 := by
    nlinarith [Nat.mul_le_mul_left (Nat.sqrt X) hs]
  have hc' : (n:ℝ) ≤ 8*(Nat.sqrt X:ℝ)^2 := by exact_mod_cast hc
  have hn : 0 < n := hx.trans_le hl
  have hp : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  apply (feedback_bound f B hb n _ ((Nat.sqrt_le_self X).trans hl)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hc' hp]

theorem feedback_zero (f : ℕ → ℝ) (B : ℝ) (hb : ∀ j, |f j| ≤ B)
    (X : ℕ → ℕ) (hw : ∀ᶠ n in atTop, 0 < X n ∧ X n ≤ n ∧ n < 2*X n) :
    Tendsto (fun n => symmetricMean (diff (diff f)) n (Nat.sqrt (X n))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 32*B/(n:ℝ)) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    simpa using (tendsto_natCast_atTop_atTop.inv_tendsto_atTop
      (𝕜 := ℝ)).const_mul (32*B)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hw,ht.eventually (gt_mem_nhds hε)] with n hn hu
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (dyadic_feedback f B hb n (X n) hn.1 hn.2.1 hn.2.2) hu

def drive (x e : ℕ → ℝ) (j : ℕ) : ℝ :=
  x j + (64 * e (j-1) - 20 * e (j-4) + e (j-16)) / 45

def bitSign (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

theorem drive_state_bound (x e : ℕ → ℝ) (hz : e 0 = 0)
    (hx : ∀ j, 0 < j → |x j| ≤ 9/128)
    (he : ∀ j, 0 < j → e j = drive x e j - bitSign (drive x e j)) :
    ∀ j, |e j| ≤ 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · simp [hj, hz]
    have hp : 0 < j := by omega
    have hv : |drive x e j| ≤ 2 := by
      have a := abs_le.mp (ih (j-1) (by omega))
      have b := abs_le.mp (ih (j-4) (by omega))
      have c := abs_le.mp (ih (j-16) (by omega))
      have d := abs_le.mp (hx j hp)
      unfold drive
      rw [abs_le]
      constructor <;> linarith
    rw [he j hp, abs_le]
    have hh := abs_le.mp hv
    unfold bitSign
    split <;> constructor <;> linarith

def filterQ (e : ℕ → ℝ) (j : ℕ) : ℝ :=
  (45 * e (j-0) +
    71 * e (j-1) +
    78 * e (j-2) +
    66 * e (j-3) +
    55 * e (j-4) +
    45 * e (j-5) +
    36 * e (j-6) +
    28 * e (j-7) +
    21 * e (j-8) +
    15 * e (j-9) +
    10 * e (j-10) +
    6 * e (j-11) +
    3 * e (j-12) +
    1 * e (j-13)) / 45

theorem filterQ_bound (e : ℕ → ℝ) (hb : ∀ j, |e j| ≤ 1) (j : ℕ) :
    |filterQ e j| ≤ 480/45 := by
  have h0 := abs_le.mp (hb (j-0))
  have h1 := abs_le.mp (hb (j-1))
  have h2 := abs_le.mp (hb (j-2))
  have h3 := abs_le.mp (hb (j-3))
  have h4 := abs_le.mp (hb (j-4))
  have h5 := abs_le.mp (hb (j-5))
  have h6 := abs_le.mp (hb (j-6))
  have h7 := abs_le.mp (hb (j-7))
  have h8 := abs_le.mp (hb (j-8))
  have h9 := abs_le.mp (hb (j-9))
  have h10 := abs_le.mp (hb (j-10))
  have h11 := abs_le.mp (hb (j-11))
  have h12 := abs_le.mp (hb (j-12))
  have h13 := abs_le.mp (hb (j-13))
  unfold filterQ
  rw [abs_le]
  constructor <;> linarith

def shiftedQ (e : ℕ → ℝ) (n : ℕ) := -filterQ e (n-2)

theorem bit_diff (x e : ℕ → ℝ)
    (he : ∀ j, 0 < j → e j = drive x e j - bitSign (drive x e j)) (n : ℕ) :
    bitSign (drive x e (n+1)) - x (n+1) = diff (diff (diff (shiftedQ e))) n := by
  have h := he (n+1) (by omega)
  rw [show bitSign (drive x e (n+1)) = drive x e (n+1) - e (n+1) by linarith]
  unfold diff shiftedQ
  rw [show n+1+1+1-2 = n+1 by omega, show n+1+1-2 = n by omega,
      show n+1-2 = n-1 by omega]
  unfold drive filterQ
  have step (k : ℕ) : n+1-k.succ = n-k := by omega
  simp only [Nat.sub_sub, Nat.sub_zero, Nat.reduceAdd, step]
  ring

def bitPrefix (x e : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, (bitSign (drive x e (i+1)) - x (i+1))

theorem prefix_diff (x e : ℕ → ℝ)
    (he : ∀ j, 0 < j → e j = drive x e j - bitSign (drive x e j)) :
    bitPrefix x e = diff (diff (shiftedQ e)) := by
  funext n
  unfold bitPrefix
  simp only [bit_diff x e he]
  have h := forward_sum (diff (diff (shiftedQ e))) 0 n
  simp only [zero_add] at h
  rw [h]
  simp [diff, shiftedQ]

def normalizedInput (d : ℕ → ℝ) (j : ℕ) := d j / (128 * (j:ℝ)^2)

theorem bit_window (d e : ℕ → ℝ) (hz : e 0 = 0)
    (hd : ∀ j, 0 < j → 0 ≤ d j ∧ d j ≤ 9*(j:ℝ)^2)
    (he : ∀ j, 0 < j → e j = drive (normalizedInput d) e j -
      bitSign (drive (normalizedInput d) e j)) :
    (∀ n X : ℕ, 0 < X → X ≤ n → n < 2*X →
      |symmetricMean (bitPrefix (normalizedInput d) e) n (Nat.sqrt X)| ≤
        32*(480/45)/(n:ℝ)) ∧
    (∀ X : ℕ → ℕ, (∀ᶠ n in atTop, 0 < X n ∧ X n ≤ n ∧ n < 2*X n) →
      Tendsto (fun n => symmetricMean (bitPrefix (normalizedInput d) e) n
        (Nat.sqrt (X n))) atTop (𝓝 0)) := by
  have hx : ∀ j, 0 < j → |normalizedInput d j| ≤ 9/128 := by
    intro j hj
    obtain ⟨h0,h9⟩ := hd j hj
    unfold normalizedInput
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hb := drive_state_bound _ _ hz hx he
  have hq : ∀ j, |shiftedQ e j| ≤ 480/45 := by
    intro j
    rw [shiftedQ, abs_neg]
    exact filterQ_bound e hb _
  rw [prefix_diff _ _ he]
  exact ⟨dyadic_feedback _ _ hq, feedback_zero _ _ hq⟩

def bitState (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else
    let v := x j + (64 * bitState x (j-1) - 20 * bitState x (j-4) +
      bitState x (j-16)) / 45
    v - bitSign v
termination_by j
decreasing_by all_goals omega

theorem bitState_step (x : ℕ → ℝ) (j : ℕ) (hj : 0 < j) :
    bitState x j = drive x (bitState x) j - bitSign (drive x (bitState x) j) := by
  rw [bitState, ite_eq_right (Nat.ne_of_gt hj)]
  rfl

theorem bitState_unique (x e : ℕ → ℝ) (hz : e 0 = 0)
    (he : ∀ j, 0 < j → e j = drive x e j - bitSign (drive x e j)) :
    e = bitState x := by
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · rw [hj, hz, bitState, ite_eq_left rfl]
    have hp : 0 < j := by omega
    rw [he j hp, bitState_step x j hp]
    unfold drive
    rw [ih (j-1) (by omega), ih (j-4) (by omega), ih (j-16) (by omega)]

theorem output_zero (d : ℕ → ℝ)
    (hd : ∀ j, 0 < j → 0 ≤ d j ∧ d j ≤ 9*(j:ℝ)^2)
    (X : ℕ → ℕ) (hw : ∀ᶠ n in atTop, 0 < X n ∧ X n ≤ n ∧ n < 2*X n) :
    Tendsto (fun n => symmetricMean (bitPrefix (normalizedInput d)
      (bitState (normalizedInput d))) n (Nat.sqrt (X n))) atTop (𝓝 0) := by
  exact (bit_window d _ (by rw [bitState, ite_eq_left rfl]) hd
    (bitState_step (normalizedInput d))).2 X hw

open ArithmeticFunction

def primeMass (S : Finset ℕ) (k : ℕ) : ℝ :=
  if k ∈ S then 0 else vonMangoldt k / (k : ℝ)

def leftTail (S : Finset ℕ) (j : ℕ) : ℝ :=
  ∑ k ∈ Ioc (j^2) ((j+1)^2),
    primeMass S k * (((j:ℝ)+1)^2 - k) / (((j:ℝ)+1)^2 - (j:ℝ)^2)

theorem mass_bounds (S : Finset ℕ) (k : ℕ) :
    0 ≤ primeMass S k ∧ primeMass S k ≤ Real.log k / (k:ℝ) := by
  have hl : 0 ≤ log (k:ℝ) := vonMangoldt_nonneg.trans vonMangoldt_le_log
  unfold primeMass
  split
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by positivity, div_le_div_of_nonneg_right vonMangoldt_le_log (by positivity)⟩

theorem interval_mass (S : Finset ℕ) (j : ℕ) (hj : 0 < j) :
    (∑ k ∈ Ioc (j^2) ((j+1)^2), primeMass S k) ≤ 6 * log (j+1:ℝ) / j := by
  have hlog : 0 ≤ log (j+1:ℝ) := log_nonneg (by simp)
  have term (k : ℕ) (hk : k ∈ Ioc (j^2) ((j+1)^2)) :
      primeMass S k ≤
        2 * log (j+1:ℝ) / (j:ℝ)^2 := by
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hk
    have a : (j:ℝ)^2 < k := by exact_mod_cast ha
    have b : (k:ℝ) ≤ ((j:ℝ)+1)^2 := by exact_mod_cast hb
    obtain ⟨_,hu⟩ := mass_bounds S k
    have hl := Real.log_le_log (lt_trans (by positivity) a) b
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    apply hu.trans
    exact (div_le_div_of_nonneg_right hl (Nat.cast_nonneg k)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) a.le)
  apply (sum_le_sum term).trans
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc,
    show (j+1)^2 - j^2 = 2*j+1 by rw [show (j+1)^2 = 2*j+1+j^2 by ring, Nat.add_sub_cancel]]
  push_cast
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast hj)) hlog]

def squareMass (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Ioc 0 (n^2), primeMass S k

def nodeMass (S : Finset ℕ) (j : ℕ) : ℝ :=
  ((∑ k ∈ Ioc ((j-1)^2) (j^2), primeMass S k) - leftTail S (j-1)) + leftTail S j

theorem node_prefix (S : Finset ℕ) (n : ℕ) :
    (∑ i ∈ range n, nodeMass S (i+1)) = squareMass S n + leftTail S n := by
  induction n with
  | zero =>
    have h : Ioc (0 : ℕ) 1 = {1} := Nat.Ioc_succ_singleton 0
    simp [squareMass, leftTail, h]
  | succ n ih =>
    have h : squareMass S n + (∑ k ∈ Ioc (n^2) ((n+1)^2), primeMass S k) =
        squareMass S (n+1) := by
      unfold squareMass
      exact sum_Ioc_consecutive (primeMass S) (Nat.zero_le (n^2))
        (Nat.pow_le_pow_left (Nat.le_succ n) 2)
    rw [sum_range_succ, ih, nodeMass, Nat.add_sub_cancel, ← h]
    ring

theorem near_mass (S : Finset ℕ) (j k : ℕ) (hj : 0 < j) (hk : (j-1)^2 < k) :
    primeMass S k ≤ 2 / (j:ℝ) := by
  have jp : 0 < (j:ℝ) := by exact_mod_cast hj
  have kp : 0 < (k:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hk
  have h : ((j:ℝ)-1)^2 < k := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ j from hj)]
    exact_mod_cast hk
  have hl := Real.log_le_sub_one_of_pos (div_pos kp jp)
  rw [Real.log_div kp.ne' jp.ne'] at hl
  have ha : (j:ℝ)-2 ≤ (k:ℝ)/j := by rw [le_div_iff₀ jp]; nlinarith
  apply (mass_bounds S k).2.trans
  rw [div_le_iff₀ kp, div_mul_eq_mul_div, mul_div_assoc]
  linarith [Real.log_le_sub_one_of_pos jp]

theorem tail_split (S : Finset ℕ) (j : ℕ) :
    0 ≤ leftTail S j ∧ leftTail S j ≤ ∑ k ∈ Ioc (j^2) ((j+1)^2), primeMass S k := by
  have gap : 0 < ((j:ℝ)+1)^2 - (j:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  unfold leftTail
  constructor
  · apply sum_nonneg
    intro k hk
    have b : (k:ℝ) ≤ ((j:ℝ)+1)^2 := by exact_mod_cast (mem_Ioc.mp hk).2
    exact div_nonneg (mul_nonneg (mass_bounds S k).1 (sub_nonneg.mpr b)) gap.le
  · apply sum_le_sum
    intro k hk
    have a : (j:ℝ)^2 < k := by exact_mod_cast (mem_Ioc.mp hk).1
    rw [div_le_iff₀ gap]
    exact mul_le_mul_of_nonneg_left (by linarith) (mass_bounds S k).1

theorem tail_bounds (S : Finset ℕ) (j : ℕ) (hj : 0 < j) :
    0 ≤ leftTail S j ∧ leftTail S j ≤ 6 * log (j+1:ℝ) / j :=
  ⟨(tail_split S j).1, (tail_split S j).2.trans (interval_mass S j hj)⟩

theorem interpolation_bound (S : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    |(∑ i ∈ range n, nodeMass S (i+1)) - squareMass S n| ≤ 6 * log (n+1:ℝ) / n := by
  rw [node_prefix, add_sub_cancel_left, abs_of_nonneg (tail_bounds S n hn).1]
  exact (tail_bounds S n hn).2

theorem node_bound (S : Finset ℕ) (j : ℕ) (hj : 0 < j) :
    0 ≤ nodeMass S j ∧ nodeMass S j ≤ 8 := by
  have h := tail_split S (j-1)
  rw [Nat.sub_add_cancel hj] at h
  have g := tail_split S j
  unfold nodeMass
  refine ⟨add_nonneg (sub_nonneg.mpr h.2) g.1, ?_⟩
  apply (add_le_add (sub_le_self _ h.1) g.2).trans
  rw [sum_Ioc_consecutive _ (Nat.pow_le_pow_left (Nat.sub_le j 1) 2)
    (Nat.pow_le_pow_left (Nat.le_succ j) 2)]
  apply (sum_le_sum fun k hk => near_mass S j k hj (mem_Ioc.mp hk).1).trans
  have hc : (j+1)^2 - (j-1)^2 = 4*j := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Nat.succ_sub_one, show (m.succ+1)^2 = 4*m.succ+m^2 by simp only [Nat.succ_eq_add_one]; ring,
      Nat.add_sub_cancel]
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, hc]
  push_cast
  field_simp
  norm_num

def primeInput (S : Finset ℕ) (j : ℕ) := nodeMass S j / 128

def primeReading (S : Finset ℕ) (n : ℕ) :=
  128 * ∑ i ∈ range n, bitSign (drive (primeInput S) (bitState (primeInput S)) (i+1))

theorem reading_split (S : Finset ℕ) (n : ℕ) :
    primeReading S n - squareMass S n =
      128 * bitPrefix (primeInput S) (bitState (primeInput S)) n + leftTail S n := by
  unfold primeReading bitPrefix
  rw [sum_sub_distrib, mul_sub, Finset.mul_sum  (range n) (fun i => primeInput S (i+1))]
  have h (i : ℕ) : 128 * primeInput S (i+1) = nodeMass S (i+1) := by
    unfold primeInput
    ring
  simp only [h, node_prefix]
  ring

theorem prime_feedback (S : Finset ℕ) (n X : ℕ) (hx : 0 < X)
    (hl : X ≤ n) (hu : n < 2*X) :
    |symmetricMean (bitPrefix (primeInput S) (bitState (primeInput S))) n
      (Nat.sqrt X)| ≤ 32*(480/45)/(n:ℝ) := by
  have hb : ∀ j, 0 < j → |primeInput S j| ≤ 9/128 := by
    intro j hj
    obtain ⟨a,b⟩ := node_bound S j hj
    unfold primeInput
    rw [abs_of_nonneg (by positivity)]
    linarith
  have he := drive_state_bound (primeInput S) (bitState (primeInput S))
    (by rw [bitState, ite_eq_left rfl]) hb (bitState_step _)
  rw [prefix_diff _ _ (bitState_step _)]
  apply dyadic_feedback _ _ _ n X hx hl hu
  intro j
  rw [shiftedQ, abs_neg]
  exact filterQ_bound _ he _

theorem tail_mean (S : Finset ℕ) (n h : ℕ) (hn : 2 ≤ n) (hp : 0 < h)
    (hh : h^2 ≤ n) :
    |symmetricMean (leftTail S) n h| ≤ 24 * Real.log n / n := by
  apply mean_bound _ _ _ _ hp
  intro i hi j hj
  have hd : 2*h ≤ n+1 := by nlinarith
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  let m := n+i-j
  have hm : 0 < m := by unfold m; omega
  have hl : (n:ℝ) ≤ 2*m := by exact_mod_cast (show n ≤ 2*m by unfold m; omega)
  have hu : (m:ℝ)+1 ≤ (n:ℝ)^2 := by
    have a : m+1 ≤ 2*n := by unfold m; omega
    exact_mod_cast (show m+1 ≤ n^2 by nlinarith)
  have l := Real.log_le_log (by positivity) hu
  rw [Real.log_pow, Nat.cast_ofNat] at l
  obtain ⟨ha,hb⟩ := tail_bounds S m hm
  change |leftTail S m| ≤ _
  rw [abs_of_nonneg ha]
  apply hb.trans
  have p : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hl p]

def observed (S : Finset ℕ) (X : ℕ → ℕ) (n : ℕ) :=
  symmetricMean (primeReading S) n (Nat.sqrt (X n))

theorem mean_split (S : Finset ℕ) (c : ℝ) (n h : ℕ) (hp : 0 < h) (hh : h^2 ≤ n) :
    symmetricMean (primeReading S) n h - 2*Real.log n - c -
      symmetricMean (centered (squareMass S) c) n h =
    128 * symmetricMean (bitPrefix (primeInput S) (bitState (primeInput S))) n h +
      symmetricMean (leftTail S) n h + 2*(windowLog n h - Real.log n) := by
  have eq (i : ℕ) (_hi : i ∈ range h) (j : ℕ) (hj : j ∈ range h) :
      primeReading S (n+i-j) = centered (squareMass S) c (n+i-j) +
        2*Real.log ((n:ℝ)+((i:ℝ)-j)) + c +
        128 * bitPrefix (primeInput S) (bitState (primeInput S)) (n+i-j) +
        leftTail S (n+i-j) := by
    have a := mem_range.mp hj
    have b : h ≤ n := by nlinarith
    unfold centered
    rw [Nat.cast_sub (by omega : j ≤ n+i), Nat.cast_add, add_sub_assoc]
    linarith [reading_split S (n+i-j)]
  unfold symmetricMean windowLog
  rw [sum_congr rfl (fun i hi => sum_congr rfl (eq i hi))]
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

#print axioms tail_mean
#print axioms mean_split
def primeAverage (S : Finset ℕ) (X : ℕ → ℕ) (c : ℝ) (n : ℕ) :=
  symmetricMean (centered (squareMass S) c) n (Nat.sqrt (X n))

theorem gap_bound (S : Finset ℕ) (X : ℕ → ℕ) (c : ℝ)
    (hw : ∀ᶠ n in atTop, 0 < X n ∧ X n ≤ n ∧ n < 2*X n) :
    ∀ᶠ n in atTop, |centered (observed S X) c n - primeAverage S X c n| ≤
      44000 * (Real.log n / n) := by
  filter_upwards [hw, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1)] with n hn hn' hl
  change 1 ≤ Real.log n at hl
  have hp := Nat.sqrt_pos.mpr hn.1
  have hq := (Nat.sqrt_le' (X n)).trans hn.2.1
  have a := abs_le.mp (prime_feedback S n (X n) hn.1 hn.2.1 hn.2.2)
  have b := abs_le.mp (tail_mean S n _ hn' hp hq)
  have d := abs_le.mp (window_log_bound n _ (by exact_mod_cast hn') hp
    (by exact_mod_cast hq))
  have l := div_le_div_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)
  rw [centered, observed, primeAverage]
  rw [mean_split S c n _ hp hq, abs_le]
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)]

theorem log_ratio_zero :
    Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

#print axioms gap_bound
#print axioms log_ratio_zero
theorem transfer_gap (f g : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, |f n - g n| ≤ 44000 * (Real.log n / n)) :
    (controlled f ↔ controlled g) ∧ Tendsto (fun n => f n - g n) atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, |f n - g n| ≤ 44000 * windowRate n := by
    filter_upwards [h, (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 1)] with n hn hl
    change 1 ≤ Real.log n at hl
    exact hn.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by nlinarith : Real.log n ≤ Real.log n ^ 2)
        (Nat.cast_nonneg n)) (by norm_num))
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨C,hC,hf⟩
    refine ⟨C+44000, by positivity, ?_⟩
    filter_upwards [hf,hb] with n a b
    rw [abs_le] at a b ⊢
    constructor <;> linarith
  · rintro ⟨C,hC,hg⟩
    refine ⟨C+44000, by positivity, ?_⟩
    filter_upwards [hg,hb] with n a b
    rw [abs_le] at a b ⊢
    constructor <;> linarith
  · have ht := log_ratio_zero.const_mul (44000 : ℝ)
    rw [mul_zero] at ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h,ht.eventually (gt_mem_nhds hε)] with n a b
    rw [Real.dist_eq, sub_zero]
    exact a.trans_lt b

theorem prime_modular (S : Finset ℕ) (X : ℕ → ℕ) (c : ℝ) (k : ℕ → ℤ)
    (hw : ∀ᶠ n in atTop, 0 < X n ∧ X n ≤ n ∧ n < 2*X n)
    (hp : Tendsto (centered (squareMass S) c) atTop (𝓝 0)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      circular (threeScale (fun j => observed S X j+256*(k j:ℝ)) n) ≤ C*windowRate n) ↔
      controlled (primeAverage S X c) := by
  obtain ⟨hr,hg⟩ := transfer_gap _ _ (gap_bound S X c hw)
  have ha : Tendsto (primeAverage S X c) atTop (𝓝 0) := by
    apply mean_zero _ _ hp
    filter_upwards [hw] with n hn
    exact ⟨Nat.sqrt_pos.mpr hn.1, (Nat.sqrt_le' _).trans hn.2.1⟩
  have hu : Tendsto (centered (observed S X) c) atTop (𝓝 0) := by
    simpa using hg.add ha
  exact (modular_rate _ c k hu).trans hr

#print axioms transfer_gap
#print axioms prime_modular
def segment (f : ℕ → ℝ) (a m : ℕ) := ∑ t ∈ range m, f (a+t)

theorem segment_shift (f : ℕ → ℝ) (a m d : ℕ) :
    segment f (a+d) m - segment f a m = segment f (a+m) d - segment f a d := by
  have h := sum_range_add (fun t => f (a+t)) d m
  rw [Nat.add_comm d m, sum_range_add] at h
  unfold segment
  simp only [Nat.add_assoc] at h ⊢
  linarith

theorem segment_gap (f : ℕ → ℝ) (a d : ℕ) (L : ℝ)
    (hf : ∀ k, a ≤ k → k < a+2*d → |diff f k| ≤ L) :
    |segment f (a+d) d - segment f a d| ≤ (d:ℝ)^2*L := by
  unfold segment
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _t ∈ range d, (d:ℝ)*L)
  · apply sum_le_sum
    intro t ht
    have ht' := mem_range.mp ht
    rw [show a+d+t = a+t+d by omega, ← forward_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _i ∈ range d, L)
    · exact sum_le_sum fun i hi => hf _ (by omega) (by have := mem_range.mp hi; omega)
    simp
  simp [pow_two, mul_assoc]

theorem paired_segment (f : ℕ → ℝ) (a m h d : ℕ) (ha : h ≤ a) (hd : d ≤ h)
    (L : ℝ) (hl : 0 ≤ L)
    (hf : ∀ k, a-h ≤ k → k < a+m+h → |diff f k| ≤ L) :
    |segment f (a+d) m + segment f (a-d) m - 2*segment f a m| ≤ 2*(h:ℝ)^2*L := by
  have u := segment_shift f a m d
  have v := segment_shift f (a-d) m d
  rw [Nat.sub_add_cancel (by omega : d ≤ a)] at v
  have x := segment_gap f (a-d) d L (fun k hk hk' => hf k (by omega) (by omega))
  have y := segment_gap f (a-d+m) d L (fun k hk hk' => hf k (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega : d ≤ a)] at x
  rw [show a-d+m+d = a+m by omega] at y
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg d) (by exact_mod_cast hd : (d:ℝ) ≤ h) 2) hl
  rw [abs_le] at x y ⊢
  constructor <;> linarith

#print axioms segment_shift
#print axioms segment_gap
#print axioms paired_segment
theorem mean_segment (f : ℕ → ℝ) (a m h : ℕ) (ha : h ≤ a) :
    segment (fun n => symmetricMean f n h) a m =
      symmetricMean (fun n => segment f n m) a h := by
  unfold segment symmetricMean
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro t ht
  have := mem_range.mp hj
  rw [show a+t+i-j = a+i-j+t by omega]

theorem unsmooth (f : ℕ → ℝ) (a m h : ℕ) (hp : 0 < h) (ha : h ≤ a)
    (L : ℝ) (hl : 0 ≤ L)
    (hf : ∀ k, a-h ≤ k → k < a+m+h → |diff f k| ≤ L) :
    |segment (fun n => symmetricMean f n h) a m - segment f a m| ≤ (h:ℝ)^2*L := by
  rw [mean_segment f a m h ha]
  let F := fun i j : ℕ => segment f (a+i-j) m
  have row (i : ℕ) (hi : i ∈ range h) (j : ℕ) (hj : j ∈ range h) :
      |F i j + F j i - 2*segment f a m| ≤ 2*(h:ℝ)^2*L := by
    have u := mem_range.mp hi
    have v := mem_range.mp hj
    unfold F
    rcases le_total j i with hij | hij
    · rw [show a+i-j = a+(i-j) by omega, show a+j-i = a-(i-j) by omega]
      exact paired_segment f a m h _ ha (by omega) L hl hf
    · rw [add_comm (segment _ _ _), show a+j-i = a+(j-i) by omega,
        show a+i-j = a-(j-i) by omega]
      exact paired_segment f a m h _ ha (by omega) L hl hf
  have tot : |∑ i ∈ range h, ∑ j ∈ range h, (F i j + F j i - 2*segment f a m)| ≤
      ∑ _i ∈ range h, ∑ _j ∈ range h, 2*(h:ℝ)^2*L := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (row i hi))
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at tot
  rw [sum_comm (f := fun i j => F j i)] at tot
  change |(∑ i ∈ range h, ∑ j ∈ range h, F i j) / (h:ℝ)^2 - segment f a m| ≤ _
  rw [abs_le] at tot ⊢
  have hh : 0 < (h:ℝ)^2 := by positivity
  rw [le_sub_iff_add_le, le_div_iff₀ hh, sub_le_iff_le_add, div_le_iff₀ hh]
  constructor <;> linarith

#print axioms mean_segment
#print axioms unsmooth
#print axioms prime_feedback
#print axioms reading_split
#print axioms node_bound
#print axioms node_prefix
#print axioms interval_mass
#print axioms interpolation_bound
#print axioms tail_bounds
#print axioms bitState_step
#print axioms bitState_unique
#print axioms output_zero
#print axioms bit_window
#print axioms filterQ_bound
#print axioms bit_diff
#print axioms prefix_diff
#print axioms drive_state_bound
#print axioms feedback_zero
#print axioms feedback_bound
#print axioms dyadic_feedback
#print axioms backward_sum
#print axioms forward_sum
#print axioms feedback_corners
#print axioms window_transfer
#print axioms mean_bound
#print axioms mean_zero
#print axioms dyadic_window_log
#print axioms window_log_bound
#print axioms paired_log
#print axioms modular_rate
#print axioms circular_shift
#print axioms three_shift
#print axioms circular_small
#print axioms cancel_trend
#print axioms raw_rate
#print axioms forward
#print axioms three_scale_rate
#print axioms recover

#print axioms twice_top
#print axioms delta_zero
#print axioms rate_contract
end
end NativeWords
