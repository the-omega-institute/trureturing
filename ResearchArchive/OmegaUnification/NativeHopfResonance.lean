import NativeHopfFixedRH
import NativeHopfPeriodThree
namespace NativeHopfResonance
open NativeWords NativeHopfCanonical NativeHopfRectangleRH NativeHopfFixedRH Filter
open NativeHopfPeriodThree
open scoped Topology
noncomputable section

def defect (g : ℕ → ℝ) (n : ℕ) := g n - 2*g (8*n)
def signal (g : ℕ → ℝ) (n : ℕ) :=
  g n - 2*g (2^side n*n) + g (2^(side n+side n)*n)

theorem phase (n j : ℕ) (hn : 0 < n) :
    side (2^j*n) = if (Nat.log 2 n+j)%3 = 2 then 1 else 2 := by
  have h : Nat.log 2 (2^j*n) = Nat.log 2 n+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,Nat.mul_comm 2,
        Nat.log_mul_base (by decide) (by positivity),ih,Nat.add_assoc]
  unfold side
  rw [h]

theorem eliminate (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (h : controlled (signal g)) : controlled (defect g) := by
  have jump (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) :
      Tendsto (fun n : ℕ => g (8*n)) atTop (𝓝 0) :=
    hg.comp (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0<8)) tendsto_id)
  have hd : Tendsto (defect g) atTop (𝓝 0) := by
    simpa using! hg.sub ((jump g hg).const_mul 2)
  apply invert_stride 3 (by decide) _ hd
  apply invert_stride 3 (by decide)
  · simpa using! hd.sub (jump _ hd)
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  refine ⟨12*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  have weak (j : ℕ) : windowRate (2^j*n) ≤ windowRate n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      have t := (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^j)))).2
      have hn0 : 0 ≤ windowRate n := by unfold windowRate; positivity
      linarith
  have b (j : ℕ) : |signal g (2^j*n)| ≤ C*windowRate n :=
    (hN _ (hn.trans (Nat.le_mul_of_pos_left n (by positivity)))).1.trans
      (mul_le_mul_of_nonneg_left (weak j) hC)
  have t : Nat.log 2 n % 3 = 0 ∨ Nat.log 2 n % 3 = 1 ∨ Nat.log 2 n % 3 = 2 := by omega
  rcases t with t | t | t
  · have u0 := b 0
    rw [signal,phase n 0 hp,show (Nat.log 2 n+0)%3 = 0 by omega] at u0
    have u2 := b 2
    rw [signal,phase n 2 hp,show (Nat.log 2 n+2)%3 = 2 by omega] at u2
    have u4 := b 4
    rw [signal,phase n 4 hp,show (Nat.log 2 n+4)%3 = 1 by omega] at u4
    have u6 := b 6
    rw [signal,phase n 6 hp,show (Nat.log 2 n+6)%3 = 0 by omega] at u6
    have u8 := b 8
    rw [signal,phase n 8 hp,show (Nat.log 2 n+8)%3 = 2 by omega] at u8
    norm_num [abs_le,← mul_assoc] at u0 u2 u4 u6 u8
    norm_num [abs_le,stride,defect,← mul_assoc]
    constructor <;> linarith only [u0,u2,u4,u6,u8]
  · have u0 := b 0
    rw [signal,phase n 0 hp,show (Nat.log 2 n+0)%3 = 1 by omega] at u0
    have u2 := b 2
    rw [signal,phase n 2 hp,show (Nat.log 2 n+2)%3 = 0 by omega] at u2
    have u3 := b 3
    rw [signal,phase n 3 hp,show (Nat.log 2 n+3)%3 = 1 by omega] at u3
    have u4 := b 4
    rw [signal,phase n 4 hp,show (Nat.log 2 n+4)%3 = 2 by omega] at u4
    have u5 := b 5
    rw [signal,phase n 5 hp,show (Nat.log 2 n+5)%3 = 0 by omega] at u5
    norm_num [abs_le,← mul_assoc] at u0 u2 u3 u4 u5
    norm_num [abs_le,stride,defect,← mul_assoc]
    constructor <;> linarith only [u0,u2,u3,u4,u5]
  · have u0 := b 0
    rw [signal,phase n 0 hp,show (Nat.log 2 n+0)%3 = 2 by omega] at u0
    have u1 := b 1
    rw [signal,phase n 1 hp,show (Nat.log 2 n+1)%3 = 0 by omega] at u1
    have u2 := b 2
    rw [signal,phase n 2 hp,show (Nat.log 2 n+2)%3 = 1 by omega] at u2
    have u4 := b 4
    rw [signal,phase n 4 hp,show (Nat.log 2 n+4)%3 = 0 by omega] at u4
    have u5 := b 5
    rw [signal,phase n 5 hp,show (Nat.log 2 n+5)%3 = 1 by omega] at u5
    have u6 := b 6
    rw [signal,phase n 6 hp,show (Nat.log 2 n+6)%3 = 2 by omega] at u6
    norm_num [abs_le,← mul_assoc] at u0 u1 u2 u4 u5 u6
    norm_num [abs_le,stride,defect,← mul_assoc]
    constructor <;> linarith only [u0,u1,u2,u4,u5,u6]

def traceZero (g : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, Tendsto (fun j : ℕ => (2:ℝ)^j * g (8^j*n)) atTop (𝓝 0)

theorem shrink (N : ℕ) (h : ∀ n ≥ N, 4*windowRate (2*n) ≤ 3*windowRate n)
    (n : ℕ) (hn : N ≤ n) : 2*windowRate (8*n) ≤ (27/32)*windowRate n := by
  have a := h n hn
  have b := h (2*n) (by omega)
  have c := h (2*(2*n)) (by omega)
  rw [show 8*n = 2*(2*(2*n)) by ring]
  linarith

theorem necessary (g : ℕ → ℝ) (h : controlled g) : traceZero g := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  filter_upwards [eventually_ge_atTop N] with n hn
  have b (j : ℕ) : (2:ℝ)^j * windowRate (8^j*n) ≤ (27/32:ℝ)^j * windowRate n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,pow_succ' 8,mul_assoc (8:ℕ),pow_succ (27/32:ℝ)]
      have t := shrink N (fun m hm => (hN m hm).2) _ (hn.trans
        (Nat.le_mul_of_pos_left n (by positivity : 0 < (8:ℕ)^j)))
      linarith only [ih,mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2^j)]
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 27/32) (by norm_num)).mul_const (C*windowRate n)
  rw [zero_mul] at l
  apply squeeze_zero_norm _ l
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^j)]
  have t := (hN (8^j*n) (hn.trans (Nat.le_mul_of_pos_left n (by positivity)))).1
  linarith only [mul_le_mul_of_nonneg_left (b j) hC,
    mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2^j)]

theorem restore (g : ℕ → ℝ) (h : controlled (defect g)) (ht : traceZero g) :
    controlled g := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  refine ⟨7*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,ht] with n hn t
  have b (j : ℕ) (m : ℕ) (hm : N ≤ m) :
      |g m-(2:ℝ)^j*g (8^j*m)| ≤ 7*C*windowRate m := by
    induction j generalizing m with
    | zero => simp; unfold windowRate; positivity
    | succ j ih =>
      rw [pow_succ',pow_succ (8:ℕ),mul_assoc ((8:ℕ)^j)]
      have r := shrink N (fun k hk => (hN k hk).2) m hm
      have d := (hN m hm).1
      unfold defect at d
      have u := ih (8*m) (by omega)
      rw [abs_le] at d u ⊢
      have p : 0 ≤ C*windowRate m := by unfold windowRate; positivity
      constructor <;> linarith only [d,u,p,mul_le_mul_of_nonneg_left r hC]
  have l := (t.const_sub (g n)).abs
  rw [sub_zero] at l
  exact le_of_tendsto l (Eventually.of_forall fun j => b j n hn)

theorem criterion (S : Finset ℕ) :
    RiemannHypothesis ↔
      controlled (fun n => obs S n (side n) (side n)) ∧ traceZero (remainder S) := by
  constructor
  · intro rh
    obtain ⟨C,hC,h⟩ := uniform S rh
    exact ⟨⟨C,hC,h.mono fun n hn => hn _ _⟩,necessary _ ((speed S).mpr rh)⟩
  rintro ⟨⟨C,hC,h⟩,t⟩
  apply (speed S).mp
  apply restore _ _ t
  apply eliminate _ (limit S)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,boundary S] with n hn e
  change |obs S n (side n) (side n)| ≤ _ at hn
  rw [e] at hn
  unfold signal
  unfold orbit at hn
  convert hn using 2
  ring

theorem excluded : ¬ traceZero f := by
  intro t
  apply slow
  apply restore _ _ t
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [defect,half n hn]

#print axioms criterion
#print axioms excluded
#print axioms necessary
#print axioms restore
#print axioms eliminate
end
end NativeHopfResonance
