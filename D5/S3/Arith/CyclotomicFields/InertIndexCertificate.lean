/- GID: D5/S3/Arith/CyclotomicFields/InertIndexCertificate
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/InertIndexCertificate
   mirror-E: none(waiver:auxiliary-inert-residue-tree-certificate)
   anchors: []
   utility: none
   digest: Exact integer collision residuals and equivariant pair allocations certify the bounded excess of the auxiliary inert-prime common index. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.InertIndexCertificate

open scoped BigOperators
open Finset

def twiceCollision (x : ℤ) : ℤ := x*(x-1)

/-- The difference from the floor-and-remainder collision baseline is a sum
of nonnegative consecutive-integer products. No sorting or greedy
procedure is required for this lower certificate. -/
theorem balanced_residual {ι : Type*} [Fintype ι] (f : ι → ℤ) (k r : ℤ)
    (h : ∑ i, f i = (Fintype.card ι:ℤ)*k+r) :
    (∑ i, twiceCollision (f i)) -
      ((Fintype.card ι:ℤ)*twiceCollision k+2*r*k) =
    ∑ i, twiceCollision (f i-k) := by
  have he : ∀ i, twiceCollision (f i-k) =
      twiceCollision (f i)-2*k*f i + k*(k+1) := by
    intro i
    unfold twiceCollision
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,h,sum_const,card_univ,nsmul_eq_mul]
  unfold twiceCollision
  ring

theorem consecutive_nonnegative (d : ℤ) : 0 ≤ twiceCollision d := by
  unfold twiceCollision
  by_cases h : d ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem balanced_collision_lower {ι : Type*} [Fintype ι] (f : ι→ℤ) (k r : ℤ)
    (h : ∑ i, f i = (Fintype.card ι:ℤ)*k+r) :
    (Fintype.card ι:ℤ)*twiceCollision k + 2*r*k ≤ ∑ i, twiceCollision (f i) := by
  apply sub_nonneg.mp
  rw [balanced_residual f k r h]
  exact sum_nonneg fun i _ => consecutive_nonnegative (f i-k)

/-- A paired parent has f fixed children and g conjugate two-cycles.
The number of values left after each floor allocation is even and
strictly below twice the number of child orbits. -/
theorem even_pair_shortfall (f g h r : ℕ)
    (hr : r < f + 2*g) (hm : ((f+2*g)*h+r) % 2 = 0) :
    let missing := r + f*(h%2)
    missing % 2=0 ∧ missing/2 < f+g := by
  dsimp
  have hp : h=2*(h/2)+h%2 := by omega
  have he : (f+2*g)*h+r =
      2*((f+2*g)*(h/2)+g*(h%2)) + (r+f*(h%2)) := by
    calc
      _ = (f+2*g)*(2*(h/2)+h%2)+r := congrArg (fun n => (f+2*g)*n+r) hp
      _ = _ := by ring
  rw [he] at hm
  have hf : f*(h%2) ≤ f := by
    calc
      _ ≤ f*1 := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by simp
  exact ⟨by omega,by omega⟩

/-- Put the increment of two into the first min(f,s) fixed children, then
put one in each member of the remaining selected conjugate pairs. -/
theorem paired_increment_allocation (f g s : ℕ) (hs : s ≤ f+g) :
    min f s ≤ f ∧ s-min f s ≤ g ∧
      2*min f s+2*(s-min f s)=2*s := by
  omega

theorem local_fixed_discrepancy (b r h p i : ℝ)
    (hb : 0 < b) (hr : 0 ≤ r) (hrb : r < b)
    (hp : p=0 ∨ p=1) (hi : i=0 ∨ i=1)
    (hz : r=0 → p=0 → i=0) :
    |b*(h-p+2*i)-(b*h+r)| < 2*b := by
  rw [abs_lt]
  rcases hp with h₀|h₁ <;> rcases hi with i₀|i₁
  · rw [h₀,i₀]; constructor <;> nlinarith
  · have hpos : 0<r := by
      by_contra! hx
      have hh := hz (le_antisymm hx hr) h₀
      linarith
    rw [h₀,i₁]
    constructor <;> nlinarith
  · rw [h₁,i₀]; constructor <;> nlinarith
  · rw [h₁,i₁]; constructor <;> nlinarith

theorem local_free_discrepancy (b r h i : ℝ)
    (hb : 0 < b) (hr : 0 ≤ r) (hrb : r < b)
    (hi : i=0 ∨ i=1) :
    |b*(h+i)-(b*h+r)| < 2*b := by
  rw [abs_lt]
  rcases hi with h₀|h₁
  · rw [h₀]; constructor <;> nlinarith
  · rw [h₁]; constructor <;> nlinarith

/-- A branch-local rounding error below two propagates a global load
error of at most 8/3 for arity at least four. -/
theorem propagate_discrepancy (b x y rx : ℝ) (hb : 4≤b)
    (hx : |x-rx| ≤ 8/3) (hy : |y-x/b| < 2) :
    |y-rx/b| < 8/3 := by
  have hB : 0<b := by linarith
  have h0 : |x/b-rx/b| ≤ (2/3 : ℝ) := by
    rw [← sub_div,abs_div,abs_of_pos hB,div_le_iff₀ hB]
    linarith
  calc
    _ = |(y-x/b)+(x/b-rx/b)| := by congr 1; ring
    _ ≤ |y-x/b|+|x/b-rx/b| := abs_add_le _ _
    _ < _ := by linarith

/-- Exact one-level relation for the balanced part of the two-term law. -/
theorem balanced_closed_form (N Q k r : ℝ) (hQ : Q≠0) (h : N=Q*k+r) :
    Q*k*(k-1)/2+r*k = N^2/(2*Q)-N/2+r*(Q-r)/(2*Q) := by
  rw [h]
  field_simp
  ring

/-- The local variance overhead is bounded by 32/9 per bin plus 19/6
per counted level; adding at most N for the terminal split stays below 7N. -/
theorem uniform_seven_budget (N bins J tail : ℝ) (hN : 0≤N)
    (hbins : bins ≤ 4*N/3) (hJ : J ≤ N/4) (htail : tail≤N) :
    (32/9)*bins+(19/6)*J+tail ≤ 7*N := by
  linarith

def nCollision (n : ℕ) : ℕ := n*(n-1)/2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- A first-level cost at most fifteen forces the one odd fixed bin,
one even fixed bin and the equal free pair to be (3,4,3,3). -/
theorem q2_n13_level_one (x y z : Fin 14) :
    x.val%2=1 → y.val%2=0 → x.val+y.val+2*z.val=13 →
    nCollision x.val+nCollision y.val+2*nCollision z.val≤15 →
      x.val=3 ∧ y.val=4 ∧ z.val=3 := by
  have H : ∀ x y z : Fin 14, x.val%2=1 → y.val%2=0 →
      x.val+y.val+2*z.val=13 →
      nCollision x.val+nCollision y.val+2*nCollision z.val≤15 →
        x.val=3 ∧ y.val=4 ∧ z.val=3 := by decide +kernel
  exact H x y z

/-- The even fixed bin of load four cannot discharge without a next-level
collision: only a pair of free unit children can be populated when the
two fixed children are even and all four children have at most one point. -/
theorem q2_n13_one_extra (a b c : ℕ)
    (ha : a%2=0) (hb : b%2=0) (h : a+b+2*c=4) :
    1 ≤ nCollision a+nCollision b+2*nCollision c := by
  have ha' : a < 5 := by omega
  have hb' : b < 5 := by omega
  have hc' : c < 5 := by omega
  have H : ∀ a b c : Fin 5, a.val%2=0 → b.val%2=0 →
      a.val+b.val+2*c.val=4 →
        1 ≤ nCollision a.val+nCollision b.val+2*nCollision c.val := by decide +kernel
  exact H ⟨a,ha'⟩ ⟨b,hb'⟩ ⟨c,hc'⟩ ha hb h

theorem terminal_pair_capacity (q m : ℕ) (hq : 2≤q)
    (hm : m≤q^2+3) (he : m%2=0) :
    m ≤ q^2+q := by
  by_cases h : q=2
  · subst q
    norm_num at *
    omega
  · have H : 3≤q := by omega
    omega

/-- Adding the one rational point changes the centered square sum by an
exact linear term and a bounded constant, not by a full new error in
every residue bin. -/
theorem add_rational_point_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι→ℝ) (j : ι) (h : ∑ i, f i=0) :
    let Q : ℝ := Fintype.card ι
    (∑ i, (f i+(if i=j then 1 else 0)-1/Q)^2) =
      (∑ i, (f i)^2)+2*f j+1-1/Q := by
  have hn : (0:ℝ) < (Fintype.card ι:ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  dsimp
  let Q : ℝ := Fintype.card ι
  change (∑ i, (f i+(if i=j then 1 else 0)-1/Q)^2) =
    (∑ i, (f i)^2)+2*f j+1-1/Q
  have ep (i : ι) : (f i+(if i=j then 1 else 0)-1/Q)^2 =
      f i^2 + (if i=j then 2*f i+1-2/Q else 0) -
        (2/Q)*f i + (1/Q)^2 := by
    by_cases H : i=j
    · simp [H]
      ring
    · simp [H]
      ring
  simp_rw [ep]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,h,mul_zero,sub_zero]
  simp only [sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  change (∑ i, f i^2)+(2*f j+1-2/Q)+Q*(1/Q)^2 = _
  have hQ : Q≠0 := ne_of_gt hn
  field_simp
  ring

theorem centered_collision {ι : Type*} [Fintype ι] (f : ι→ℝ) (N Q : ℝ)
    (hQ : Q=(Fintype.card ι:ℝ)) (hq : Q≠0) (hs : ∑ i, f i=N) :
    ∑ i, (f i*(f i-1)/2) = N^2/(2*Q)-N/2 + (∑ i, (f i-N/Q)^2)/2 := by
  have he (i : ι) : (f i-N/Q)^2 =
      2*(f i*(f i-1)/2)+(1-2*N/Q)*f i+(N/Q)^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hs,sum_const,card_univ,nsmul_eq_mul,← hQ]
  field_simp
  ring

theorem one_level_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι→ℝ) (j : ι) (h : ∑ i, f i=0) (hr : ∀ i, |f i|≤8/3) :
    let Q : ℝ := Fintype.card ι
    (∑ i, (f i+(if i=j then 1 else 0)-1/Q)^2)/2 ≤
      (32/9)*Q+19/6 := by
  dsimp
  rw [add_rational_point_variance f j h]
  have hn : (0:ℝ) < (Fintype.card ι:ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  have E (i : ι) : f i^2 ≤ (64/9:ℝ) := by
    have hh := abs_le.mp (hr i)
    nlinarith only [mul_nonneg (show 0≤8/3-f i by linarith [hh.2])
      (show 0≤8/3+f i by linarith [hh.1])]
  have ht := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => E i)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  linarith [(abs_le.mp (hr j)).2, div_nonneg (by norm_num : (0:ℝ)≤1) hn.le]

theorem geometric_bin_level_bounds (b N : ℝ) (J : ℕ)
    (hb : 4≤b) (hN : b^J≤N) :
    (∑ j ∈ range J, b^(j+1)) ≤ 4*N/3 ∧ (J:ℝ) ≤ N/4 := by
  have hpow (j : ℕ) : 0≤b^j := pow_nonneg (by linarith) _
  have hs (j : ℕ) : (∑ k ∈ range j, b^(k+1)) ≤ 4*b^j/3 := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [sum_range_succ,pow_succ]
      have h := mul_le_mul_of_nonneg_right hb (hpow j)
      rw [mul_comm b (b^j)] at h
      linarith
  have hj (j : ℕ) : 4*(j:ℝ) ≤ b^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      cases j with
      | zero => simpa using hb
      | succ k =>
        rw [pow_succ]
        push_cast
        have k0 : 0≤(k:ℝ) := Nat.cast_nonneg k
        have h := mul_le_mul_of_nonneg_right hb (hpow (k+1))
        rw [mul_comm b (b^(k+1))] at h
        have H : ((k+1:ℕ):ℝ)+1 ≤ b^(k+1) := by
          push_cast at ih ⊢
          linarith
        push_cast at H
        linarith
  exact ⟨by linarith [hs J],by linarith [hj J]⟩

/-- Add per-level collision excesses and the terminal allowance. This
endpoint takes the actual geometric bin and level budget as input. -/
theorem across_levels_sandwich {ι : Type*} [Fintype ι]
    (N tail : ℝ) (b S C : ι→ℝ)
    (hn : 0≤N) (hb : (∑ i, b i) ≤ 4*N/3)
    (hj : (Fintype.card ι:ℝ) ≤ N/4) (ht : 0≤tail ∧ tail≤N)
    (hL : ∀ i, S i ≤ C i)
    (hU : ∀ i, C i-S i ≤ (32/9)*b i+19/6) :
    (∑ i, S i) ≤ (∑ i,C i)+tail ∧ (∑ i,C i)+tail ≤ (∑ i,S i)+7*N := by
  have hl : (∑ i,S i) ≤ ∑ i,C i := sum_le_sum (by intro i hi; exact hL i)
  have hu : (∑ i, (C i-S i)) ≤ (∑ i, ((32/9)*b i+19/6)) :=
    sum_le_sum (by intro i hi; exact hU i)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hu
  have he := uniform_seven_budget N (∑ i,b i) (Fintype.card ι:ℝ) tail hn hb hj ht.2
  exact ⟨by linarith [ht.1],by linarith⟩



end D5.S3.Arith.CyclotomicFields.InertIndexCertificate
