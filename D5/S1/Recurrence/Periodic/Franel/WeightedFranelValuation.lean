/- GID: D5/S1/Recurrence/Periodic/Franel/WeightedFranelValuation
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/Franel/WeightedFranelValuation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact ternary valuation of weighted Franel polynomials extending Iverson's theorem on Alekseyev et al. Conjecture 2. -/

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Iverson, arXiv:2603.11069v1 (10 March 2026), Theorem 1 previously proved the z=2 case of Alekseyev et al. arXiv:2505.08935v1 Conjecture 2 using MacMahon's identity and the same valuation dominance. This module independently formalizes that result and its broader integral-weight extension. No global first-solve claim. -/

open Finset
namespace D5.S1.Recurrence.Periodic.Franel.WeightedFranelValuation

theorem vand_shifted (a b i N : ℕ) (hi : i ≤ b) (hN : b-i < N) :
    (∑ r ∈ range N, a.choose r * b.choose (i+r)) = (a+b).choose (b-i) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  calc
    _ = ∑ r ∈ range (b-i+1), a.choose r * b.choose (i+r) := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      intro r hr hnr
      simp only [Finset.mem_range] at hnr
      rw [Nat.choose_eq_zero_of_lt (show b < i+r by omega), mul_zero]
    _ = ∑ r ∈ range (b-i).succ, a.choose r * b.choose (b-i-r) := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_range] at hr
      rw [show b-i-r=b-(i+r) by omega, Nat.choose_symm (show i+r≤b by omega)]

theorem choose_four (k l N j : ℕ) (hj : j < N) :
    ((k+l+j).choose j) = ∑ i ∈ range N, (k+l).choose i * j.choose i := by
  simpa using (vand_shifted (k+l) j 0 N (by omega) (by omega)).symm

theorem inner_shift (k l N i : ℕ) (hi : i < N) (hlN : l < N)
    (hik : i ≤ k) (hil : i ≤ l) :
    (∑ j ∈ range N, k.choose j * l.choose j * j.choose i) =
      k.choose i * (k+l-i).choose (l-i) := by
  calc
    _ = (∑ j ∈ Ico i N, k.choose j * l.choose j * j.choose i) := by
      have h := Finset.sum_range_add_sum_Ico (fun j => k.choose j*l.choose j*j.choose i) (m:=i) (n:=N) (by omega)
      have hz : (∑ j ∈ range i, k.choose j*l.choose j*j.choose i) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), mul_zero]
      rw [hz, zero_add] at h
      exact h.symm
    _ = ∑ r ∈ range (N-i), k.choose (i+r) * l.choose (i+r) * (i+r).choose i := by
      rw [Finset.sum_Ico_eq_sum_range]
    _ = k.choose i * (∑ r ∈ range (N-i), (k-i).choose r * l.choose (i+r)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hh := Nat.choose_mul (n:=k) (k:=i+r) (s:=i) (by omega)
      rw [show i+r-i=r by omega] at hh
      calc
        _ = (k.choose (i+r) * (i+r).choose i) * l.choose (i+r) := by ring
        _ = _ := by rw [hh]; ring
    _ = _ := by rw [vand_shifted (k-i) l i (N-i) hil (by omega), show k-i+l=k+l-i by omega]

theorem inner_zero (k l N i : ℕ) (h : k<i ∨ l<i) :
    (∑ j ∈ range N, k.choose j * l.choose j * j.choose i) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hji : j < i
  · rw [Nat.choose_eq_zero_of_lt hji, mul_zero]
  · rcases h with h | h
    · rw [Nat.choose_eq_zero_of_lt (show k<j by omega), zero_mul, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (show l<j by omega), mul_zero, zero_mul]

theorem triple_choose (k l : ℕ) :
    (∑ j ∈ range (k+l+1), k.choose j * l.choose j * (k+l+j).choose j) =
      ((k+l).choose k)^2 := by
  let N := k+l+1
  change (∑ j ∈ range N, k.choose j * l.choose j * (k+l+j).choose j) = _
  calc
    _ = ∑ j ∈ range N, ∑ i ∈ range N,
          k.choose j*l.choose j*((k+l).choose i*j.choose i) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [choose_four k l N j (Finset.mem_range.mp hj), Finset.mul_sum]
    _ = ∑ i ∈ range N, ∑ j ∈ range N,
          k.choose j*l.choose j*((k+l).choose i*j.choose i) := Finset.sum_comm
    _ = ∑ i ∈ range N, (k+l).choose i *
          (∑ j ∈ range N, k.choose j*l.choose j*j.choose i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i ∈ range N, (k+l).choose l * (k.choose i*l.choose i) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hik : i ≤ k
      · by_cases hil : i ≤ l
        · rw [inner_shift k l N i (Finset.mem_range.mp hi) (by dsimp [N]; omega) hik hil]
          have hh := Nat.choose_mul (n:=k+l) (k:=l) (s:=i) hil
          calc
            _ = ((k+l).choose i * (k+l-i).choose (l-i))*k.choose i := by ring
            _ = _ := by rw [← hh]; ring
        · rw [inner_zero k l N i (Or.inr (by omega)), Nat.choose_eq_zero_of_lt (show l<i by omega)]
          simp
      · rw [inner_zero k l N i (Or.inl (by omega)), Nat.choose_eq_zero_of_lt (show k<i by omega)]
        simp
    _ = _ := by
      rw [← Finset.mul_sum]
      have h := vand_shifted k l 0 N (by omega) (by dsimp [N]; omega)
      simp only [zero_add, Nat.sub_zero] at h
      rw [h, show (k+l).choose l=(k+l).choose k by
        simpa only [Nat.add_sub_cancel_left] using (Nat.choose_symm (n:=k+l) (k:=k) (by omega)), pow_two]


def gamma (n j : ℕ) : ℕ :=
  (n+j).choose j * n.choose j * (n-j).choose j

theorem gamma_coeff (n k j : ℕ) (hk : k ≤ n) (hj : 2*j ≤ n) :
    (if j ≤ k then gamma n j * (n-2*j).choose (k-j) else 0) =
      n.choose k * (k.choose j * (n-k).choose j * (n+j).choose j) := by
  by_cases hjk : j ≤ k
  · rw [ite_eq_left hjk]
    by_cases hjl : j ≤ n-k
    · have h1 := Nat.choose_mul (n:=n-j) (k:=k) (s:=j) hjk
      rw [show n-j-j=n-2*j by omega] at h1
      have h2 := Nat.choose_mul (n:=n) (k:=k+j) (s:=j) (by omega)
      rw [show k+j-j=k by omega] at h2
      have h3 := Nat.choose_mul (n:=n) (k:=k+j) (s:=k) (by omega)
      rw [show k+j-k=j by omega] at h3
      have hs : (k+j).choose j = (k+j).choose k := by
        simpa only [Nat.add_sub_cancel] using (Nat.choose_symm (n:=k+j) (k:=j) (by omega)).symm
      calc
        _ = (n+j).choose j * n.choose j * ((n-j).choose j * (n-2*j).choose (k-j)) := by unfold gamma; ring
        _ = (n+j).choose j * (n.choose j * (n-j).choose k) * k.choose j := by rw [← h1]; ring
        _ = _ := by rw [← h2, hs, h3]; ring
    · rw [Nat.choose_eq_zero_of_lt (show n-2*j < k-j by omega),
          Nat.choose_eq_zero_of_lt (show n-k<j by omega)]
      simp
  · rw [ite_eq_right hjk, Nat.choose_eq_zero_of_lt (show k<j by omega)]
    simp

theorem gamma_coeff_sum (n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ range (n/2+1), if j ≤ k then gamma n j * (n-2*j).choose (k-j) else 0) =
      (n.choose k)^3 := by
  calc
    _ = ∑ j ∈ range (n/2+1), n.choose k * (k.choose j * (n-k).choose j * (n+j).choose j) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact gamma_coeff n k j hk (by simp only [Finset.mem_range] at hj; omega)
    _ = ∑ j ∈ range (n+1), n.choose k * (k.choose j * (n-k).choose j * (n+j).choose j) := by
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      intro j hj hnj
      simp only [Finset.mem_range] at hnj
      by_cases h : j ≤ k
      · rw [Nat.choose_eq_zero_of_lt (show n-k<j by omega)]
        simp
      · rw [Nat.choose_eq_zero_of_lt (show k<j by omega)]
        simp
    _ = _ := by
      rw [← Finset.mul_sum]
      have h := triple_choose k (n-k)
      rw [show k+(n-k)=n by omega] at h
      rw [h]
      ring

noncomputable def weightedPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (n+1), Polynomial.C ((n.choose k : ℤ)^3) * Polynomial.X^k

noncomputable def gammaPoly (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range (n/2+1),
    Polynomial.C (gamma n j : ℤ) * (Polynomial.X^j * (Polynomial.X+1)^(n-2*j))

theorem weightedPoly_coeff (n k : ℕ) :
    (weightedPoly n).coeff k = (n.choose k : ℤ)^3 := by
  unfold weightedPoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [Nat.choose_eq_zero_of_lt (show n<k by omega)]
    push_cast
    apply Finset.sum_eq_zero
    intro b hb
    have hn : k≠b := by simp only [Finset.mem_range] at hb; omega
    simp [hn]

theorem gammaPoly_coeff (n k : ℕ) :
    (gammaPoly n).coeff k =
      ∑ j ∈ range (n/2+1), (if j≤k then gamma n j * (n-2*j).choose (k-j) else 0 : ℕ) := by
  unfold gammaPoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_X_add_one_pow, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j≤k <;> simp [h]

theorem weightedPoly_eq_gammaPoly (n : ℕ) : weightedPoly n = gammaPoly n := by
  apply Polynomial.ext
  intro k
  rw [weightedPoly_coeff, gammaPoly_coeff]
  by_cases hk : k ≤ n
  · exact_mod_cast (gamma_coeff_sum n k hk).symm
  · rw [Nat.choose_eq_zero_of_lt (show n<k by omega)]
    push_cast
    symm
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [ite_eq_left (show j≤k by omega), Nat.choose_eq_zero_of_lt (show n-2*j<k-j by omega)]
    simp

def weighted (n : ℕ) (z : ℤ) : ℤ :=
  ∑ k ∈ range (n+1), (n.choose k : ℤ)^3 * z^k

theorem weighted_eq_gamma (n : ℕ) (z : ℤ) :
    weighted n z = ∑ j ∈ range (n/2+1), (gamma n j : ℤ)*z^j*(z+1)^(n-2*j) := by
  have h := congrArg (Polynomial.eval z) (weightedPoly_eq_gammaPoly n)
  simpa only [weighted, weightedPoly, gammaPoly, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_one, mul_assoc] using h


local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def s3 (n : ℕ) : ℕ := (Nat.digits 3 n).sum

theorem s3_le (n : ℕ) : s3 n ≤ n := Nat.digit_sum_le 3 n

theorem factorial_val (n : ℕ) : 2*padicValNat 3 n.factorial + s3 n = n := by
  have h := sub_one_mul_padicValNat_factorial (p:=3) n
  change 2*padicValNat 3 n.factorial = n-s3 n at h
  have hd := s3_le n
  omega

theorem choose_val (n k : ℕ) (hk : k ≤ n) :
    2*padicValNat 3 (n.choose k) + s3 n = s3 k + s3 (n-k) := by
  have h := congrArg (padicValNat 3) (Nat.choose_mul_factorial_mul_factorial hk)
  rw [padicValNat.mul (Nat.mul_ne_zero (Nat.choose_ne_zero hk) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.choose_ne_zero hk) (Nat.factorial_ne_zero _)] at h
  have h1 := factorial_val n
  have h2 := factorial_val k
  have h3 := factorial_val (n-k)
  omega

theorem s3_add_le (a b : ℕ) : s3 (a+b) ≤ s3 a + s3 b := by
  have h := choose_val (a+b) a (by omega)
  rw [Nat.add_sub_cancel_left] at h
  omega

theorem s3_shift (m d : ℕ) (hd : d<3) : s3 (3*m+d) = s3 m+d := by
  by_cases hm : m=0 ∧ d=0
  · rcases hm with ⟨rfl,rfl⟩
    simp [s3]
  · have h : d≠0 ∨ m≠0 := by omega
    rw [show 3*m+d=d+3*m by omega]
    unfold s3
    rw [Nat.digits_add 3 (by decide) d m hd h, List.sum_cons]
    omega

theorem gamma_ne_zero (n j : ℕ) (hj : 2*j≤n) : gamma n j ≠ 0 := by
  unfold gamma
  exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.choose_ne_zero (by omega))
    (Nat.choose_ne_zero (by omega))) (Nat.choose_ne_zero (by omega))

theorem gamma_val (n j : ℕ) (hj : 2*j≤n) :
    2*padicValNat 3 (gamma n j) + s3 (n+j) =
      3*s3 j + s3 (n-2*j) := by
  unfold gamma
  rw [padicValNat.mul (Nat.mul_ne_zero (Nat.choose_ne_zero (by omega))
      (Nat.choose_ne_zero (by omega))) (Nat.choose_ne_zero (by omega)),
    padicValNat.mul (Nat.choose_ne_zero (by omega)) (Nat.choose_ne_zero (by omega))]
  have h1 := choose_val (n+j) j (by omega)
  have h2 := choose_val n j (by omega)
  have h3 := choose_val (n-j) j (by omega)
  rw [show n+j-j=n by omega] at h1
  rw [show n-j-j=n-2*j by omega] at h3
  omega

theorem gamma_val_lower (n j : ℕ) (hj : 2*j≤n) :
    s3 j ≤ padicValNat 3 (gamma n j) := by
  have h := gamma_val n j hj
  have h' := s3_add_le (3*j) (n-2*j)
  rw [show 3*j+(n-2*j)=n+j by omega, show 3*j=3*j+0 by omega, s3_shift j 0 (by decide), Nat.add_zero] at h'
  omega

theorem s3_small (d : ℕ) (hd : d<3) : s3 d=d := by
  simpa [s3] using s3_shift 0 d hd

theorem gamma_val_leading (m d : ℕ) (hd : d≤1) :
    padicValNat 3 (gamma (2*m+d) m) = s3 m := by
  have h := gamma_val (2*m+d) m (by omega)
  rw [show 2*m+d+m=3*m+d by omega, show 2*m+d-2*m=d by omega,
    s3_shift m d (by omega), s3_small d (by omega)] at h
  omega

theorem int_val_pow (z : ℤ) (j : ℕ) :
    padicValInt 3 (z^j) = j*padicValInt 3 z := by
  simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]

def gammaTerm (n : ℕ) (z : ℤ) (j : ℕ) : ℤ :=
  (gamma n j : ℤ)*z^j*(z+1)^(n-2*j)

theorem gammaTerm_ne_zero (n j : ℕ) (z : ℤ) (hj : 2*j≤n)
    (hz : z≠0) (hz1 : z+1≠0) : gammaTerm n z j ≠ 0 := by
  unfold gammaTerm
  exact mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.mpr (gamma_ne_zero n j hj))
    (pow_ne_zero _ hz)) (pow_ne_zero _ hz1)

theorem gammaTerm_val (n j : ℕ) (z : ℤ) (hj : 2*j≤n)
    (hz : z≠0) (hz1 : z+1≠0) :
    padicValInt 3 (gammaTerm n z j) =
      padicValNat 3 (gamma n j) + j*padicValInt 3 z + (n-2*j)*padicValInt 3 (z+1) := by
  unfold gammaTerm
  rw [padicValInt.mul (mul_ne_zero (Int.natCast_ne_zero.mpr (gamma_ne_zero n j hj))
      (pow_ne_zero _ hz)) (pow_ne_zero _ hz1),
    padicValInt.mul (Int.natCast_ne_zero.mpr (gamma_ne_zero n j hj)) (pow_ne_zero _ hz),
    int_val_pow, int_val_pow, padicValInt.of_nat]


theorem gammaTerm_leading (m d : ℕ) (z : ℤ) (hd : d≤1)
    (hz : z≠0) (hz1 : z+1≠0) (hzv : padicValInt 3 z=0) :
    padicValInt 3 (gammaTerm (2*m+d) z m) = s3 m+d*padicValInt 3 (z+1) := by
  rw [gammaTerm_val (2*m+d) m z (by omega) hz hz1,
    gamma_val_leading m d hd, hzv, mul_zero, add_zero, show 2*m+d-2*m=d by omega]

theorem gammaTerm_strict (m d j : ℕ) (z : ℤ) (hj : j<m)
    (hz : z≠0) (hz1 : z+1≠0) (hzv : padicValInt 3 z=0)
    (hh : 1≤padicValInt 3 (z+1)) :
    s3 m+d*padicValInt 3 (z+1)+1 ≤ padicValInt 3 (gammaTerm (2*m+d) z j) := by
  rw [gammaTerm_val (2*m+d) j z (by omega) hz hz1, hzv, mul_zero, add_zero]
  have h1 := gamma_val_lower (2*m+d) j (by omega)
  have h2 := s3_add_le j (m-j)
  rw [show j+(m-j)=m by omega] at h2
  have h3 := s3_le (m-j)
  have h4 := Nat.mul_le_mul_left (2*(m-j)) hh
  rw [mul_one] at h4
  rw [show 2*m+d-2*j=2*(m-j)+d by omega, Nat.add_mul]
  omega

theorem weighted_val_split (m d : ℕ) (z : ℤ) (hd : d≤1)
    (hz : ¬ (3:ℤ)∣z) (hz1 : z+1≠0) (hdiv : (3:ℤ)∣z+1) :
    weighted (2*m+d) z ≠ 0 ∧
      padicValInt 3 (weighted (2*m+d) z)=s3 m+d*padicValInt 3 (z+1) := by
  have hz0 : z≠0 := by
    intro h; subst z; exact hz (dvd_zero _)
  have hzv := padicValInt.eq_zero_of_not_dvd hz
  have hdvd := (padicValInt_dvd_iff (p:=3) 1 (z+1)).mp (by simpa only [Nat.cast_ofNat, pow_one] using hdiv)
  have hh : 1≤padicValInt 3 (z+1) := hdvd.resolve_left hz1
  let v := s3 m+d*padicValInt 3 (z+1)
  let T := gammaTerm (2*m+d) z m
  let S := ∑ j ∈ range m, gammaTerm (2*m+d) z j
  have hT : T≠0 := gammaTerm_ne_zero (2*m+d) m z (by omega) hz0 hz1
  have hTv : padicValInt 3 T=v := gammaTerm_leading m d z hd hz0 hz1 hzv
  have hTdiv : (3:ℤ)^v∣T := by
    apply (padicValInt_dvd_iff (p:=3) v T).mpr
    exact Or.inr (by omega)
  have hTnot : ¬ (3:ℤ)^(v+1)∣T := by
    intro h
    rcases (padicValInt_dvd_iff (p:=3) (v+1) T).mp h with h | h
    · exact hT h
    · omega
  have hSdiv : (3:ℤ)^(v+1)∣S := by
    apply Finset.dvd_sum
    intro j hj
    apply (padicValInt_dvd_iff (p:=3) (v+1) _).mpr
    exact Or.inr (gammaTerm_strict m d j z (Finset.mem_range.mp hj) hz0 hz1 hzv hh)
  have hW : weighted (2*m+d) z=S+T := by
    rw [weighted_eq_gamma, show (2*m+d)/2+1=m+1 by omega, Finset.sum_range_succ]
    rfl
  have hWdiv : (3:ℤ)^v∣weighted (2*m+d) z := by
    rw [hW]
    exact dvd_add (dvd_trans (pow_dvd_pow (3:ℤ) (by omega)) hSdiv) hTdiv
  have hWnot : ¬ (3:ℤ)^(v+1)∣weighted (2*m+d) z := by
    intro h
    rw [hW] at h
    have hh := dvd_sub h hSdiv
    rw [show S+T-S=T by ring] at hh
    exact hTnot hh
  have hWne : weighted (2*m+d) z ≠ 0 := by
    intro h
    rw [h] at hWnot
    exact hWnot (dvd_zero _)
  refine ⟨hWne, ?_⟩
  have hlo := ((padicValInt_dvd_iff (p:=3) v _).mp hWdiv).resolve_left hWne
  have hhi : ¬ v+1 ≤ padicValInt 3 (weighted (2*m+d) z) := by
    intro h
    exact hWnot ((padicValInt_dvd_iff (p:=3) (v+1) _).mpr (Or.inr h))
  omega

theorem weighted_val_general (n : ℕ) (z : ℤ) (hzmod : z%3=2) (hzneq : z≠-1) :
    weighted n z ≠ 0 ∧ padicValInt 3 (weighted n z)=
      s3 (n/2)+(n%2)*padicValInt 3 (z+1) := by
  have h := weighted_val_split (n/2) (n%2) z (by omega)
    (by rw [Int.dvd_iff_emod_eq_zero]; omega) (by omega)
    (by rw [Int.dvd_iff_emod_eq_zero]; omega)
  rwa [show 2*(n/2)+n%2=n by omega] at h

theorem weighted_two_val (n : ℕ) :
    weighted n 2 ≠ 0 ∧ padicValInt 3 (weighted n 2)=s3 (n/2)+n%2 := by
  have h := weighted_val_general n 2 (by decide) (by decide)
  rw [show (2:ℤ)+1=3 by decide, show padicValInt 3 (3:ℤ)=1 by
    exact padicValInt.self (by decide), mul_one] at h
  exact h

theorem s3_succ_no_carry (m : ℕ) (hm : m%3<2) : s3 (m+1)=s3 m+1 := by
  have h1 : s3 m = s3 (m/3)+m%3 := by
    rw [← s3_shift (m/3) (m%3) (by omega), show 3*(m/3)+m%3=m by omega]
  rw [show m+1=3*(m/3)+(m%3+1) by omega,
    s3_shift (m/3) (m%3+1) (by omega), h1]
  omega

theorem alekseyev_conjecture_two (n : ℕ) :
    weighted n 2 ≠ 0 ∧
    padicValInt 3 (weighted n 2) =
      if n%6=5 then s3 ((n-1)/2)+1 else s3 ((n+1)/2) := by
  have h := weighted_two_val n
  refine ⟨h.1, ?_⟩
  rw [h.2]
  by_cases h5 : n%6=5
  · rw [ite_eq_left h5, show (n-1)/2=n/2 by omega, show n%2=1 by omega]
  · rw [ite_eq_right h5]
    by_cases he : n%2=0
    · rw [he, show (n+1)/2=n/2 by omega, add_zero]
    · rw [show n%2=1 by omega, show (n+1)/2=n/2+1 by omega,
        s3_succ_no_carry (n/2) (by omega)]


theorem gamma_factorial_identity (n j : ℕ) (hj : 2*j≤n) :
    gamma n j * (j.factorial)^3 * (n-2*j).factorial = (n+j).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (n:=n+j) (k:=j) (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n:=n) (k:=j) (by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (n:=n-j) (k:=j) (by omega)
  rw [show n+j-j=n by omega] at h1
  rw [show n-j-j=n-2*j by omega] at h3
  calc
    _ = (n+j).choose j * j.factorial *
          (n.choose j * j.factorial * ((n-j).choose j * j.factorial * (n-2*j).factorial)) := by
      unfold gamma; ring
    _ = _ := by rw [h3,h2,h1]

theorem weighted_minus_one_even (m : ℕ) :
    weighted (2*m) (-1) = (gamma (2*m) m : ℤ)*(-1)^m := by
  rw [weighted_eq_gamma, show 2*m/2+1=m+1 by omega]
  rw [Finset.sum_eq_single m]
  · rw [show 2*m-2*m=0 by omega, pow_zero, mul_one]
  · intro j hj hne
    have hjm : j<m := by simp only [Finset.mem_range] at hj; omega
    have hpow : 2*m-2*j≠0 := by omega
    norm_num [zero_pow hpow]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem weighted_minus_one_odd (m : ℕ) : weighted (2*m+1) (-1) = 0 := by
  rw [weighted_eq_gamma, show (2*m+1)/2+1=m+1 by omega]
  apply Finset.sum_eq_zero
  intro j hj
  have hpow : 2*m+1-2*j≠0 := by simp only [Finset.mem_range] at hj; omega
  norm_num [zero_pow hpow]

theorem dixon_factorial_identity (m : ℕ) :
    weighted (2*m) (-1) * ((m.factorial : ℤ)^3) =
      (-1)^m * ((3*m).factorial : ℤ) := by
  rw [weighted_minus_one_even]
  have h := gamma_factorial_identity (2*m) m (by omega)
  rw [show 2*m-2*m=0 by omega, Nat.factorial_zero, mul_one,
    show 2*m+m=3*m by omega] at h
  have hc : (gamma (2*m) m : ℤ) * (m.factorial : ℤ)^3 = ((3*m).factorial : ℤ) := by
    exact_mod_cast h
  calc
    _ = (-1)^m * ((gamma (2*m) m : ℤ)*(m.factorial : ℤ)^3) := by ring
    _ = _ := by rw [hc]

end D5.S1.Recurrence.Periodic.Franel.WeightedFranelValuation
