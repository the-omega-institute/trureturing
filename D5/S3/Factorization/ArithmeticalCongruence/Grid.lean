/- GID: D5/S3/Factorization/ArithmeticalCongruence/Grid
   generality: G
   mirror-B: D5/B/S3/Factorization/ArithmeticalCongruence/Grid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Simultaneous realization of a box of distinct atoms in one factorization. -/

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

/-! A box of distinct atoms in a power, with a nonunit cofactor. -/

set_option autoImplicit false

open scoped BigOperators
namespace D5.S3.Factorization.ArithmeticalCongruence.Grid

/-- A complete box of minimal-coordinate atoms fits into a power with a nonunit
cofactor. The cofactor still has the required divisibility and residue. -/
theorem simultaneous_atom_grid (d c x L : ℕ) (hd : 1 < d) (hx : 1 < x)
    (hdx : d ∣ x) (hxc : x ≡ 1 [MOD c]) (hL : 0 < L)
    (period : ∀ p ∈ x.primeFactors, p ^ L ≡ 1 [MOD c]) :
    ∃ D : ℕ, 0 < D ∧ ∀ n T : ℕ, 0 < T → D * T ^ x.primeFactors.card ≤ n →
      ∃ S : Finset ℕ, ∃ z : ℕ,
        S.card = T ^ (x.primeFactors.card - 1) ∧
        (∀ u ∈ S, (1 < u ∧ d ∣ u ∧ u ≡ 1 [MOD c]) ∧
          ¬ ∃ y w : ℕ, (1 < y ∧ d ∣ y ∧ y ≡ 1 [MOD c]) ∧
            (1 < w ∧ d ∣ w ∧ w ≡ 1 [MOD c]) ∧ y * w = u) ∧
        (1 < z ∧ d ∣ z ∧ z ≡ 1 [MOD c]) ∧ S.prod id * z = x ^ n := by
  classical
  have hd0 : d ≠ 0 := by omega
  have hx0 : x ≠ 0 := by omega
  let P := x.primeFactors
  let p := d.minFac
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ d := Nat.minFac_dvd d
  have hp : p ∈ P := Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans hdx, hx0⟩
  let N := fun y : ℕ => 1 < y ∧ d ∣ y ∧ y ≡ 1 [MOD c]
  let supported := fun y : ℕ => ∀ q ∉ P, y.factorization q = 0
  have hsx : supported x := by
    intro q hq
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  have hdle := (Nat.factorization_le_iff_dvd hd0 hx0).2 hdx
  have hex : ∃ h : ℕ, ∃ y : ℕ, N y ∧ supported y ∧ y.factorization p = h :=
    ⟨x.factorization p, x, ⟨hx, hdx, hxc⟩, hsx, rfl⟩
  obtain ⟨u, hu, hus, huh⟩ := Nat.find_spec hex
  have hu0 : u ≠ 0 := by have := hu.1; omega
  have hmin (y : ℕ) (hy : N y) (hys : supported y) :
      u.factorization p ≤ y.factorization p := by
    rw [huh]
    exact Nat.find_min' hex ⟨y, hy, hys, rfl⟩
  have hpos : 0 < u.factorization p := by
    have hdpos : 0 < d.factorization p := by
      apply Nat.pos_of_ne_zero
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpd, hd0⟩
    exact hdpos.trans_le ((Nat.factorization_le_iff_dvd hd0 hu0).2 hu.2.1 p)
  let B := u + L
  let D := B + 1
  refine ⟨D, by dsimp [D]; omega, ?_⟩
  intro n T hT hbudget
  let Q := (P.erase p : Finset ℕ)
  let I := (q : Q) → Fin T
  let shift (t : I) := ∏ q : Q, (q : ℕ) ^ (L * (t q).val)
  let a (t : I) := u * shift t
  have hqprime (q : Q) : (q : ℕ).Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase q.property)
  have hqP (q : Q) : (q : ℕ) ∈ P := Finset.mem_of_mem_erase q.property
  have hshift0 (t : I) : shift t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ (hqprime q).ne_zero
  have ha0 (t : I) : a t ≠ 0 := mul_ne_zero hu0 (hshift0 t)
  have haval (t : I) (q : ℕ) :
      (a t).factorization q =
        u.factorization q +
        ∑ j : Q, if (j : ℕ) = q then L * (t j).val else 0 := by
    change (u * shift t).factorization q = _
    rw [Nat.factorization_mul hu0 (hshift0 t), Finsupp.add_apply]
    congr 1
    change (∏ j : Q, (j : ℕ) ^ (L * (t j).val)).factorization q = _
    rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hqprime j).ne_zero)]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hqprime j).factorization_pow, Finsupp.single_apply]
  have haval_in (t : I) (j : Q) :
      (a t).factorization j = u.factorization j + L * (t j).val := by
    rw [haval]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hk : (k : ℕ) ≠ (j : ℕ) := fun e => hkj (Subtype.ext e)
      simp [hk]
    · simp
  have haval_out (t : I) (q : ℕ) (hq : q ∉ Q) :
      (a t).factorization q = u.factorization q := by
    rw [haval, Finset.sum_eq_zero, add_zero]
    intro j _
    have hj : (j : ℕ) ≠ q := fun e => hq (e ▸ j.property)
    simp [hj]
  have has (t : I) : supported (a t) := by
    intro q hq
    rw [haval_out t q (fun h => hq (Finset.mem_of_mem_erase h)), hus q hq]
  have haN (t : I) : N (a t) := by
    have hdiv : d ∣ a t := hu.2.1.trans (dvd_mul_right u (shift t))
    have hcong : shift t ≡ 1 [MOD c] := by
      apply Nat.ModEq.prod_one
      intro j _
      rw [pow_mul]
      simpa using (period j (hqP j)).pow (t j).val
    have hgt : 1 < a t :=
      hd.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (ha0 t)) hdiv)
    exact ⟨hgt, hdiv, by simpa [a] using hu.2.2.mul hcong⟩
  have hap (t : I) : (a t).factorization p = u.factorization p :=
    haval_out t p (by simp [Q])
  have hatom (t : I) :
      N (a t) ∧ ¬ ∃ y w : ℕ, N y ∧ N w ∧ y * w = a t := by
    refine ⟨haN t, ?_⟩
    rintro ⟨y, w, hy, hw, e⟩
    have hy0 : y ≠ 0 := by have := hy.1; omega
    have hw0 : w ≠ 0 := by have := hw.1; omega
    have hadd := Nat.factorization_mul hy0 hw0
    rw [e] at hadd
    have hys : supported y := by
      intro q hq
      have hsum := congrArg (fun f : ℕ →₀ ℕ => f q) hadd
      rw [Finsupp.add_apply, has t q hq] at hsum
      omega
    have hws : supported w := by
      intro q hq
      have hsum := congrArg (fun f : ℕ →₀ ℕ => f q) hadd
      rw [Finsupp.add_apply, has t q hq] at hsum
      omega
    have hsum := congrArg (fun f : ℕ →₀ ℕ => f p) hadd
    rw [Finsupp.add_apply, hap] at hsum
    have hy' := hmin y hy hys
    have hw' := hmin w hw hws
    omega
  have hainj : Function.Injective a := by
    intro t v e
    funext j
    have h := congrArg (fun y : ℕ => y.factorization j) e
    rw [haval_in, haval_in] at h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel h)
  let S : Finset ℕ := Finset.univ.image a
  have hS : S.card = T ^ (P.card - 1) := by
    rw [Finset.card_image_of_injective _ hainj, Finset.card_univ]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    simp [Q, Finset.card_erase_of_mem hp]
  have hSa (v : ℕ) (hv : v ∈ S) :
      N v ∧ ¬ ∃ y w : ℕ, N y ∧ N w ∧ y * w = v := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact hatom t
  have hSv (v : ℕ) (hv : v ∈ S) (q : ℕ) :
      v.factorization q ≤ B * T := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    have huq := Nat.factorization_lt q hu0
    by_cases hq : q ∈ Q
    · rw [haval_in t ⟨q, hq⟩]
      have hmul := Nat.mul_le_mul_left L (Nat.le_of_lt (t ⟨q, hq⟩).isLt)
      have humul : u ≤ u * T := by
        simpa using Nat.mul_le_mul_left u hT
      dsimp [B]
      rw [Nat.add_mul]
      omega
    · rw [haval_out t q hq]
      have hBT : B ≤ B * T := by
        simpa using Nat.mul_le_mul_left B hT
      dsimp [B] at *
      omega
  have hS0 (v : ℕ) (hv : v ∈ S) : id v ≠ 0 :=
    Nat.ne_zero_of_lt ((hSa v hv).1.1)
  let U := S.prod id
  have hU0 : U ≠ 0 := Finset.prod_ne_zero_iff.mpr hS0
  have hUc : U ≡ 1 [MOD c] := Nat.ModEq.prod_one fun v hv => (hSa v hv).1.2.2
  have hU_bound (q : ℕ) : U.factorization q ≤ B * T ^ P.card := by
    have hcard : P.card - 1 + 1 = P.card :=
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hp⟩)
    calc
      U.factorization q = ∑ v ∈ S, v.factorization q :=
        Nat.factorization_prod_apply hS0
      _ ≤ ∑ _v ∈ S, B * T := Finset.sum_le_sum fun v hv => hSv v hv q
      _ = B * T ^ P.card := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), hS]
        conv_rhs => rw [← hcard, pow_succ]
        ac_rfl
  have hUs : supported U := by
    intro q hq
    change (S.prod id).factorization q = 0
    rw [Nat.factorization_prod_apply hS0]
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact has t q hq
  have hTpow : 1 ≤ T ^ P.card := Nat.one_le_pow _ _ hT
  have hbudget' : B * T ^ P.card + 1 ≤ n := by
    change (B + 1) * T ^ P.card ≤ n at hbudget
    rw [Nat.add_mul, one_mul] at hbudget
    omega
  have hdiv : d * U ∣ x ^ n := by
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero hd0 hU0) (pow_ne_zero _ hx0)).1
    intro q
    rw [Nat.factorization_mul hd0 hU0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ P
    · have hxq : 1 ≤ x.factorization q := by
        apply Nat.pos_of_ne_zero
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
      have hUq := hU_bound q
      have hxmul := Nat.mul_le_mul_left (B * T ^ P.card) hxq
      have hnmul := Nat.mul_le_mul_right (x.factorization q) hbudget'
      rw [mul_one] at hxmul
      rw [Nat.add_mul, one_mul] at hnmul
      exact (Nat.add_le_add (hdle q) (hUq.trans hxmul)).trans
        ((Nat.add_comm _ _) ▸ hnmul)
    · rw [hUs q hq, hsx q hq, mul_zero, add_zero]
      simpa [hsx q hq] using hdle q
  obtain ⟨k, hk⟩ := hdiv
  let z := d * k
  have heq : U * z = x ^ n := by rw [hk]; dsimp [z, U]; ac_rfl
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, mul_zero] at heq
    exact pow_ne_zero n hx0 heq.symm
  have hzd : d ∣ z := dvd_mul_right d k
  have hz : 1 < z := hd.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hz0) hzd)
  have hzc : z ≡ 1 [MOD c] := by
    have h := hUc.mul (Nat.ModEq.refl z)
    rw [heq, one_mul] at h
    exact h.symm.trans (by simpa using hxc.pow n)
  exact ⟨S, z, hS, hSa, ⟨hz, hzd, hzc⟩, heq⟩

private theorem exists_grid_width (n D r : ℕ) (hDn : D ≤ n)
    (hD : 0 < D) (hr : 0 < r) :
    ∃ T : ℕ, 0 < T ∧ D * T ^ r ≤ n ∧ n < D * (T + 1) ^ r := by
  classical
  have hbig : n < D * (n + 1) ^ r := by
    calc
      n < n + 1 := Nat.lt_succ_self n
      _ = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos n) hr
      _ = 1 * (n + 1) ^ r := (one_mul _).symm
      _ ≤ D * (n + 1) ^ r := Nat.mul_le_mul_right _ hD
  have h : ∃ t : ℕ, n < D * (t + 1) ^ r := ⟨n, hbig⟩
  let T := Nat.find h
  have hT : 0 < T := by
    by_contra hh
    have hzero : T = 0 := by omega
    have hlt : n < D * (T + 1) ^ r := Nat.find_spec h
    rw [hzero, zero_add, one_pow, mul_one] at hlt
    omega
  have hprev := Nat.find_min h (show T - 1 < Nat.find h from Nat.sub_lt hT (by decide))
  have hsucc : T - 1 + 1 = T := Nat.sub_add_cancel hT
  rw [hsucc] at hprev
  exact ⟨T, hT, Nat.le_of_not_gt hprev, Nat.find_spec h⟩

/-- A grid lower bound and a light-heavy counting bound give both growth
inequalities over the naturals. -/
theorem support_power_bounds_of_grid (K : ℕ → ℕ) (r D C W : ℕ)
    (hr : 0 < r) (hD : 0 < D)
    (lower : ∀ n T : ℕ, 0 < T → D * T ^ r ≤ n → T ^ (r - 1) ≤ K n)
    (upper : ∀ n T : ℕ, ∃ heavy : ℕ,
      K n ≤ C * (T + 1) ^ (r - 1) + heavy ∧ T * heavy ≤ n * W) :
    ∃ C₁ C₂ N : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < N ∧ ∀ n : ℕ, N ≤ n →
      n ^ (r - 1) ≤ C₁ * (K n) ^ r ∧ (K n) ^ r ≤ C₂ * n ^ (r - 1) := by
  rcases eq_or_ne r 1 with rfl | hr1
  · refine ⟨1, C + 1, D, by decide, Nat.succ_pos _, hD, ?_⟩
    intro n hn
    have hlo := lower n 1 (by decide) (by simpa using hn)
    obtain ⟨heavy, hcount, hbudget⟩ := upper n (n * W + 1)
    have hzero : heavy = 0 := by
      by_contra hne
      have hle := Nat.mul_le_mul_left (n * W + 1) (Nat.pos_of_ne_zero hne)
      change (n * W + 1) * 1 ≤ (n * W + 1) * heavy at hle
      rw [mul_one] at hle
      omega
    simp only [Nat.sub_self, pow_zero, pow_one, mul_one, one_mul, add_zero, hzero] at *
    exact ⟨hlo, hcount.trans (Nat.le_succ _)⟩
  · let s := r - 1
    let A := D * 2 ^ r
    let B := C * 2 ^ s + A * W + 1
    have hA : 0 < A := Nat.mul_pos hD (pow_pos (by decide) _)
    have hB : 0 < B := Nat.succ_pos _
    refine ⟨A ^ s, B ^ r, D, pow_pos hA _, pow_pos hB _, hD, ?_⟩
    intro n hn
    obtain ⟨T, hT, hTbudget, hTmax⟩ := exists_grid_width n D r hn hD hr
    have hTplus : T + 1 ≤ 2 * T := by omega
    have hn_upper : n ≤ A * T ^ r := by
      calc
        n ≤ D * (T + 1) ^ r := hTmax.le
        _ ≤ D * (2 * T) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTplus _)
        _ = A * T ^ r := by rw [mul_pow, mul_assoc]
    have hlo : T ^ s ≤ K n := lower n T hT hTbudget
    have hbox : T ^ r ≤ n := by
      have hle := Nat.mul_le_mul_right (T ^ r) hD
      change 1 * T ^ r ≤ D * T ^ r at hle
      rw [one_mul] at hle
      exact hle.trans hTbudget
    have hsr : s + 1 = r := Nat.sub_add_cancel hr
    obtain ⟨heavy, hcount, hbudget⟩ := upper n T
    have hheavy : heavy ≤ (A * W) * T ^ s := by
      apply Nat.le_of_mul_le_mul_left _ hT
      calc
        T * heavy ≤ n * W := hbudget
        _ ≤ (A * T ^ r) * W := Nat.mul_le_mul_right W hn_upper
        _ = T * (A * W * T ^ s) := by
          conv_lhs => rw [← hsr, pow_succ]
          ac_rfl
    have hhi : K n ≤ B * T ^ s := by
      calc
        K n ≤ C * (T + 1) ^ s + heavy := hcount
        _ ≤ C * (2 * T) ^ s + (A * W) * T ^ s :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTplus _)) hheavy
        _ = (C * 2 ^ s + A * W) * T ^ s := by simp only [mul_pow, Nat.add_mul, mul_assoc]
        _ ≤ B * T ^ s := Nat.mul_le_mul_right _ (Nat.le_succ _)
    constructor
    · calc
        n ^ s ≤ (A * T ^ r) ^ s := Nat.pow_le_pow_left hn_upper _
        _ = A ^ s * (T ^ s) ^ r := by rw [mul_pow, ← pow_mul, Nat.mul_comm r s, pow_mul]
        _ ≤ A ^ s * (K n) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo _)
    · calc
        (K n) ^ r ≤ (B * T ^ s) ^ r := Nat.pow_le_pow_left hhi _
        _ = B ^ r * (T ^ r) ^ s := by rw [mul_pow, ← pow_mul, Nat.mul_comm s r, pow_mul]
        _ ≤ B ^ r * n ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbox _)

end D5.S3.Factorization.ArithmeticalCongruence.Grid
