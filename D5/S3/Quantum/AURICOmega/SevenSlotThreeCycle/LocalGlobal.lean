/- GID: D5/S3/Quantum/AURICOmega/SevenSlotThreeCycle/LocalGlobal
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Seven-slot three-cycle invariant projections exist over the reals and every p-adic completion and have no rational point. -/

import D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle.LocalProjections
import D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle.RationalProjection
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Int.Parity

namespace D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle

variable {p : ℕ} [Fact p.Prime]

private theorem inert_small_cast (n : ℕ) (hn : Nat.Prime n) (hp : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  intro hz
  have hd := (CharP.cast_eq_zero_iff (ZMod p) p n).1 hz
  exact hp (((Nat.dvd_prime hn).1 hd).resolve_left (Fact.out : p.Prime).ne_one)

private theorem not_square_neg_three_at_inert_prime (hp : p % 3 = 2) (hp₂ : p ≠ 2)
    (x : ZMod p) : x ^ 2 ≠ -3 := by
  intro h
  have htwo : (2 : ZMod p) ≠ 0 := inert_small_cast 2 (by decide) hp₂
  have hthree : (3 : ZMod p) ≠ 0 := inert_small_cast 3 (by decide) (by omega)
  let z : ZMod p := (x - 1) / 2
  have hquad : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    field_simp
    linear_combination h
  have hcube : z ^ 3 = 1 := by
    linear_combination (z - 1) * hquad
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hcube
  have hz1 : z ≠ 1 := by
    intro h
    apply hthree
    simpa [h, show (1 : ZMod p) + 1 + 1 = 3 from by norm_num] using hquad
  have d₁ : orderOf z ∣ 3 := orderOf_dvd_of_pow_eq_one hcube
  have d₂ : orderOf z ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hz0
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).1 d₁ with h₁ | h₃
  · exact hz1 (orderOf_eq_one_iff.1 h₁)
  · rw [h₃] at d₂
    omega

private theorem inert_residue_norm_zero (hp : p % 3 = 2) (hp₂ : p ≠ 2) (x y : ZMod p)
    (h : x ^ 2 + 3 * y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hy
    apply not_square_neg_three_at_inert_prime hp hp₂ (x / y)
    rw [div_pow, div_eq_iff (pow_ne_zero _ hy)]
    linear_combination h
  subst y
  exact ⟨(pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).1 (by simpa using h), rfl⟩

variable {p : ℕ} [Fact p.Prime]

private theorem inert_norm_divisibility (hp : p % 3 = 2) (hp₂ : p ≠ 2)
    {x y : ℤ} (h : (p : ℤ) ∣ x ^ 2 + 3 * y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hz
  have hxy := inert_residue_norm_zero hp hp₂ _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hxy.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hxy.2⟩

private theorem inert_integer_norm_even (hp : p % 3 = 2) (hp₂ : p ≠ 2) (x y : ℤ)
    (h : x ^ 2 + 3 * y ^ 2 ≠ 0) :
    Even (padicValInt p (x ^ 2 + 3 * y ^ 2)) := by
  by_cases hd : (p : ℤ) ∣ x ^ 2 + 3 * y ^ 2
  · obtain ⟨⟨u, hx_eq⟩, ⟨v, hy_eq⟩⟩ := inert_norm_divisibility hp hp₂ hd
    have hx : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have huv : u ^ 2 + 3 * v ^ 2 ≠ 0 := by
      intro hz
      apply h
      rw [hx_eq, hy_eq]
      linear_combination ((p : ℤ) ^ 2) * hz
    have hw : x ^ 2 + 3 * y ^ 2 =
        (p : ℤ) * ((p : ℤ) * (u ^ 2 + 3 * v ^ 2)) := by rw [hx_eq, hy_eq]; ring
    rw [hw, padicValInt.mul hx (mul_ne_zero hx huv), padicValInt.mul hx huv, padicValInt_self]
    obtain ⟨k, hk⟩ := inert_integer_norm_even hp hp₂ u v huv
    exact ⟨k + 1, by omega⟩
  · simp [padicValInt.eq_zero_of_not_dvd hd]
termination_by padicValInt p (x ^ 2 + 3 * y ^ 2)
decreasing_by
  rw [hw, padicValInt.mul hx (mul_ne_zero hx huv), padicValInt.mul hx huv, padicValInt_self]
  omega

private theorem clear_two_denominators (x y : ℚ) :
    ∃ A B D : ℤ, 0 < D ∧ x = (A : ℚ) / D ∧ y = (B : ℚ) / D := by
  have hx : x = (x.num : ℚ) / x.den := by
    simpa [Rat.divInt_eq_div] using (Rat.num_divInt_den x).symm
  have hy : y = (y.num : ℚ) / y.den := by
    simpa [Rat.divInt_eq_div] using (Rat.num_divInt_den y).symm
  refine ⟨x.num * y.den, y.num * x.den, (x.den : ℤ) * y.den, ?_, ?_, ?_⟩
  · exact mul_pos (by exact_mod_cast x.den_pos) (by exact_mod_cast y.den_pos)
  · conv_lhs => rw [hx]
    push_cast
    field_simp [show (x.den : ℚ) ≠ 0 by exact_mod_cast x.den_nz,
      show (y.den : ℚ) ≠ 0 by exact_mod_cast y.den_nz]
  · conv_lhs => rw [hy]
    push_cast
    field_simp [show (x.den : ℚ) ≠ 0 by exact_mod_cast x.den_nz,
      show (y.den : ℚ) ≠ 0 by exact_mod_cast y.den_nz]

private theorem inert_rational_norm_even {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) (hp₂ : p ≠ 2)
    (x y : ℚ) (h : x ^ 2 + 3 * y ^ 2 ≠ 0) :
    Even (padicValRat p (x ^ 2 + 3 * y ^ 2)) := by
  obtain ⟨A, B, D, hd, hx, hy⟩ := clear_two_denominators x y
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hs : x ^ 2 + 3 * y ^ 2 = ((A ^ 2 + 3 * B ^ 2 : ℤ) : ℚ) / (D : ℚ) ^ 2 := by
    rw [hx, hy]
    push_cast
    ring
  have hAB : A ^ 2 + 3 * B ^ 2 ≠ (0 : ℤ) := by
    intro hz
    apply h
    simp [hs, hz]
  rw [hs, padicValRat.div (by exact_mod_cast hAB) (pow_ne_zero _ hD),
    padicValRat.pow, padicValRat.of_int]
  obtain ⟨k, hk⟩ := inert_integer_norm_even hp hp₂ A B hAB
  refine ⟨(k : ℤ) - padicValRat p (D : ℚ), ?_⟩
  have hk' : (padicValInt p (A ^ 2 + 3 * B ^ 2) : ℤ) = (k : ℤ) + k := by exact_mod_cast hk
  omega

private theorem primitive_height_pair (a b : ℚ) (hab : a ^ 2 + b ^ 2 = 4 / 9) :
    ∃ u v : ℤ, ∃ w : ℕ, 0 < w ∧ u ^ 2 + v ^ 2 = (w : ℤ) ^ 2 ∧
      a = 2 * (u : ℚ) / (3 * w) ∧ b = 2 * (v : ℚ) / (3 * w) ∧
      ∀ q : ℕ, q.Prime → ¬((q : ℤ) ∣ u ∧ (q : ℤ) ∣ v ∧ (q : ℤ) ∣ (w : ℤ)) := by
  classical
  let x := (3 / 2 : ℚ) * a
  let y := (3 / 2 : ℚ) * b
  let eligible (d : ℕ) := 0 < d ∧ ∃ u v : ℤ,
    x = (u : ℚ) / (d : ℚ) ∧ y = (v : ℚ) / (d : ℚ)
  have existsDenom : ∃ d, eligible d := by
    obtain ⟨u, v, D, hD, hx, hy⟩ := clear_two_denominators x y
    have hcast : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD.le
    have hcastQ : (D.toNat : ℚ) = (D : ℚ) := by exact_mod_cast hcast
    exact ⟨D.toNat, by omega, u, v, by simpa [hcastQ] using hx, by simpa [hcastQ] using hy⟩
  obtain ⟨hw, u, v, hx, hy⟩ := Nat.find_spec existsDenom
  generalize hw_def : Nat.find existsDenom = w at hw hx hy
  have hwd : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have hunit : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x, y]
    linear_combination (9 / 4 : ℚ) * hab
  have hpyth : u ^ 2 + v ^ 2 = (w : ℤ) ^ 2 := by
    rw [hx, hy] at hunit
    field_simp at hunit
    exact_mod_cast hunit
  have ha : a = 2 * (u : ℚ) / (3 * w) := by
    dsimp [x] at hx
    rw [eq_div_iff hwd] at hx
    apply (eq_div_iff (mul_ne_zero (by norm_num) hwd)).2
    linear_combination (2 : ℚ) * hx
  have hb : b = 2 * (v : ℚ) / (3 * w) := by
    dsimp [y] at hy
    rw [eq_div_iff hwd] at hy
    apply (eq_div_iff (mul_ne_zero (by norm_num) hwd)).2
    linear_combination (2 : ℚ) * hy
  refine ⟨u, v, w, hw, hpyth, ha, hb, ?_⟩
  intro q hq ⟨du, dv, dw⟩
  obtain ⟨u', hu'⟩ := du
  obtain ⟨v', hv'⟩ := dv
  have dw' : q ∣ w := by exact_mod_cast dw
  obtain ⟨z, hz⟩ := dw'
  have hzpos : 0 < z := by
    by_contra! h
    have hz0 : z = 0 := by omega
    rw [hz, hz0, Nat.mul_zero] at hw
    omega
  have hless : z < w := by
    rw [hz]
    calc
      z = 1 * z := (one_mul z).symm
      _ < q * z := Nat.mul_lt_mul_of_pos_right hq.one_lt hzpos
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hzQ : (z : ℚ) ≠ 0 := by exact_mod_cast hzpos.ne'
  have hz_eligible : eligible z := by
    refine ⟨hzpos, u', v', ?_, ?_⟩
    · rw [hx, hu', hz]
      push_cast
      field_simp
    · rw [hy, hv', hz]
      push_cast
      field_simp
  have hmin := Nat.find_min' existsDenom hz_eligible
  rw [hw_def] at hmin
  exact (not_le_of_gt hless) hmin

private theorem odd_inert_factor_of_residue_two (N : ℕ) (hN : N % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ Odd (N.factorization q) := by
  classical
  by_contra! h
  have hn : N ≠ 0 := by omega
  have hcast : (N : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff' N 2 3).2 (by omega)
  have hf : ∀ q ∈ N.factorization.support, (q : ZMod 3) ^ N.factorization q = 1 := by
    intro q hq
    have hq₁ : q.Prime := Nat.prime_of_mem_primeFactors (by simpa using hq)
    have hD : q ∣ N := Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.1 hq)
    have hq₀ : q % 3 ≠ 0 := by
      intro habs
      have d : 3 ∣ q := Nat.dvd_of_mod_eq_zero habs
      have d' := d.trans hD
      omega
    have hcases : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hcases with hcase | hcase
    · have hcast' : (q : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' q 1 3).2 (by omega)
      simp [hcast']
    · have he : Even (N.factorization q) := Nat.not_odd_iff_even.1 (h q hq₁ hcase)
      obtain ⟨k, hk⟩ := he
      have hcast' : (q : ZMod 3) = -1 := by
        have hx : (q : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff' q 2 3).2 (by omega)
        exact hx.trans (by decide)
      rw [hcast', hk, ← two_mul, pow_mul]
      norm_num
  have hnProd : (N : ZMod 3) = ∏ q ∈ N.factorization.support, (q : ZMod 3) ^ N.factorization q := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    simp [Finsupp.prod]
  have hOne := hnProd.trans (Finset.prod_eq_one hf)
  exact (by decide : (2 : ZMod 3) ≠ 1) (hcast.symm.trans hOne)

private theorem primitive_hypotenuse_odd {u v : ℤ} {w : ℕ}
    (h : u ^ 2 + v ^ 2 = (w : ℤ) ^ 2)
    (prim : ∀ q : ℕ, q.Prime → ¬((q : ℤ) ∣ u ∧ (q : ℤ) ∣ v ∧ (q : ℤ) ∣ (w : ℤ))) :
    (w : ℤ) % 2 = 1 := by
  have hm := congrArg (fun n : ℤ => n % 4) h
  rw [Int.add_emod, Int.sq_emod_four, Int.sq_emod_four, Int.sq_emod_four] at hm
  by_contra! hn
  have hw : (w : ℤ) % 2 = 0 := by omega
  have hu : u % 2 = 0 := by omega
  have hv : v % 2 = 0 := by omega
  apply prim 2 (by decide)
  exact ⟨Int.dvd_of_emod_eq_zero hu, Int.dvd_of_emod_eq_zero hv, Int.dvd_of_emod_eq_zero hw⟩

private theorem primitive_nonthree_leg {u v : ℤ} {w : ℕ}
    (h : u ^ 2 + v ^ 2 = (w : ℤ) ^ 2)
    (prim : ∀ q : ℕ, q.Prime → ¬((q : ℤ) ∣ u ∧ (q : ℤ) ∣ v ∧ (q : ℤ) ∣ (w : ℤ))) :
    u % 3 ≠ 0 ∨ v % 3 ≠ 0 := by
  by_contra! hz
  obtain ⟨hu, hv⟩ := hz
  have hu3 : (u : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (Int.dvd_of_emod_eq_zero hu)
  have hv3 : (v : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    (Int.dvd_of_emod_eq_zero hv)
  have hm := congrArg (fun t : ℤ => (t : ZMod 3)) h
  push_cast at hm
  rw [hu3, hv3] at hm
  have hw3 : (w : ZMod 3) = 0 := by
    apply (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).1
    simpa using hm.symm
  apply prim 3 (by decide)
  exact ⟨Int.dvd_of_emod_eq_zero hu, Int.dvd_of_emod_eq_zero hv,
    (ZMod.intCast_zmod_eq_zero_iff_dvd (w : ℤ) 3).1 (by exact_mod_cast hw3)⟩

private theorem inert_prime_in_plus_factor {u : ℤ} {w : ℕ}
    (hw : 0 < w) (hwu : |u| ≤ (w : ℤ))
    (hwodd : (w : ℤ) % 2 = 1) (hu : u % 3 ≠ 0) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧
      q ≠ 2 ∧ Odd ((3 * (w : ℤ) + 2 * (e * u)).natAbs.factorization q) := by
  let e : ℤ := if u % 3 = 1 then 1 else -1
  have he : e = 1 ∨ e = -1 := by dsimp [e]; split <;> simp
  let L : ℤ := 3 * (w : ℤ) + 2 * (e * u)
  have hL : 0 < L := by
    have hw' : (0 : ℤ) < w := by exact_mod_cast hw
    have hu' := (abs_le.mp hwu)
    dsimp [L]
    rcases he with h | h <;> rw [h] <;> omega
  have hL3 : L % 3 = 2 := by
    have hu3 : u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases hu3 with hu3 | hu3
    · have he1 : e = 1 := by simp [e, hu3]
      dsimp [L]
      rw [he1]
      omega
    · have he1 : e = -1 := by simp [e, hu3]
      dsimp [L]
      rw [he1]
      omega
  have hLodd : L % 2 = 1 := by dsimp [L]; omega
  have lift : (L.natAbs : ℤ) = L := Int.natAbs_of_nonneg hL.le
  have nat3 : L.natAbs % 3 = 2 := by exact_mod_cast (show ((L.natAbs : ℤ) % 3) = 2 by rwa [lift])
  obtain ⟨q,hq,hq3,hqOdd⟩ := odd_inert_factor_of_residue_two L.natAbs nat3
  refine ⟨e, he, q, hq, hq3, ?_, hqOdd⟩
  intro heq
  subst q
  have hne : L.natAbs.factorization 2 ≠ 0 := by
    intro hz
    rw [hz] at hqOdd
    exact (by decide : ¬Odd (0 : ℕ)) hqOdd
  have hd : 2 ∣ L.natAbs := Nat.dvd_of_factorization_pos hne
  have hd' : (2 : ℤ) ∣ L := by
    rw [← lift]
    exact_mod_cast hd
  exact (by omega : ¬(2 : ℤ) ∣ L) hd'

private theorem inert_factor_separated {u v : ℤ} {w p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 2) (hp2 : p ≠ 2)
    (pyth : u ^ 2 + v ^ 2 = (w : ℤ) ^ 2)
    (primitive : ¬((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ (w : ℤ)))
    (main : (p : ℤ) ∣ 3 * (w : ℤ) + 2 * u) :
    ¬((p : ℤ) ∣ 3 * (w : ℤ) - 2 * u) ∧
    ¬((p : ℤ) ∣ 3 * (w : ℤ) + 2 * v) ∧
    ¬((p : ℤ) ∣ 3 * (w : ℤ) - 2 * v) := by
  let U : ZMod p := u
  let V : ZMod p := v
  let W : ZMod p := w
  have two : (2 : ZMod p) ≠ 0 := inert_small_cast 2 (by decide) hp2
  have three : (3 : ZMod p) ≠ 0 := inert_small_cast 3 (by decide) (by omega)
  have seven : (7 : ZMod p) ≠ 0 := inert_small_cast 7 (by decide) (by omega)
  have cast_dvd (a : ℤ) : (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm
  have hpyth : U ^ 2 + V ^ 2 = W ^ 2 := by
    have hm := congrArg (fun a : ℤ => (a : ZMod p)) pyth
    push_cast at hm
    exact hm
  have chosen : 3 * W + 2 * U = 0 := by
    have hm := (cast_dvd _).1 main
    push_cast at hm
    exact hm
  have Wne : W ≠ 0 := by
    intro hz
    have hu : U = 0 := by
      rw [hz, mul_zero, zero_add] at chosen
      exact (mul_eq_zero.mp chosen).resolve_left two
    have hv : V = 0 := by
      rw [hu, hz] at hpyth
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).1 (by simpa using hpyth)
    apply primitive
    exact ⟨(cast_dvd _).2 hu, (cast_dvd _).2 hv, (cast_dvd _).2 (by exact_mod_cast hz)⟩
  have square_u : 4 * U ^ 2 = 9 * W ^ 2 := by
    linear_combination (2 * U - 3 * W) * chosen
  have cross : (4 : ZMod p) * V ^ 2 ≠ 9 * W ^ 2 := by
    intro h
    have impossible : (2 * 7 : ZMod p) * W ^ 2 = 0 := by
      linear_combination 4 * hpyth - square_u - h
    exact (mul_ne_zero (mul_ne_zero two seven) (pow_ne_zero _ Wne)) impossible
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hm := (cast_dvd _).1 hd
    push_cast at hm
    change 3 * W - 2 * U = 0 at hm
    have hz : (2 * 3 : ZMod p) * W = 0 := by linear_combination chosen + hm
    exact (mul_ne_zero (mul_ne_zero two three) Wne) hz
  · intro hd
    have hm := (cast_dvd _).1 hd
    push_cast at hm
    change 3 * W + 2 * V = 0 at hm
    apply cross
    linear_combination (2 * V - 3 * W) * hm
  · intro hd
    have hm := (cast_dvd _).1 hd
    push_cast at hm
    change 3 * W - 2 * V = 0 at hm
    apply cross
    linear_combination -(2 * V + 3 * W) * hm

private theorem factor_bounds {u v : ℤ} {w : ℕ} (hw : 0 < w)
    (h : u ^ 2 + v ^ 2 = (w : ℤ) ^ 2) :
    0 < 3 * (w : ℤ) + 2 * u ∧ 0 < 3 * (w : ℤ) - 2 * u ∧
    0 < 3 * (w : ℤ) + 2 * v ∧ 0 < 3 * (w : ℤ) - 2 * v := by
  have hu := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v] : u ^ 2 ≤ (w : ℤ) ^ 2) (by positivity)
  have hv := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u] : v ^ 2 ≤ (w : ℤ) ^ 2) (by positivity)
  exact ⟨by have := abs_le.mp hu; omega, by have := abs_le.mp hu; omega,
    by have := abs_le.mp hv; omega, by have := abs_le.mp hv; omega⟩

private theorem selected_inert_factor_odd_norm {u v : ℤ} {w p : ℕ} [Fact p.Prime]
    (hw : 0 < w) (h : u ^ 2 + v ^ 2 = (w : ℤ) ^ 2)
    (primitive : ¬((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ (w : ℤ)))
    (hp3 : p % 3 = 2) (hp2 : p ≠ 2)
    (chosen : Odd ((3 * (w : ℤ) + 2 * u).natAbs.factorization p)) :
    Odd (padicValRat p ((1 - (2 * (u : ℚ) / (3 * w)) ^ 2) *
      (1 - (2 * (v : ℚ) / (3 * w)) ^ 2))) := by
  let A : ℤ := 3 * (w : ℤ) + 2 * u
  let B : ℤ := 3 * (w : ℤ) - 2 * u
  let C : ℤ := 3 * (w : ℤ) + 2 * v
  let D : ℤ := 3 * (w : ℤ) - 2 * v
  have hn : A.natAbs.factorization p ≠ 0 := by
    intro hz
    change Odd (A.natAbs.factorization p) at chosen
    rw [hz] at chosen
    exact (by decide : ¬Odd (0 : ℕ)) chosen
  have hmain : (p : ℤ) ∣ A := by
    rw [Int.ofNat_dvd_left]
    exact Nat.dvd_of_factorization_pos hn
  obtain ⟨hB, hC, hD⟩ := inert_factor_separated hp3 hp2 h primitive hmain
  obtain ⟨ha,hb,hc,hd⟩ := factor_bounds hw h
  have hA0 : (A : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hC0 : (C : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have den : (3 : ℚ) * w ≠ 0 := by positivity
  have eq :
      (1 - (2 * (u : ℚ) / (3 * w)) ^ 2) * (1 - (2 * (v : ℚ) / (3 * w)) ^ 2) =
      ((A : ℚ) * B * C * D) / (3 * w) ^ 4 := by
    dsimp [A, B, C, D]
    push_cast
    field_simp
    ring
  have hodd : Odd (padicValRat p (A : ℚ)) := by
    rw [padicValRat.of_int]
    have he : padicValInt p A = A.natAbs.factorization p := by
      rw [padicValInt, Nat.factorization_def _ (Fact.out : p.Prime)]
    rw [he]
    change Odd (A.natAbs.factorization p) at chosen
    exact_mod_cast chosen
  have bv : padicValRat p (B : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hB]
    rfl
  have cv : padicValRat p (C : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hC]
    rfl
  have dv : padicValRat p (D : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hD]
    rfl
  rw [eq, padicValRat.div (mul_ne_zero (mul_ne_zero (mul_ne_zero hA0 hB0) hC0) hD0)
    (pow_ne_zero _ den), padicValRat.mul (mul_ne_zero (mul_ne_zero hA0 hB0) hC0) hD0,
    padicValRat.mul (mul_ne_zero hA0 hB0) hC0, padicValRat.mul hA0 hB0,
    bv, cv, dv, padicValRat.pow]
  obtain ⟨k,hk⟩ := hodd
  exact ⟨k - 2 * padicValRat p ((3 : ℚ) * w), by omega⟩

private theorem primitive_norm_odd_of_first_leg {u v : ℤ} {w : ℕ} (hw : 0 < w)
    (pyth : u ^ 2 + v ^ 2 = (w : ℤ) ^ 2)
    (prim : ∀ q : ℕ, q.Prime → ¬((q : ℤ) ∣ u ∧ (q : ℤ) ∣ v ∧ (q : ℤ) ∣ (w : ℤ)))
    (hu : u % 3 ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ≠ 2 ∧
      Odd (padicValRat p ((1 - (2 * (u : ℚ) / (3 * w)) ^ 2) *
        (1 - (2 * (v : ℚ) / (3 * w)) ^ 2))) := by
  have hwodd := primitive_hypotenuse_odd pyth prim
  have hwu := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v] : u ^ 2 ≤ (w : ℤ) ^ 2) (by positivity)
  obtain ⟨e, he, p, hprime, hp3, hp2, hodd⟩ := inert_prime_in_plus_factor hw hwu hwodd hu
  let : Fact p.Prime := ⟨hprime⟩
  refine ⟨p, hprime, hp3, hp2, ?_⟩
  rcases he with rfl | rfl
  · exact selected_inert_factor_odd_norm hw pyth (prim p hprime) hp3 hp2 (by simpa using hodd)
  · have htrans : (-u) ^ 2 + v ^ 2 = (w : ℤ) ^ 2 := by simpa using pyth
    have hprim : ¬((p : ℤ) ∣ -u ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ (w : ℤ)) := by
      simpa using prim p hprime
    have hov := selected_inert_factor_odd_norm hw htrans hprim hp3 hp2 (by simpa using hodd)
    push_cast at hov
    have hneg : (2 * -(u : ℚ) / (3 * w)) ^ 2 = (2 * (u : ℚ) / (3 * w)) ^ 2 := by ring
    simpa only [hneg] using hov

private theorem rational_height_norm_impossible (a b x y : ℚ)
    (heights : a ^ 2 + b ^ 2 = 4 / 9)
    (norm : (1 - a ^ 2) * (1 - b ^ 2) = x ^ 2 + 3 * y ^ 2) : False := by
  obtain ⟨u,v,w,hw,pyth,ha,hb,prim⟩ := primitive_height_pair a b heights
  have hex : ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ≠ 2 ∧
        Odd (padicValRat p ((1 - a ^ 2) * (1 - b ^ 2))) := by
    rcases primitive_nonthree_leg pyth prim with hu | hv
    · rw [ha,hb]
      exact primitive_norm_odd_of_first_leg hw pyth prim hu
    · rw [mul_comm,ha,hb]
      have pyth' : v ^ 2 + u ^ 2 = (w : ℤ) ^ 2 := by simpa [add_comm] using pyth
      have prim' (q : ℕ) (hq : q.Prime) :
          ¬((q : ℤ) ∣ v ∧ (q : ℤ) ∣ u ∧ (q : ℤ) ∣ (w : ℤ)) := by
        rintro ⟨hv, hu, hw⟩
        exact prim q hq ⟨hu,hv,hw⟩
      exact primitive_norm_odd_of_first_leg hw pyth' prim' hv
  obtain ⟨p, hp, hp3, hp2, hodd⟩ := hex
  let : Fact p.Prime := ⟨hp⟩
  have hn : x ^ 2 + 3 * y ^ 2 ≠ 0 := by
    rw [← norm]
    exact ne_of_gt (mul_pos (by nlinarith [sq_nonneg b]) (by nlinarith [sq_nonneg a]))
  rw [norm] at hodd
  obtain ⟨k,hk⟩ := hodd
  obtain ⟨l,hl⟩ := inert_rational_norm_even hp3 hp2 x y hn
  omega

private theorem rational_fixed_projection_impossible :
    ¬ ∃ P : Matrix (Fin 7) (Fin 7) ℚ, FixedProjection P := by
  rintro ⟨P, hP⟩
  obtain ⟨a,b,x,y,h,n⟩ := rational_projection_yields_norm_identity P hP
  exact rational_height_norm_impossible a b x y h n

/-- A real point and points in every p-adic completion coexist with a rational obstruction. -/
theorem three_cycle_fixed_locus_local_global :
    (∃ P : Matrix (Fin 7) (Fin 7) ℝ, CommutingProjection P) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ P : Matrix (Fin 7) (Fin 7) ℚ_[p], CommutingProjection P) ∧
    ¬ (∃ P : Matrix (Fin 7) (Fin 7) ℚ, CommutingProjection P) := by
  simp only [← fixedProjection_iff_commuting]
  exact ⟨real_fixed_projection, padic_fixed_projection, rational_fixed_projection_impossible⟩

end D5.S3.Quantum.AURICOmega.SevenSlotThreeCycle
