/- GID: D5/S1/Digit/ConstantAdditionAffinity
   generality: G
   mirror-B: D5/B/S1/Digit/ConstantAdditionAffinity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adding a constant modulo two to the n is affine over F2 exactly for multiples of two to the n minus two, and an XOR translation exactly for multiples of two to the n minus one. -/
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false

namespace D5.S1.Digit.ConstantAdditionAffinity

/-- Two numbers agreeing below bit `m` and above bit `m` are equal. -/
private theorem eq_of_mod_div {m a b : ℕ} (h₁ : a % 2 ^ m = b % 2 ^ m)
    (h₂ : a / 2 ^ m = b / 2 ^ m) : a = b := by
  rw [← Nat.div_add_mod a (2 ^ m), ← Nat.div_add_mod b (2 ^ m), h₁, h₂]

/-- Adding a multiple of `2 ^ m` leaves the bits below `m` unchanged. -/
private theorem add_mul_mod_low (m j x d : ℕ) :
    (x + 2 ^ m * d) % 2 ^ (m + j) % 2 ^ m = x % 2 ^ m := by
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_add_right m j)),
    Nat.add_mul_mod_self_left]

/-- Adding `2 ^ m * d` modulo `2 ^ (m + j)` adds `d` modulo `2 ^ j` to the bits from `m` on. -/
private theorem add_mul_mod_high (m j x d : ℕ) :
    (x + 2 ^ m * d) % 2 ^ (m + j) / 2 ^ m = (x / 2 ^ m + d) % 2 ^ j := by
  rw [Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos m)]

/-- The four-point XOR of addition modulo four, the top two bits of the affine case. -/
private theorem four_point_mod_four :
    ∀ p < 4, ∀ q < 4, ∀ r < 4, ∀ d < 4,
      (p + d) % 2 ^ 2 ^^^ ((p ^^^ q) + d) % 2 ^ 2 ^^^ ((p ^^^ r) + d) % 2 ^ 2 ^^^
        ((p ^^^ q ^^^ r) + d) % 2 ^ 2 = 0 := by
  decide

/-- For odd `N`, the four numbers `N, N+1, N+2, N+3` modulo eight XOR to four. -/
private theorem four_consecutive_mod_eight :
    ∀ r < 8, r % 2 = 1 →
      (r + 0) % 8 ^^^ (r + 1) % 8 ^^^ (r + 2) % 8 ^^^ (r + 3) % 8 = 4 := by
  decide

/-- XOR of the four corners of an affine plane, with one common offset, vanishes bitwise. -/
private theorem xor_four_eq_zero (a b q r : ℕ) :
    a ^^^ b ^^^ (a ^^^ q ^^^ b) ^^^ (a ^^^ r ^^^ b) ^^^ (a ^^^ q ^^^ r ^^^ b) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.zero_testBit]
  cases a.testBit i <;> cases b.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl

/-- XOR of the four corners of an affine plane vanishes bitwise. -/
private theorem xor_four_corners (a q r : ℕ) :
    a ^^^ (a ^^^ q) ^^^ (a ^^^ r) ^^^ (a ^^^ q ^^^ r) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.zero_testBit]
  cases a.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> rfl

/-- Adding a multiple of `2 ^ (n - 1)` is the XOR with the same word. -/
private theorem add_eq_xor_of_dvd {n : ℕ} {c : BitVec n} (hc : 2 ^ (n - 1) ∣ c.toNat)
    (x : BitVec n) : x + c = x ^^^ c := by
  rcases n with _ | m
  · exact Subsingleton.elim _ _
  obtain ⟨d, hd⟩ := hc
  simp only [Nat.add_sub_cancel] at hd
  have hd2 : d < 2 := by
    have := c.isLt
    rw [hd, Nat.pow_succ] at this
    exact Nat.lt_of_mul_lt_mul_left this
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_xor, hd]
  have hx := x.isLt
  apply eq_of_mod_div (m := m)
  · rw [add_mul_mod_low m 1, Nat.xor_mod_two_pow, Nat.mul_mod_right, Nat.xor_zero]
  · rw [add_mul_mod_high m 1, Nat.xor_div_two_pow,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos m)]
    have hp : x.toNat / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), ← Nat.pow_succ']
      exact hx
    generalize x.toNat / 2 ^ m = p at hp
    clear hd hx
    revert p d
    decide

/-- **Affinity criterion.** On `n`-bit words, adding the constant `c` modulo `2 ^ n` is an
`F₂`-affine map, i.e. every four-point XOR of its values over an affine plane vanishes, if and
only if `2 ^ (n - 2)` divides `c`. -/
theorem add_const_affine_iff (n : ℕ) (c : BitVec n) :
    (∀ x u v : BitVec n,
      (x + c) ^^^ ((x ^^^ u) + c) ^^^ ((x ^^^ v) + c) ^^^ ((x ^^^ u ^^^ v) + c) = 0) ↔
      2 ^ (n - 2) ∣ c.toNat := by
  constructor
  · intro h
    by_contra hnd
    have hc0 : c.toNat ≠ 0 := by
      intro h0
      exact hnd (h0 ▸ dvd_zero _)
    obtain ⟨k, c', hodd, hkc⟩ := Nat.exists_eq_two_pow_mul_odd hc0
    have hk : k + 3 ≤ n := by
      by_contra hk
      exact hnd (hkc ▸ Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) c')
    have hlt : ∀ j < 4, 2 ^ k * j < 2 ^ n := by
      intro j hj
      calc 2 ^ k * j < 2 ^ k * 8 := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos k)
        _ = 2 ^ (k + 3) := by rw [Nat.pow_add]
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hk
    have hQ := congrArg BitVec.toNat
      (h 0#n (BitVec.ofNat n (2 ^ k * 1)) (BitVec.ofNat n (2 ^ k * 2)))
    have hxor : (2 ^ k * 1) ^^^ (2 ^ k * 2) = 2 ^ k * 3 := by
      rw [Nat.mul_comm _ 1, Nat.mul_comm _ 2, Nat.mul_comm _ 3, ← Nat.shiftLeft_eq,
        ← Nat.shiftLeft_eq, ← Nat.shiftLeft_xor_distrib, Nat.shiftLeft_eq]
      rfl
    simp only [BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hlt 1 (by omega)), Nat.mod_eq_of_lt (hlt 2 (by omega)),
      BitVec.ofNat_eq_ofNat, Nat.zero_mod, Nat.zero_add, Nat.zero_xor,
      hxor] at hQ
    have hQ' := congrArg (fun t => t / 2 ^ k % 2 ^ 3) hQ
    simp only [Nat.zero_div, Nat.zero_mod, Nat.xor_div_two_pow, Nat.xor_mod_two_pow] at hQ'
    have hn : n = k + (n - k) := by omega
    have hhigh : ∀ j < 4,
        (2 ^ k * j + c.toNat) % 2 ^ n / 2 ^ k % 2 ^ 3 = (c' % 8 + j) % 8 := by
      intro j _
      rw [hkc, hn, add_mul_mod_high k (n - k), Nat.mul_div_cancel_left _ (Nat.two_pow_pos k),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 3 ≤ n - k)),
        show (2 : ℕ) ^ 3 = 8 from rfl]
      omega
    have h0 := hhigh 0 (by omega)
    rw [Nat.mul_zero, Nat.zero_add] at h0
    rw [h0, hhigh 1 (by omega), hhigh 2 (by omega), hhigh 3 (by omega),
      four_consecutive_mod_eight _ (Nat.mod_lt _ (by omega)) (by
        rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact Nat.odd_iff.mp hodd)] at hQ'
    exact absurd hQ' (by decide)
  · intro hc x u v
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hc' : 2 ^ (n - 1) ∣ c.toNat := by
        rw [show n - 1 = 0 by omega]
        exact one_dvd _
      simp only [add_eq_xor_of_dvd hc']
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_xor]
      exact xor_four_eq_zero _ _ _ _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨d, hd⟩ := hc
      simp only [Nat.add_sub_cancel] at hd
      have hd4 : d < 4 := by
        have := c.isLt
        rw [hd, Nat.pow_add] at this
        exact Nat.lt_of_mul_lt_mul_left this
      have hhi : ∀ y : BitVec (m + 2), y.toNat / 2 ^ m < 4 := fun y => by
        have h := y.isLt
        rw [Nat.pow_add, show (2 : ℕ) ^ 2 = 4 from rfl, Nat.mul_comm] at h
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_xor, BitVec.ofNat_eq_ofNat, BitVec.toNat_zero, hd]
      apply eq_of_mod_div (m := m)
      · simp only [Nat.xor_mod_two_pow, add_mul_mod_low m 2, Nat.zero_mod]
        exact xor_four_corners _ _ _
      · simp only [Nat.xor_div_two_pow, add_mul_mod_high m 2, Nat.zero_div]
        exact four_point_mod_four _ (hhi x) _ (hhi u) _ (hhi v) _ hd4

/-- **XOR-translation criterion.** On `n`-bit words, adding the constant `c` modulo `2 ^ n`
coincides with XOR by one fixed word if and only if `2 ^ (n - 1)` divides `c`. -/
theorem add_const_eq_xor_iff (n : ℕ) (c : BitVec n) :
    (∃ e : BitVec n, ∀ x : BitVec n, x + c = x ^^^ e) ↔ 2 ^ (n - 1) ∣ c.toNat := by
  constructor
  · rintro ⟨e, he⟩
    have hce : c = e := by simpa using he 0#n
    have h2 := congrArg BitVec.toNat (he c)
    rw [← hce, BitVec.xor_self, BitVec.toNat_add, BitVec.toNat_zero] at h2
    rcases n with _ | m
    · exact one_dvd _
    · rw [Nat.add_sub_cancel]
      have h3 : 2 ^ (m + 1) ∣ 2 * c.toNat := by
        rw [Nat.two_mul]; exact Nat.dvd_of_mod_eq_zero h2
      rw [Nat.pow_succ'] at h3
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) h3
  · intro hc
    exact ⟨c, add_eq_xor_of_dvd hc⟩

end D5.S1.Digit.ConstantAdditionAffinity
