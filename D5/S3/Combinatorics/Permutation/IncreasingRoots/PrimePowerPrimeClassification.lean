/- GID: D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimePowerPrimeClassification
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/IncreasingRoots/PrimePowerPrimeClassification
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Realizes every proper-divisor upset at a prime-power-times-prime length. -/

import D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! # Increasing-root profiles at prime-power-times-prime lengths -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification

open D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
  (ProperDivisorUpset Shape Shape.mk Shape.length Shape.cutCount realize_shape realize_principal)

private abbrev Proper (n k : ℕ) : Prop := 1 < k ∧ k < n ∧ k ∣ n

private theorem pow_split {p a h : ℕ} (hh : h ≤ a) :
    p ^ (a - h) * p ^ h = p ^ a := by
  rw [← pow_add, Nat.sub_add_cancel hh]

private theorem proper_pure {p q a h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hh : 0 < h) (ha : h ≤ a) : Proper (p ^ a * q) (p ^ h) := by
  refine ⟨?_, ?_, (Nat.pow_dvd_pow p ha).trans (dvd_mul_right _ _)⟩
  · simpa only [pow_zero] using (pow_lt_pow_right₀ hp.one_lt hh)
  · have hpa : p ^ a < p ^ a * q := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt (pow_pos hp.pos a)
    exact (pow_le_pow_right₀ hp.one_lt.le ha).trans_lt hpa

private theorem proper_mixed {p q a h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hh : h < a) : Proper (p ^ a * q) (p ^ h * q) := by
  refine ⟨?_, Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt hh) hq.pos,
    mul_dvd_mul_right (Nat.pow_dvd_pow p hh.le) q⟩
  have hpw : 1 ≤ p ^ h := Nat.succ_le_of_lt (pow_pos hp.pos h)
  have hqle : q ≤ p ^ h * q := by simpa only [one_mul] using Nat.mul_le_mul_right q hpw
  exact hq.one_lt.trans_le hqle

private theorem proper_iff_two_chains {p q a k : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Proper (p ^ a * q) k ↔
      (∃ h, 0 < h ∧ h ≤ a ∧ k = p ^ h) ∨
      (∃ h, h < a ∧ k = p ^ h * q) := by
  constructor
  · rintro ⟨hk, hkn, hd⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨h, hha, rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    rcases (Nat.dvd_prime hq).mp hv with rfl | rfl
    · refine Or.inl ⟨h, ?_, hha, mul_one _⟩
      by_contra! hz
      have hz' : h = 0 := by omega
      simp [hz'] at hk
    · refine Or.inr ⟨h, lt_of_le_of_ne hha ?_, rfl⟩
      intro he
      subst h
      exact (lt_irrefl _) hkn
  · rintro (⟨h, hh, ha, rfl⟩ | ⟨h, hh, rfl⟩)
    · exact proper_pure hp hq hh ha
    · exact proper_mixed hp hq hh

private theorem pure_dvd_mixed_iff {p q i h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : p ^ i ∣ p ^ h * q ↔ i ≤ h := by
  have hcop : (p ^ i).Coprime q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left i
  exact hcop.dvd_mul_right.trans (Nat.pow_dvd_pow_iff_le_right hp.one_lt)

private theorem mixed_dvd_mixed_iff {p q j h : ℕ} (hp : p.Prime) (hq : q.Prime) :
    p ^ j * q ∣ p ^ h * q ↔ j ≤ h :=
  (Nat.mul_dvd_mul_iff_right hq.pos).trans (Nat.pow_dvd_pow_iff_le_right hp.one_lt)

private theorem quotient_at_pure {p q a h : ℕ} (hp : 0 < p) (hh : h ≤ a) :
    p ^ a * q / p ^ h = p ^ (a - h) * q := by
  have hfactor : (p ^ (a - h) * q) * p ^ h = p ^ a * q := by
    calc
      _ = (p ^ (a - h) * p ^ h) * q := by ac_rfl
      _ = _ := by rw [pow_split hh]
  rw [← hfactor, Nat.mul_div_cancel _ (pow_pos hp h)]

private theorem quotient_at_mixed {p q a h : ℕ} (hp : 0 < p) (hq : 0 < q) (hh : h ≤ a) :
    p ^ a * q / (p ^ h * q) = p ^ (a - h) := by
  have hfactor : p ^ (a - h) * (p ^ h * q) = p ^ a * q := by
    rw [← mul_assoc, pow_split hh]
  rw [← hfactor, Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos hp h) hq)]

private theorem exists_cut {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hji : j < i) :
    ∃ B, 1 < B ∧ B < p ^ i * q ∧ q ∣ B ∧ (B ≡ 1 [MOD p]) ∧
      (p ^ (i - j) ∣ B - 1) ∧ (0 < j → ¬ p ^ (i - j + 1) ∣ B - 1) := by
  let e := i - j
  let r := if j = 0 then 1 else p ^ e + 1
  have he : 0 < e := by
    dsimp only [e]
    omega
  have hei : e ≤ i := Nat.sub_le i j
  have hpow : 1 < p ^ e := by
    simpa only [pow_zero] using pow_lt_pow_right₀ hp.one_lt he
  have hnext : p ^ e + 1 < p ^ (e + 1) := by
    rw [pow_succ]
    have hdouble := Nat.mul_le_mul_left (p ^ e) hp.two_le
    omega
  have hr : 0 < r := by
    by_cases hj : j = 0 <;> simp [r, hj]
  have hrlt : r < p ^ i := by
    by_cases hj : j = 0
    · simpa only [r, ite_eq_left hj] using
        hpow.trans_le (pow_le_pow_right₀ hp.one_lt.le hei)
    · have hstep : e + 1 ≤ i := by
        dsimp only [e]
        omega
      simpa only [r, ite_eq_right hj] using
        hnext.trans_le (pow_le_pow_right₀ hp.one_lt.le hstep)
  have hcop : (p ^ i).Coprime q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left i
  let z := Nat.chineseRemainder hcop r 0
  let B := z.val
  have hcong : B ≡ r [MOD p ^ i] := z.property.1
  have hqB : q ∣ B := Nat.modEq_zero_iff_dvd.mp z.property.2
  have hBM : B < p ^ i * q :=
    Nat.chineseRemainder_lt_mul hcop r 0 (pow_pos hp.pos i).ne' hq.pos.ne'
  have hBpos : 0 < B := Nat.pos_of_ne_zero fun hz => by
    have hrem : B % (p ^ i) = r :=
      (show B % (p ^ i) = r % (p ^ i) from hcong).trans (Nat.mod_eq_of_lt hrlt)
    rw [hz, Nat.zero_mod] at hrem
    exact hr.ne' hrem.symm
  have hB : 1 < B := hq.one_lt.trans_le (Nat.le_of_dvd hBpos hqB)
  have hres : r ≡ 1 [MOD p ^ e] := by
    by_cases hj : j = 0
    · simpa only [r, ite_eq_left hj] using (Nat.ModEq.refl (n := p ^ e) 1)
    · simpa only [r, ite_eq_right hj] using (Nat.add_modEq_left (n := p ^ e) (a := 1))
  have heq : B ≡ 1 [MOD p ^ e] := (hcong.of_dvd (Nat.pow_dvd_pow p hei)).trans hres
  have hpdiv : p ∣ p ^ e := by
    simpa only [pow_one] using Nat.pow_dvd_pow p (Nat.succ_le_of_lt he)
  refine ⟨B, hB, hBM, hqB, heq.of_dvd hpdiv, heq.symm.dvd', ?_⟩
  intro hj hdvd
  have hstep : e + 1 ≤ i := by
    dsimp only [e]
    omega
  have hsmall : B ≡ r [MOD p ^ (e + 1)] := hcong.of_dvd (Nat.pow_dvd_pow p hstep)
  have hone : B ≡ 1 [MOD p ^ (e + 1)] :=
    (Nat.modEq_of_dvd' hB.le hdvd).symm
  have hr' : r = p ^ e + 1 := by simp only [r, ite_eq_right (ne_of_gt hj)]
  have hrsmall : r < p ^ (e + 1) := hr'.trans_lt hnext
  have honesmall : 1 < p ^ (e + 1) := (show 1 ≤ r from hr).trans_lt hrsmall
  have hbad : r ≡ 1 [MOD p ^ (e + 1)] := hsmall.symm.trans hone
  change r % (p ^ (e + 1)) = 1 % (p ^ (e + 1)) at hbad
  rw [Nat.mod_eq_of_lt hrsmall, Nat.mod_eq_of_lt honesmall] at hbad
  omega

private theorem two_block_score_iff_interval {x y tail D k : ℕ} (hD : 0 < D)
    (hlen : x + y + tail = D * k) :
    (x ⌈/⌉ D) + (y ⌈/⌉ D) ≤ k ↔ ∃ c : ℕ, y ≤ D * c ∧ D * c ≤ y + tail := by
  constructor
  · intro hscore
    refine ⟨y ⌈/⌉ D, (ceilDiv_le_iff_le_mul hD).mp le_rfl, ?_⟩
    have hx : x ≤ D * (x ⌈/⌉ D) := (ceilDiv_le_iff_le_mul hD).mp le_rfl
    have hscaled := Nat.mul_le_mul_left D hscore
    rw [Nat.mul_add] at hscaled
    omega
  · rintro ⟨c, hy, hc⟩
    have hck : c ≤ k := Nat.le_of_mul_le_mul_left (by omega) hD
    have hsplit : D * (k - c) + D * c = D * k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hck]
    have hx : x ≤ D * (k - c) := by omega
    have hfirst : x ⌈/⌉ D ≤ k - c := (ceilDiv_le_iff_le_mul hD).mpr hx
    have hsecond : y ⌈/⌉ D ≤ c := (ceilDiv_le_iff_le_mul hD).mpr hy
    omega

private theorem scaled_two_block_score {s x B D k : ℕ} (hs : 0 < s)
    (hB : 1 ≤ B) (hD : 0 < D) (hlen : x + s * (B - 1) + s = (s * D) * k) :
    (x ⌈/⌉ (s * D)) + ((s * (B - 1)) ⌈/⌉ (s * D)) ≤ k ↔ D ∣ B ∨ D ∣ B - 1 := by
  have hupper : s * (B - 1) + s = s * B := by
    calc
      s * (B - 1) + s = s * (B - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = s * B := by rw [Nat.sub_add_cancel hB]
  rw [two_block_score_iff_interval (Nat.mul_pos hs hD) hlen]
  simp only [hupper, Nat.mul_assoc, Nat.mul_le_mul_left_iff hs]
  constructor
  · rintro ⟨c, hlo, hhi⟩
    rcases (show D * c = B ∨ D * c = B - 1 by omega) with h | h
    · exact Or.inl ⟨c, h.symm⟩
    · exact Or.inr ⟨c, h.symm⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨c, by omega, by omega⟩
    · exact ⟨c, by omega, by omega⟩

private theorem two_block_score_of_dvd {x y tail D k : ℕ} (hD : 0 < D)
    (hx : D ∣ x) (hlen : x + y + tail = D * k) :
    (x ⌈/⌉ D) + (y ⌈/⌉ D) ≤ k := by
  apply (two_block_score_iff_interval hD hlen).mpr
  have htotal : D ∣ x + (y + tail) := by
    rw [← Nat.add_assoc, hlen]
    exact dvd_mul_right D k
  obtain ⟨c, hc⟩ := (Nat.dvd_add_iff_right hx).mpr htotal
  exact ⟨c, by omega, hc.ge⟩

private theorem upset_decomposition {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {U : Set ℕ} (hU : ProperDivisorUpset (p ^ a * q) U) :
    (∃ d, 0 < d ∧ d ∣ p ^ a * q ∧
      ∀ k, Proper (p ^ a * q) k → (d ∣ k ↔ k ∈ U)) ∨
    (∃ i j, j < i ∧ i ≤ a ∧
      (∀ h, 0 < h → h ≤ a → (p ^ h ∈ U ↔ i ≤ h)) ∧
      (∀ h, h < a → (p ^ h * q ∈ U ↔ j ≤ h))) := by
  classical
  let P (h : ℕ) : Prop := 0 < h ∧ h ≤ a ∧ p ^ h ∈ U
  let Q (h : ℕ) : Prop := h < a ∧ p ^ h * q ∈ U
  have principal {d : ℕ} (hd : d ∈ U) (hdivide : ∀ k ∈ U, d ∣ k) :
      ∃ d, 0 < d ∧ d ∣ p ^ a * q ∧
        ∀ k, Proper (p ^ a * q) k → (d ∣ k ↔ k ∈ U) := by
    have hd' : Proper (p ^ a * q) d := hU.1 hd
    exact ⟨d, Nat.zero_lt_one.trans hd'.1, hd'.2.2,
      fun k hk => ⟨fun h => hU.2 hd hk h, hdivide k⟩⟩
  have mixed_min (hex : ∃ j, Q j) :
      ∃ j, Q j ∧ ∀ h, h < a → (p ^ h * q ∈ U ↔ j ≤ h) := by
    let j := Nat.find hex
    have hj : Q j := Nat.find_spec hex
    refine ⟨j, hj, fun h hh => ⟨?_, ?_⟩⟩
    · intro hu
      exact Nat.find_min' hex (show Q h from ⟨hh, hu⟩)
    · intro hmin
      exact hU.2 hj.2 (proper_mixed hp hq hh) ((mixed_dvd_mixed_iff hp hq).mpr hmin)
  by_cases hpure : ∃ i, P i
  · let i := Nat.find hpure
    have hi : P i := Nat.find_spec hpure
    have pure_min (h : ℕ) (hh : 0 < h) (ha : h ≤ a) : p ^ h ∈ U ↔ i ≤ h :=
      ⟨fun hu => Nat.find_min' hpure (show P h from ⟨hh, ha, hu⟩),
        fun hmin => hU.2 hi.2.2 (proper_pure hp hq hh ha) (Nat.pow_dvd_pow p hmin)⟩
    by_cases hmixed : ∃ j, Q j
    · obtain ⟨j, _, hQ⟩ := mixed_min hmixed
      by_cases hji : j < i
      · exact Or.inr ⟨i, j, hji, hi.2.1, pure_min, hQ⟩
      · refine Or.inl (principal hi.2.2 ?_)
        intro k hk
        rcases (proper_iff_two_chains hp hq).mp (hU.1 hk) with
          ⟨h, hh, ha, rfl⟩ | ⟨h, ha, rfl⟩
        · exact Nat.pow_dvd_pow p ((pure_min h hh ha).mp hk)
        · exact (pure_dvd_mixed_iff hp hq hpq).mpr
            ((Nat.le_of_not_gt hji).trans ((hQ h ha).mp hk))
    · refine Or.inl (principal hi.2.2 ?_)
      intro k hk
      rcases (proper_iff_two_chains hp hq).mp (hU.1 hk) with
        ⟨h, hh, ha, rfl⟩ | ⟨h, ha, rfl⟩
      · exact Nat.pow_dvd_pow p ((pure_min h hh ha).mp hk)
      · exact (hmixed ⟨h, ha, hk⟩).elim
  · by_cases hmixed : ∃ j, Q j
    · obtain ⟨j, hj, hQ⟩ := mixed_min hmixed
      refine Or.inl (principal hj.2 ?_)
      intro k hk
      rcases (proper_iff_two_chains hp hq).mp (hU.1 hk) with
        ⟨h, hh, ha, rfl⟩ | ⟨h, ha, rfl⟩
      · exact (hpure ⟨h, hh, ha, hk⟩).elim
      · exact (mixed_dvd_mixed_iff hp hq).mpr ((hQ h ha).mp hk)
    · have hn := Nat.mul_pos (pow_pos hp.pos a) hq.pos
      refine Or.inl ⟨p ^ a * q, hn, dvd_refl _, fun k hk => iff_of_false ?_ ?_⟩
      · intro h
        exact (not_le_of_gt hk.2.1) (Nat.le_of_dvd (Nat.zero_lt_one.trans hk.1) h)
      · intro hu
        rcases (proper_iff_two_chains hp hq).mp hk with
          ⟨h, hh, ha, rfl⟩ | ⟨h, ha, rfl⟩
        · exact hpure ⟨h, hh, ha, hu⟩
        · exact hmixed ⟨h, ha, hu⟩

private theorem realize_nonprincipal {p q a i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hji : j < i) (hia : i ≤ a) {U : Set ℕ}
    (hU : U ⊆ {k | Proper (p ^ a * q) k})
    (hPure : ∀ h, 0 < h → h ≤ a → (p ^ h ∈ U ↔ i ≤ h))
    (hMixed : ∀ h, h < a → (p ^ h * q ∈ U ↔ j ≤ h)) :
    ∃ π : Equiv.Perm (Fin (p ^ a * q)), RootProfile π = U := by
  obtain ⟨B, hB, hBM, hqB, hpB, ht, hstop⟩ := exists_cut hp hq hpq hji
  let n := p ^ a * q
  let M := p ^ i * q
  let s := p ^ (a - i)
  let x := s * (M - B)
  let y := s * (B - 1)
  change B < M at hBM
  have hn : 0 < n := Nat.mul_pos (pow_pos hp.pos a) hq.pos
  have hs : 0 < s := pow_pos hp.pos _
  have hlen : x + y + s = n := by
    have hsum : M - B + (B - 1) + 1 = M := by omega
    calc
      x + y + s = s * (M - B + (B - 1) + 1) := by
        change s * (M - B) + s * (B - 1) + s = _
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      _ = s * M := congrArg (s * ·) hsum
      _ = n := by
        change p ^ (a - i) * (p ^ i * q) = p ^ a * q
        rw [← mul_assoc, pow_split hia]
  have hpNotDvd : ¬ p ∣ B := by
    intro h
    have hzero := Nat.dvd_iff_mod_eq_zero.mp h
    have hone : B % p = 1 :=
      (show B % p = 1 % p from hpB).trans (Nat.mod_eq_of_lt hp.one_lt)
    omega
  have factor_part {k : ℕ} (hk : Proper n k) : x + y + s = (n / k) * k :=
    hlen.trans (Nat.div_mul_cancel hk.2.2).symm
  have pass_of_first {k : ℕ} (hk : Proper n k) (hx : n / k ∣ x) :
      (x ⌈/⌉ (n / k)) + (y ⌈/⌉ (n / k)) ≤ k := by
    have hsize : 0 < n / k := Nat.div_pos hk.2.1.le (Nat.zero_lt_one.trans hk.1)
    exact two_block_score_of_dvd hsize hx (factor_part hk)
  have score_at_scaled {k D : ℕ} (hk : Proper n k) (hD : 0 < D) (hsize : n / k = s * D) :
      (x ⌈/⌉ (n / k)) + (y ⌈/⌉ (n / k)) ≤ k ↔ D ∣ B ∨ D ∣ B - 1 := by
    rw [hsize]
    apply scaled_two_block_score hs hB.le hD
    change x + y + s = (s * D) * k
    rw [← hsize]
    exact factor_part hk
  let w := Shape.mk [x, y] s
  have hw : Shape.length w = n := by simpa [w, Shape.length] using hlen
  refine realize_shape hn U hU w hw ?_
  intro k hk
  have hcut : Shape.cutCount w (n / k) = (x ⌈/⌉ (n / k)) + (y ⌈/⌉ (n / k)) := by
    simp only [Shape.cutCount, w, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.ceilDiv_eq_add_pred_div]
  rw [hcut]
  rcases (proper_iff_two_chains hp hq).mp hk with
    ⟨h, hh, ha, rfl⟩ | ⟨h, ha, rfl⟩
  · rw [hPure h hh ha]
    have hpart : n / p ^ h = p ^ (a - h) * q := quotient_at_pure hp.pos ha
    by_cases hhi : h < i
    · let D := p ^ (i - h) * q
      have hD : 0 < D := Nat.mul_pos (pow_pos hp.pos _) hq.pos
      have hsize : n / p ^ h = s * D := by
        rw [hpart]
        change p ^ (a - h) * q = p ^ (a - i) * (p ^ (i - h) * q)
        rw [← mul_assoc, ← pow_add, show a - i + (i - h) = a - h by omega]
      rw [score_at_scaled hk hD hsize]
      refine iff_of_false ?_ (not_le_of_gt hhi)
      have hpD : p ∣ D := by
        have hpPow : p ∣ p ^ (i - h) := by
          simpa only [pow_one] using Nat.pow_dvd_pow p (show 1 ≤ i - h by omega)
        exact hpPow.trans (dvd_mul_right _ _)
      rintro (hdiv | hpred)
      · exact hpNotDvd (hpD.trans hdiv)
      · have hqD : q ∣ D := dvd_mul_left q _
        have hqOne := Nat.dvd_sub hqB (hqD.trans hpred)
        rw [show B - (B - 1) = 1 by omega] at hqOne
        exact hq.not_dvd_one hqOne
    · have hsh : p ^ (a - h) ∣ s := Nat.pow_dvd_pow p (by omega)
      have hqDiff : q ∣ M - B := Nat.dvd_sub (dvd_mul_left q _) hqB
      have hdiv : n / p ^ h ∣ x := by
        rw [hpart]
        exact mul_dvd_mul hsh hqDiff
      exact iff_of_true (pass_of_first hk hdiv) (Nat.le_of_not_gt hhi)
  · rw [hMixed h ha]
    have hpart : n / (p ^ h * q) = p ^ (a - h) := quotient_at_mixed hp.pos hq.pos ha.le
    by_cases hhi : h < i
    · let D := p ^ (i - h)
      have hD : 0 < D := pow_pos hp.pos _
      have hsize : n / (p ^ h * q) = s * D := by
        rw [hpart]
        change p ^ (a - h) = p ^ (a - i) * p ^ (i - h)
        rw [← pow_add, show a - i + (i - h) = a - h by omega]
      have hpD : p ∣ D := by
        simpa only [D, pow_one] using Nat.pow_dvd_pow p (show 1 ≤ i - h by omega)
      have hnoDiv : ¬ D ∣ B := fun hd => hpNotDvd (hpD.trans hd)
      rw [score_at_scaled hk hD hsize, or_iff_right hnoDiv]
      constructor
      · intro hd
        by_contra! hhj
        have hj : 0 < j := by omega
        have hstep : i - j + 1 ≤ i - h := by omega
        exact hstop hj ((Nat.pow_dvd_pow p hstep).trans hd)
      · intro hjh
        exact (Nat.pow_dvd_pow p (show i - h ≤ i - j by omega)).trans ht
    · have hsh : p ^ (a - h) ∣ s := Nat.pow_dvd_pow p (by omega)
      have hdiv : n / (p ^ h * q) ∣ x := by
        rw [hpart]
        exact hsh.trans (dvd_mul_right _ _)
      exact iff_of_true (pass_of_first hk hdiv) (by omega)

/-- Every proper-divisor upset at length p^a q is realized for distinct primes p and q. -/
theorem all_upsets_prime_pow_mul_prime {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) {U : Set ℕ}
    (hU : ProperDivisorUpset (p ^ a * q) U) :
    ∃ π : Equiv.Perm (Fin (p ^ a * q)), RootProfile π = U := by
  have hpow : 1 < p ^ a := by
    simpa only [pow_zero] using pow_lt_pow_right₀ hp.one_lt (show 0 < a from ha)
  have hn : 0 < p ^ a * q := Nat.mul_pos (Nat.zero_lt_one.trans hpow) hq.pos
  rcases upset_decomposition hp hq hpq hU with
    ⟨d, hd, hdn, hprincipal⟩ | ⟨i, j, hji, hia, hPure, hMixed⟩
  · exact realize_principal hn hd hdn U hU.1 hprincipal
  · exact realize_nonprincipal hp hq hpq hji hia hU.1 hPure hMixed

end D5.S3.Combinatorics.Permutation.IncreasingRoots.PrimePowerPrimeClassification
