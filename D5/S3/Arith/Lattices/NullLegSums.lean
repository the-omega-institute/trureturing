/- GID: D5/S3/Arith/Lattices/NullLegSums
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/NullLegSums
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sums of integer null legs in Lorentzian signature. A vector of interval at least 2 with positive odd time component and every space component odd or zero pairs to at least 2 with every null leg, and no displacement of nonzero interval that pairs to at most 3 with it is such a sum. A displacement with positive pairing p with a null leg is such a sum if its interval is nonnegative and divisible by 2p; for p = 2 and an all-odd null leg the condition is also necessary. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace D5.S3.Arith.Lattices.NullLegSums

universe u

variable {ι : Type u}

/-- An integer displacement: a time component and space components indexed by `ι`. -/
abbrev Displacement (ι : Type u) := ℤ × (ι → ℤ)

variable [Fintype ι]

/-- The Lorentzian pairing, positive in the time direction. -/
def pair (v w : Displacement ι) : ℤ := v.1 * w.1 - ∑ i, v.2 i * w.2 i

/-- The squared proper time of a displacement. -/
def interval (v : Displacement ι) : ℤ := pair v v

/-- A nonzero displacement of interval `0` that points to the future. -/
def NullLeg (n : Displacement ι) : Prop := 0 < n.1 ∧ interval n = 0

/-- The displacement is the sum of a nonempty finite list of null legs. -/
def Laid (v : Displacement ι) : Prop :=
  ∃ l : List (Displacement ι), l ≠ [] ∧ (∀ n ∈ l, NullLeg n) ∧ l.sum = v

/-! ### The pairing -/

private theorem pair_comm (v w : Displacement ι) : pair v w = pair w v := by
  simp only [pair, mul_comm]

private theorem pair_add_left (v v' w : Displacement ι) :
    pair (v + v') w = pair v w + pair v' w := by
  simp only [pair, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private theorem pair_smul_left (a : ℤ) (v w : Displacement ι) :
    pair (a • v) w = a * pair v w := by
  simp only [pair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sub,
    Finset.mul_sum]

private theorem interval_add_smul (v w : Displacement ι) (a : ℤ) :
    interval (v + a • w) = interval v + 2 * a * pair v w + a ^ 2 * interval w := by
  have h : ∀ x, pair x (v + a • w) = pair x v + a * pair x w := fun x => by
    rw [pair_comm, pair_add_left, pair_smul_left, pair_comm v, pair_comm w]
  rw [interval, h, pair_add_left, pair_smul_left, pair_add_left, pair_smul_left, pair_comm w v,
    interval, interval]
  ring

private theorem interval_eq (v : Displacement ι) : interval v = v.1 ^ 2 - ∑ i, v.2 i ^ 2 := by
  simp only [interval, pair, sq]

/-! ### Odd support and interval at least two -/

/-- Cauchy–Schwarz gives a product of at least `1`; parity excludes the value `1`. -/
private theorem two_le_pair {c : Displacement ι} (hpos : 0 < c.1) (hc : 2 ≤ interval c)
    (htime : Odd c.1) (hspace : ∀ i, Odd (c.2 i) ∨ c.2 i = 0) {n : Displacement ι}
    (hn : NullLeg n) : 2 ≤ pair c n := by
  classical
  obtain ⟨hn0, hn⟩ := hn
  rw [interval_eq] at hc hn
  let m : ι → ℤ := fun i => if c.2 i = 0 then 0 else n.2 i
  have hsum : ∑ i, c.2 i * n.2 i = ∑ i, c.2 i * m i :=
    Finset.sum_congr rfl fun i _ => by by_cases h : c.2 i = 0 <;> simp [m, h]
  have hle : ∑ i, m i ^ 2 ≤ ∑ i, n.2 i ^ 2 :=
    Finset.sum_le_sum fun i _ => by by_cases h : c.2 i = 0 <;> simp [m, h, sq_nonneg]
  have heven : Even (∑ i, (m i ^ 2 - c.2 i * m i)) := Finset.even_sum _ fun i _ => by
    rcases hspace i with h | h
    · have : m i ^ 2 - c.2 i * m i = m i * (m i - c.2 i) := by ring
      rw [this, Int.even_mul, Int.even_sub]
      have := Int.not_even_iff_odd.mpr h
      tauto
    · simp [m, h]
  rw [Finset.sum_sub_distrib] at heven
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c.2 m
  have hc0 : 2 ≤ c.1 ^ 2 := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (c.2 i)
    linarith
  rw [pair, hsum]
  have hsc : ∑ i, c.2 i ^ 2 ≤ c.1 ^ 2 - 2 := by linarith
  replace hcs := hcs.trans
    (mul_le_mul_of_nonneg_right hsc (Finset.sum_nonneg fun i _ => sq_nonneg (m i)))
  generalize ∑ i, c.2 i * m i = σ at *
  generalize hs : ∑ i, m i ^ 2 = s at *
  have hs0 : 0 ≤ s := hs ▸ Finset.sum_nonneg fun i _ => sq_nonneg (m i)
  have hsn : s ≤ n.1 ^ 2 := by linarith
  have hlt : σ < c.1 * n.1 := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_pos hpos hn0).le ?_
    have h1 : (c.1 ^ 2 - 2) * s ≤ (c.1 ^ 2 - 2) * n.1 ^ 2 :=
      mul_le_mul_of_nonneg_left hsn (by linarith)
    have h2 : 0 < n.1 ^ 2 := by positivity
    rw [mul_pow]
    linarith
  by_contra hlt2
  have h1 : σ = c.1 * n.1 - 1 := by omega
  have hodd : s ≠ n.1 ^ 2 := by
    rintro rfl
    have h : n.1 ^ 2 - σ = n.1 * (n.1 - c.1) + 1 := by rw [h1]; ring
    rw [h, Int.even_add_one, Int.even_mul, Int.even_sub] at heven
    have := Int.not_even_iff_odd.mpr htime
    tauto
  have h2 : (c.1 ^ 2 - 2) * s ≤ (c.1 ^ 2 - 2) * (n.1 ^ 2 - 1) :=
    mul_le_mul_of_nonneg_left (by omega) (by linarith)
  have h3 : (c.1 - n.1) ^ 2 + n.1 ^ 2 ≤ 1 := by rw [h1] at hcs; nlinarith
  have h4 : n.1 = 1 := by nlinarith [sq_nonneg (c.1 - n.1)]
  have h5 : c.1 = 1 := by rw [h4] at h3; nlinarith [sq_nonneg (c.1 - 1)]
  norm_num [h5] at hc0

/-- Let `c` have positive odd time component and interval at least `2`, and let each of its
space components be odd or zero. Every null leg has pairing at least `2` with `c`, and no displacement
with pairing at most `3` and nonzero interval is a sum of null legs. -/
theorem not_laid_of_odd_support (c : Displacement ι) (hpos : 0 < c.1) (hc : 2 ≤ interval c)
    (htime : Odd c.1) (hspace : ∀ i, Odd (c.2 i) ∨ c.2 i = 0) :
    (∀ n, NullLeg n → 2 ≤ pair c n) ∧
      ∀ v, pair c v ≤ 3 → interval v ≠ 0 → ¬ Laid v := by
  have key : ∀ n, NullLeg n → 2 ≤ pair c n := fun _ => two_le_pair hpos hc htime hspace
  refine ⟨key, ?_⟩
  rintro v hv hq ⟨l, hl, hnull, rfl⟩
  have hnonneg : ∀ t : List (Displacement ι), (∀ n ∈ t, NullLeg n) → 0 ≤ pair t.sum c := by
    intro t ht
    induction t with
    | nil => simp [pair]
    | cons n t ih =>
      rw [List.sum_cons, pair_add_left, pair_comm n]
      have := key n (ht n List.mem_cons_self)
      have := ih fun x hx => ht x (List.mem_cons_of_mem _ hx)
      omega
  match l, hl, hnull with
  | [n], _, hnull => exact hq (by simpa using (hnull n List.mem_cons_self).2)
  | n :: n' :: t, _, hnull =>
    rw [pair_comm, List.sum_cons, List.sum_cons, pair_add_left, pair_add_left, pair_comm n,
      pair_comm n'] at hv
    have := key n (hnull n (by simp))
    have := key n' (hnull n' (by simp))
    have := hnonneg t fun x hx => hnull x (by simp [hx])
    omega

/-! ### Pairing with a null leg -/

private theorem even_pair_sub_interval {w : Displacement ι} (htime : Odd w.1)
    (hspace : ∀ i, Odd (w.2 i)) (v : Displacement ι) : Even (pair v w - interval v) := by
  have h : ∀ x y : ℤ, Odd y → Even (x * y - x * x) := fun x y hy => by
    rw [← mul_sub, Int.even_mul, Int.even_sub]
    have := Int.not_even_iff_odd.mpr hy
    tauto
  have hs : Even (∑ i, (v.2 i * w.2 i - v.2 i * v.2 i)) :=
    Finset.even_sum _ fun i _ => h _ _ (hspace i)
  have : pair v w - interval v =
      (v.1 * w.1 - v.1 * v.1) - ∑ i, (v.2 i * w.2 i - v.2 i * v.2 i) := by
    rw [Finset.sum_sub_distrib, interval, pair, pair]
    ring
  rw [this]
  exact (h _ _ htime).sub hs

private theorem sq_sum_le {v w : Displacement ι} (hv : interval v = 0) (hw : interval w = 0) :
    (∑ i, v.2 i * w.2 i) ^ 2 ≤ (v.1 * w.1) ^ 2 := by
  rw [interval_eq] at hv hw
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v.2 w.2
  rwa [← sub_eq_zero.mp hv, ← sub_eq_zero.mp hw, ← mul_pow] at this

private theorem pair_nonneg {n w : Displacement ι} (hn : NullLeg n) (hw : NullLeg w) :
    0 ≤ pair n w :=
  sub_nonneg.mpr (abs_le_of_sq_le_sq' (sq_sum_le hn.2 hw.2) (mul_pos hn.1 hw.1).le).2

/-- A null leg orthogonal to an odd null leg `w` is a positive integer multiple of `w`, as soon as
some displacement has pairing `2` with `w`. -/
private theorem eq_smul_of_pair_eq_zero {n v w : Displacement ι} (hn : NullLeg n) (hw : NullLeg w)
    (htime : Odd w.1) (hvw : pair v w = 2) (h0 : pair n w = 0) : ∃ a : ℤ, 0 ≤ a ∧ n = a • w := by
  obtain ⟨hn0, hnq⟩ := hn
  obtain ⟨hw0, hwq⟩ := hw
  rw [interval_eq] at hnq hwq
  have hsq : ∑ i, (w.1 * n.2 i - n.1 * w.2 i) ^ 2 = 0 := by
    have : ∑ i, (w.1 * n.2 i - n.1 * w.2 i) ^ 2 = w.1 ^ 2 * ∑ i, n.2 i ^ 2
        - 2 * (w.1 * n.1) * ∑ i, n.2 i * w.2 i + n.1 ^ 2 * ∑ i, w.2 i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    rw [pair] at h0
    linear_combination -w.1 ^ 2 * hnq - n.1 ^ 2 * hwq + 2 * (w.1 * n.1) * h0
  have hpar : ∀ i, w.1 * n.2 i = n.1 * w.2 i := fun i =>
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hsq i (Finset.mem_univ i)))
  have hvn : w.1 * pair v n = n.1 * 2 := by
    rw [← hvw, pair, pair, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by linear_combination v.2 i * hpar i
  obtain ⟨a, ha⟩ : Even (pair v n) := by
    have : Even (w.1 * pair v n) := hvn ▸ even_two.mul_left n.1
    exact (Int.even_mul.mp this).resolve_left (Int.not_even_iff_odd.mpr htime)
  have hna : n.1 = a * w.1 := by rw [ha] at hvn; linarith
  refine ⟨a, (pos_of_mul_pos_left (hna ▸ hn0) hw0.le).le, Prod.ext hna (funext fun i => ?_)⟩
  refine mul_left_cancel₀ hw0.ne' ((hpar i).trans ?_)
  rw [hna, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

/-- Let `w` be a null leg with positive pairing `p` with `v`. If the interval of `v` is nonnegative
and divisible by `2 * p`, then `v` is a sum of null legs. -/
theorem laid_of_two_mul_pair_dvd_interval (w v : Displacement ι) (hw : NullLeg w)
    (hvw : 0 < pair v w) (hq : 0 ≤ interval v) (hdvd : 2 * pair v w ∣ interval v) : Laid v := by
  obtain ⟨a, ha⟩ := hdvd
  have hdecomp : v = (v + (-a) • w) + a • w := by
    rw [neg_smul, neg_add_cancel_right]
  have hu : interval (v + (-a) • w) = 0 := by
    rw [interval_add_smul, hw.2, ha]
    ring
  have huw : 0 < pair (v + (-a) • w) w := by
    rwa [pair_add_left, pair_smul_left, ← interval, hw.2, mul_zero, add_zero]
  generalize v + (-a) • w = n at hdecomp hu huw
  have hn : NullLeg n := by
    refine ⟨?_, hu⟩
    by_contra hneg
    have h1 : 0 ≤ -(n.1 * w.1) := by nlinarith [hw.1]
    have h2 := (abs_le_of_sq_le_sq' ((sq_sum_le hu hw.2).trans_eq (neg_sq _).symm) h1).1
    rw [pair] at huw
    linarith
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ a from nonneg_of_mul_nonneg_right (ha ▸ hq) (by omega))
  refine ⟨n :: List.replicate k w, by simp, fun x hx => ?_, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hn
    · exact List.eq_of_mem_replicate hx ▸ hw
  · rw [List.sum_cons, List.sum_replicate, hdecomp, natCast_zsmul]

/-- Let `w` be a null leg with odd time component and odd space components, and let `v` have
pairing `2` with `w`. Then `v` is a sum of null legs exactly when its interval is nonnegative and
divisible by `4`. -/
theorem laid_iff_four_dvd_interval (w v : Displacement ι) (hw : NullLeg w) (htime : Odd w.1)
    (hspace : ∀ i, Odd (w.2 i)) (hvw : pair v w = 2) :
    Laid v ↔ 0 ≤ interval v ∧ 4 ∣ interval v := by
  constructor
  · rintro ⟨l, -, hnull, hl⟩
    have hpair : ∀ n, NullLeg n → 0 ≤ pair n w ∧ Even (pair n w) := fun n hn =>
      ⟨pair_nonneg hn hw, by simpa [hn.2] using even_pair_sub_interval htime hspace n⟩
    have key : ∀ t : List (Displacement ι), (∀ n ∈ t, NullLeg n) →
        (0 ≤ pair t.sum w ∧ Even (pair t.sum w)) ∧
        (pair t.sum w = 0 → ∃ a : ℤ, 0 ≤ a ∧ t.sum = a • w) ∧
        (pair t.sum w = 2 → ∃ n, NullLeg n ∧ pair n w = 2 ∧ ∃ a : ℤ, 0 ≤ a ∧
          t.sum = n + a • w) := by
      intro t ht
      induction t with
      | nil => simpa [pair] using ⟨0, le_rfl, (zero_smul ℤ w).symm⟩
      | cons n t ih =>
        have hn := ht n List.mem_cons_self
        obtain ⟨⟨h0, h2⟩, hzero, htwo⟩ := ih fun x hx => ht x (List.mem_cons_of_mem _ hx)
        obtain ⟨hn0, hn2⟩ := hpair n hn
        rw [List.sum_cons, pair_add_left]
        refine ⟨⟨by omega, hn2.add h2⟩, fun h => ?_, fun h => ?_⟩
        · obtain ⟨a, ha, hna⟩ := eq_smul_of_pair_eq_zero hn hw htime hvw (by omega)
          obtain ⟨b, hb, hsum⟩ := hzero (by omega)
          exact ⟨a + b, by omega, by rw [hsum, add_smul, ← hna]⟩
        · rcases hn2 with ⟨r, hr⟩
          rcases (by omega : pair n w = 0 ∨ pair n w = 2) with h' | h'
          · obtain ⟨a, ha, hna⟩ := eq_smul_of_pair_eq_zero hn hw htime hvw h'
            obtain ⟨m, hm, hmw, b, hb, hsum⟩ := htwo (by omega)
            exact ⟨m, hm, hmw, a + b, by omega, by rw [hsum, add_smul, ← hna, add_left_comm]⟩
          · obtain ⟨b, hb, hsum⟩ := hzero (by omega)
            exact ⟨n, hn, h', b, hb, by rw [hsum]⟩
    obtain ⟨n, hn, hnw, a, ha, hsum⟩ := (key l hnull).2.2 (hl ▸ hvw)
    have : interval v = 4 * a := by
      rw [← hl, hsum, interval_add_smul, hn.2, hnw, hw.2]
      ring
    exact ⟨by omega, a, this⟩
  · rintro ⟨hq, hdvd⟩
    exact laid_of_two_mul_pair_dvd_interval w v hw (by omega) hq (by rw [hvw]; exact hdvd)

/-- In every dimension `d ≥ 9` with `d ≡ 1 (mod 8)`, every positive integer congruent to `2`
modulo `4` is the interval of a future-pointing displacement that is not a sum of null legs. -/
theorem exists_not_laid_interval (d : ℕ) (hd : 9 ≤ d) (hmod : d % 8 = 1)
    (q : ℤ) (hq : 0 < q) (hq4 : q % 4 = 2) :
    ∃ v : Displacement (Fin d), 0 < v.1 ∧ interval v = q ∧ ¬ Laid v := by
  obtain ⟨m, rfl⟩ : ∃ m, d = 8 * m + 6 + 3 := ⟨d / 8 - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, q = 4 * k - 2 := ⟨(q + 2) / 4, by omega⟩
  let w : Displacement (Fin (8 * m + 6 + 3)) :=
    (2 * m + 3, Fin.cons (2 * m + 1) fun _ => 1)
  let v : Displacement (Fin (8 * m + 6 + 3)) :=
    (k * (2 * m + 3), Fin.cons (k * (2 * m + 1)) (Fin.cons (k - 1) (Fin.cons (k - 1) fun _ => k)))
  have hw : NullLeg w := by
    refine ⟨by simp only [w]; positivity, ?_⟩
    simp [interval, pair, w, Fin.sum_univ_succ]
    ring
  have hvw : pair v w = 2 := by
    simp [pair, v, w, Fin.sum_univ_succ]
    ring
  have hv : interval v = 4 * k - 2 := by
    simp [interval, pair, v, Fin.sum_univ_succ]
    ring
  refine ⟨v, mul_pos (by omega) (by positivity), hv, fun h => ?_⟩
  have h4 := ((laid_iff_four_dvd_interval w v hw ⟨m + 1, by simp only [w]; ring⟩
    (Fin.cases ⟨m, by simp [w]⟩ fun i => by simp [w]) hvw).mp h).2
  omega

end D5.S3.Arith.Lattices.NullLegSums
