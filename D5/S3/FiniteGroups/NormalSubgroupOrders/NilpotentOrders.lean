/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The arithmetic witness in the nilpotent-number criterion and the two-prime Sylow step. -/

import D5.S3.FiniteGroups.NormalSubgroupOrders.Sufficiency

namespace D5.S3.FiniteGroups.NormalSubgroupOrders

set_option autoImplicit false

/-- The negation of Pakianathan–Shankar's nilpotent factorization criterion. -/
def HasPrimeCongruence (n : ℕ) : Prop :=
  ∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ q ∣ n ∧ 0 < s ∧
    p ^ s ∣ n ∧ p ^ s ≡ 1 [MOD q]

/-- A single congruence with exponent at most the p-valuation gives the
decomposition using the minimal positive exponent and the complete q-part. -/
theorem prime_witness_of_congruence {n : ℕ} (hn : 0 < n)
    (h : HasPrimeCongruence n) : Nonempty (PrimeWitness n) := by
  obtain ⟨p, q, s, hp, hq, hpq, hqn, hs, hpn, hmod⟩ := h
  let : Fact q.Prime := ⟨hq⟩
  let f := orderOf (p : ZMod q)
  have hcast : (p : ZMod q) ^ s = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hd : f ∣ s := orderOf_dvd_of_pow_eq_one hcast
  have hf : 0 < f := by
    by_contra! he
    have he' : f = 0 := Nat.eq_zero_of_le_zero he
    rw [he', zero_dvd_iff] at hd
    exact hs.ne' hd
  let a := n.factorization p
  let n' := n / p ^ a
  let b := n.factorization q
  have hpn' : 0 < n' := Nat.ordCompl_pos p hn.ne'
  have hb : 0 < b := hq.factorization_pos_of_dvd hn.ne' hqn
  have hqfac : n'.factorization q = b := by
    change (n / p ^ n.factorization p).factorization q = _
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne hpq.symm]
  let m := n' / q ^ b
  have hm : 0 < m := by
    have he : m = n' / q ^ n'.factorization q := by rw [hqfac]
    rw [he]
    exact Nat.ordCompl_pos q hpn'.ne'
  have hmdiv : m ∣ n' := by
    have he : m = n' / q ^ n'.factorization q := by rw [hqfac]
    rw [he]
    exact Nat.ordCompl_dvd n' q
  have hqm : q.Coprime m := by
    have he : m = n' / q ^ n'.factorization q := by rw [hqfac]
    rw [he]
    exact Nat.coprime_ordCompl hq hpn'.ne'
  have hpm : p.Coprime m := (Nat.coprime_ordCompl hp hn.ne').coprime_dvd_right hmdiv
  have hle : f ≤ a := (Nat.le_of_dvd hs hd).trans ((hp.pow_dvd_iff_le_factorization hn.ne').mp hpn)
  let k := a / f
  let r := a % f
  have hr : r < f := Nat.mod_lt _ hf
  have hk : 0 < k := Nat.div_pos hle hf
  have ha : f * k + r = a := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div _ _
  have hprod : q ^ b * m = n' := by
    calc
      _ = q ^ n'.factorization q * (n' / q ^ n'.factorization q) := by rw [hqfac]
      _ = _ := Nat.ordProj_mul_ordCompl_eq_self n' q
  refine ⟨⟨p, q, k, f, r, b, m, hp, hq, hpq, rfl, hk, hb, hr, hm,
    (hpm.pow_left _).mul_left (hqm.pow_left _), ?_⟩⟩
  rw [ha, Nat.mul_assoc, hprod]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm


/-- The group-theoretic direction of the Pakianathan–Shankar criterion. -/
def PakianathanShankarBridge : Prop :=
  ∀ n : ℕ, 0 < n → DasAntecedent n → HasPrimeCongruence n

/-- Das sufficiency with precisely the group-theoretic direction of the
published criterion as an explicit premise. -/
theorem sufficiency_of_nilpotent_number_theorem (hbridge : PakianathanShankarBridge) :
    ∀ n : ℕ, 0 < n → DasAntecedent n → DasConclusion n :=
  sufficiency_of_prime_witness_bridge
    (fun n hn hnon => prime_witness_of_congruence hn (hbridge n hn hnon))

end D5.S3.FiniteGroups.NormalSubgroupOrders
