/- GID: D5/S3/Factorization/ArithmeticalCongruence/Minima
   generality: G
   mirror-B: D5/B/S3/Factorization/ArithmeticalCongruence/Minima
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Local linear and global bounded minima of ACM factorization lengths. -/

import D5.S3.Factorization.ArithmeticalCongruence.Lengths

/-! The two minimum lengths for a singular arithmetical congruence monoid. -/

set_option autoImplicit false

namespace D5.S3.Factorization.ArithmeticalCongruence.Minima

open Coordinates Lengths
open scoped BigOperators

variable {a b : ℕ}

theorem nonunit_pow {x n : ℕ} (hidem : a * a ≡ a [MOD b])
    (hx : Nonunit a b x) (hn : 0 < n) : Nonunit a b (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ]
    refine ⟨?_, (ih.2.mul hx.2).trans hidem⟩
    exact one_lt_mul'' ih.1 hx.1

private theorem pos_valuation {d p : ℕ} (hp : p ∈ d.primeFactors) :
    0 < d.factorization p := by
  apply Nat.pos_of_ne_zero
  rw [← Finsupp.mem_support_iff, Nat.support_factorization]
  exact hp

private theorem valuation_pow (x n p : ℕ) :
    (x ^ n).factorization p = n * x.factorization p := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  rfl

private theorem required_valuation_ge_length {y p : ℕ} {f : Multiset ℕ}
    (ha : 0 < a) (hb : 0 < b) (hidem : a * a ≡ a [MOD b])
    (hd : 1 < a.gcd b) (hp : p ∈ (a.gcd b).primeFactors)
    (hf : IsFactorization a b y f) :
    f.card ≤ y.factorization p := by
  rw [← valuation_sum hf, ← Multiset.toFinset_sum_count_eq f]
  apply Finset.sum_le_sum
  intro u hu
  have hu' := (nonunit_iff ha hb hidem hd).mp (hf.2 u (Multiset.mem_toFinset.mp hu)).1
  have hdu := (Nat.factorization_le_iff_dvd (by omega) hu'.1.ne').2 hu'.2.1 p
  have hpos := (pos_valuation hp).trans_le hdu
  simpa using Nat.mul_le_mul_left (f.count u) hpos

/-- In the local case the least possible greatest multiplicity is linear.
The upper bound on ordinary length also bounds this multiplicity. -/
theorem local_minima {x : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hidem : a * a ≡ a [MOD b])
    (hd : 1 < a.gcd b) (hx : Nonunit a b x)
    (hq : (a.gcd b).primeFactors.card = 1) :
    ∃ C E : ℕ, 0 < C ∧ 0 < E ∧ ∀ n : ℕ, 0 < n →
      n ≤ C * minMaxMultiplicity a b (x ^ n) ∧
      minMaxMultiplicity a b (x ^ n) ≤ minLength a b (x ^ n) ∧
      minLength a b (x ^ n) ≤ E * n := by
  classical
  let d := a.gcd b
  let c := b / d
  let r := x.primeFactors.card
  let L := Nat.totient c
  let W := x.primeFactorsList.length
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hq
  have hpd : p ∈ d.primeFactors := by simp [d, hp]
  obtain ⟨hL, hdx, _⟩ := supported_prime_period ha hb hidem hd hx
  have hpX : p ∈ x.primeFactors := hdx hpd
  have hE : 0 < x.factorization p := pos_valuation hpX
  have hx0 : x ≠ 0 := by have := hx.1; omega
  have hW : 0 < W := by
    apply List.length_pos_iff.mpr
    intro h
    have h' := (Nat.primeFactorsList_eq_nil x).mp h
    have := hx.1
    omega
  let B := (L + 1) * d.factorization p
  have hB : 0 < B := Nat.mul_pos (by omega) (pos_valuation hpd)
  let H := 2 * B * W
  let F := B * (H + 1) ^ (r - 1)
  have hF : 0 < F := Nat.mul_pos hB (pow_pos (by omega) _)
  refine ⟨2 * B * F, x.factorization p, by positivity, hE, ?_⟩
  intro n hn
  have hy := nonunit_pow hidem hx hn
  obtain ⟨f, hf, hm⟩ := min_max_multiplicity_attained (Or.inr hy)
  let light := f.toFinset.filter (fun u => u.primeFactorsList.length ≤ H)
  let heavy := f.toFinset.filter (fun u => H < u.primeFactorsList.length)
  let m := maxMultiplicity f
  have hcard : light.card ≤ F := by
    have h := card_supported_atoms_le ha hb hidem hd hx light H (by
      intro u hu
      obtain ⟨huf, hul⟩ := Finset.mem_filter.mp hu
      refine ⟨hf.2 u (Multiset.mem_toFinset.mp huf), ?_, hul⟩
      rw [← Nat.primeFactors_pow x hn.ne']
      exact Nat.primeFactors_mono (atom_dvd hf huf) (pow_ne_zero _ hx0))
    simpa [F, B, d, L, c, r, hp] using h
  have hlight : (∑ u ∈ light, f.count u) ≤ F * m := calc
    _ ≤ ∑ _ ∈ light, m := Finset.sum_le_sum fun u hu =>
      Finset.le_sup (f := f.count) (Finset.mem_filter.mp hu).1
    _ = light.card * m := by simp
    _ ≤ F * m := Nat.mul_le_mul_right _ hcard
  have hheavy : H * (∑ u ∈ heavy, f.count u) ≤ n * W := calc
    _ = ∑ u ∈ heavy, f.count u * H := by simp [Finset.mul_sum, mul_comm]
    _ ≤ ∑ u ∈ heavy, f.count u * u.primeFactorsList.length :=
      Finset.sum_le_sum fun u hu => Nat.mul_le_mul_left _ (Finset.mem_filter.mp hu).2.le
    _ ≤ ∑ u ∈ f.toFinset, f.count u * u.primeFactorsList.length :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n * W := (weight_sum hf).trans (weight_pow hx0 n)
  have hheavy' : 2 * B * (∑ u ∈ heavy, f.count u) ≤ n := by
    apply Nat.le_of_mul_le_mul_right (c := W) _ hW
    calc
      _ = H * (∑ u ∈ heavy, f.count u) := by dsimp [H]; ac_rfl
      _ ≤ n * W := hheavy
  have hval (u : ℕ) (hu : u ∈ f.toFinset) : u.factorization p ≤ B := by
    obtain ⟨q, hq, hqv⟩ := atom_bounded_coordinate ha hb hidem hd
      ⟨hL, Nat.ModEq.pow_totient (singular_split ha hb hidem).1⟩
      (hf.2 u (Multiset.mem_toFinset.mp hu))
    have hqp : q = p := by simpa [hp] using hq
    subst q
    exact hqv.le
  have hsum : (∑ u ∈ light, f.count u) + (∑ u ∈ heavy, f.count u) = f.card := by
    rw [← Multiset.toFinset_sum_count_eq f]
    simpa only [light, heavy, not_le] using
      (Finset.sum_filter_add_sum_filter_not f.toFinset
        (fun u => u.primeFactorsList.length ≤ H) f.count)
  have hlength : n ≤ B * f.card := calc
    n ≤ n * x.factorization p := by simpa using Nat.mul_le_mul_left n hE
    _ = ∑ u ∈ f.toFinset, f.count u * u.factorization p :=
      (valuation_pow x n p).symm.trans (valuation_sum hf p).symm
    _ ≤ ∑ u ∈ f.toFinset, f.count u * B :=
      Finset.sum_le_sum fun u hu => Nat.mul_le_mul_left _ (hval u hu)
    _ = B * f.card := by rw [← Finset.sum_mul, Multiset.toFinset_sum_count_eq, mul_comm]
  have hbound : n ≤ 2 * B * F * m := by
    have h₂ := Nat.mul_le_mul_left 2 hlength
    rw [← hsum] at h₂
    simp only [Nat.mul_add, ← Nat.mul_assoc] at h₂
    have hl : n ≤ (2 * B) * (∑ u ∈ light, f.count u) := by omega
    exact hl.trans (by simpa only [← mul_assoc] using Nat.mul_le_mul_left (2 * B) hlight)
  refine ⟨by simpa only [m, hm] using hbound,
    min_max_multiplicity_le_min_length (Or.inr hy), ?_⟩
  exact (min_length_le hf).trans (by
    have hl := required_valuation_ge_length ha hb hidem hd hpd hf
    rwa [valuation_pow, mul_comm] at hl)

private theorem amenable_atom
    (ha : 0 < a) (hb : 0 < b) (hidem : a * a ≡ a [MOD b])
    (hd : 1 < a.gcd b) {p q : ℕ} (hp : p ∈ (a.gcd b).primeFactors)
    (hq : q ∈ (a.gcd b).primeFactors) (hpq : p ≠ q) :
    ∃ u : ℕ, u.primeFactors ⊆ (a.gcd b).primeFactors ∧
      ∀ k : ℕ, Atom a b (u * p ^ (Nat.totient (b / a.gcd b) * k)) := by
  classical
  let d := a.gcd b
  let c := b / d
  let L := Nat.totient c
  have hd0 : d ≠ 0 := by omega
  have hL : 0 < L :=
    Nat.totient_pos.mpr (Nat.div_pos (Nat.gcd_le_right _ hb)
      (Nat.gcd_pos_of_pos_right _ hb))
  have hcop := (singular_split ha hb hidem).1
  have hm := nonunit_iff (n := d ^ L) ha hb hidem hd
  have hstart : Nonunit a b (d ^ L) :=
    hm.mpr ⟨pow_pos (Nat.pos_of_ne_zero hd0) _, dvd_pow_self _ hL.ne',
      Nat.ModEq.pow_totient hcop⟩
  let P (t : ℕ) := ∃ v : ℕ, Nonunit a b v ∧ v.primeFactors ⊆ d.primeFactors ∧
    v.factorization q = t
  have hex : ∃ t, P t := ⟨_, d ^ L, hstart, by rw [Nat.primeFactors_pow d hL.ne'], rfl⟩
  obtain ⟨u, hu, huS, hval⟩ := Nat.find_spec hex
  have hu0 : u ≠ 0 := by have := hu.1; omega
  have hvalpos := (pos_valuation hq).trans_le
    ((Nat.factorization_le_iff_dvd hd0 hu0).mpr
      ((nonunit_iff ha hb hidem hd).mp hu).2.1 q)
  refine ⟨u, huS, ?_⟩
  intro k
  have hpp := Nat.prime_of_mem_primeFactors hp
  let v := p ^ (L * k)
  have hv0 : v ≠ 0 := pow_ne_zero _ hpp.ne_zero
  have hvmod : v ≡ 1 [MOD c] := by
    dsimp [v]
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient
      (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))).pow k
  have hu' := (nonunit_iff ha hb hidem hd).mp hu
  have huv0 := mul_ne_zero hu0 hv0
  have hvS : v.primeFactors ⊆ d.primeFactors := by
    by_cases hk : L * k = 0
    · simp [v, hk]
    · rw [show v = p ^ (L * k) from rfl, Nat.primeFactors_pow p hk, hpp.primeFactors]
      exact Finset.singleton_subset_iff.mpr hp
  refine ⟨(nonunit_iff ha hb hidem hd).mpr
    ⟨Nat.pos_of_ne_zero huv0, hu'.2.1.trans (dvd_mul_right _ _),
      by simpa using hu'.2.2.mul hvmod⟩, ?_⟩
  rintro ⟨s, t, hs, ht, heq⟩
  have hs0 : s ≠ 0 := by have := hs.1; omega
  have ht0 : t ≠ 0 := by have := ht.1; omega
  have hsub : (u * v).primeFactors ⊆ d.primeFactors := by
    rw [Nat.primeFactors_mul hu0 hv0]
    exact Finset.union_subset huS hvS
  have hmin {z : ℕ} (hz : Nonunit a b z) (hzd : z ∣ u * v) :
      u.factorization q ≤ z.factorization q := by
    rw [hval]
    exact Nat.find_min' hex ⟨z, hz, (Nat.primeFactors_mono hzd huv0).trans hsub, rfl⟩
  have hsle := hmin hs (heq.symm ▸ dvd_mul_right s t)
  have htle := hmin ht (heq.symm ▸ dvd_mul_left t s)
  have hsum : (u * v).factorization q = s.factorization q + t.factorization q := by
    rw [heq, Nat.factorization_mul hs0 ht0, Finsupp.add_apply]
  rw [Nat.factorization_mul hu0 hv0, Finsupp.add_apply, show v.factorization q = 0 by
    simp [v, hpp.factorization_pow, hpq], add_zero] at hsum
  omega

/-- Global singular monoids admit a uniform bound on the least lengths of
all nonunits. A translating atom absorbs a multiple of a prime period. -/
theorem global_minima
    (ha : 0 < a) (hb : 0 < b) (hidem : a * a ≡ a [MOD b])
    (hd : 1 < a.gcd b) (hq : 2 ≤ (a.gcd b).primeFactors.card) :
    ∃ C : ℕ, 0 < C ∧ ∀ y : ℕ, Nonunit a b y →
      1 ≤ minMaxMultiplicity a b y ∧
      minMaxMultiplicity a b y ≤ minLength a b y ∧ minLength a b y ≤ C := by
  classical
  let d := a.gcd b
  let L := Nat.totient (b / d)
  have hL : 0 < L := Nat.totient_pos.mpr
    (Nat.div_pos (Nat.gcd_le_right _ hb) (Nat.gcd_pos_of_pos_right _ hb))
  have hd0 : d ≠ 0 := by omega
  obtain ⟨p, hp, q, hq', hpq⟩ := Finset.one_lt_card.mp (show 1 < d.primeFactors.card from hq)
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨u, huS, hu⟩ := amenable_atom ha hb hidem hd hp hq' hpq
  have hu' : Atom a b u := by simpa using hu 0
  have hu0 : u ≠ 0 := by have := hu'.1.1; omega
  let C := d * u + d.factorization p + L + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro y hy
  refine ⟨min_max_multiplicity_pos hy, min_max_multiplicity_le_min_length (Or.inr hy), ?_⟩
  have hy0 : y ≠ 0 := by have := hy.1; omega
  by_cases hfit : d * u ∣ y
  · obtain ⟨v, hv⟩ := hfit
    have hv0 : v ≠ 0 := fun h => hy0 (by simp [hv, h])
    let k := v.factorization p / L
    have hdiv : p ^ (L * k) ∣ v :=
      (hpp.pow_dvd_iff_le_factorization hv0).2
        (by simpa only [k, mul_comm] using Nat.div_mul_le_self (v.factorization p) L)
    obtain ⟨w, hw⟩ := hdiv
    have hw0 : w ≠ 0 := fun h => hv0 (by simp [hw, h])
    have hval := congrArg (fun z : ℕ => z.factorization p) hw
    rw [Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) hw0,
      Finsupp.add_apply, Nat.factorization_pow_self hpp] at hval
    have hwval : w.factorization p < L := by
      have hrem := Nat.mod_lt (v.factorization p) hL
      have he := Nat.mod_add_div (v.factorization p) L
      change v.factorization p % L + L * k = v.factorization p at he
      omega
    have hsplit : y = (u * p ^ (L * k)) * (d * w) := by
      rw [hv, hw]
      ac_rfl
    have hAtom := hu k
    have hco := nonunit_of_mul ha hb hidem hd hAtom.1 (hsplit ▸ hy) (dvd_mul_right d w)
    obtain ⟨f, hf⟩ := exists_factorization (Or.inr hco)
    have hfval := required_valuation_ge_length ha hb hidem hd hp hf
    rw [Nat.factorization_mul hd0 hw0, Finsupp.add_apply] at hfval
    have hf' : IsFactorization a b y ((u * p ^ (L * k)) ::ₘ f) := by
      refine ⟨by rw [Multiset.prod_cons, hf.1, ← hsplit], ?_⟩
      intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact hAtom
      · exact hf.2 z hz
    apply (min_length_le hf').trans
    simp only [ordinaryLength, Multiset.card_cons, C]
    omega
  · have hbad : ¬ (d * u).factorization ≤ y.factorization := by
      exact fun h => hfit ((Nat.factorization_le_iff_dvd (mul_ne_zero hd0 hu0) hy0).mp h)
    obtain ⟨j, hj⟩ := not_forall.mp hbad
    have hjlt : y.factorization j < (d * u).factorization j := Nat.lt_of_not_ge hj
    have hj' : j ∈ d.primeFactors := by
      have : j ∈ (d * u).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact (Nat.zero_le _ |>.trans_lt hjlt).ne'
      rw [Nat.primeFactors_mul hd0 hu0] at this
      exact (Finset.mem_union.mp this).elim id (fun h => huS h)
    obtain ⟨f, hf⟩ := exists_factorization (Or.inr hy)
    have hfval := required_valuation_ge_length ha hb hidem hd hj' hf
    have hlt := Nat.factorization_lt j (mul_ne_zero hd0 hu0)
    exact (min_length_le hf).trans (by dsimp [ordinaryLength, C]; omega)

end D5.S3.Factorization.ArithmeticalCongruence.Minima
