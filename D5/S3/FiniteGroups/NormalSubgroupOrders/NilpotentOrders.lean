/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Das sufficiency using the nilpotent-number criterion proved by finite-order induction. -/

import D5.S3.FiniteGroups.NormalSubgroupOrders.Sufficiency
import D5.S3.FiniteGroups.NormalSubgroupOrders.MinimalNonnilpotent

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

private theorem sylow_eq_bot {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (h : ¬ p ∣ Nat.card G) :
    (P : Subgroup G) = ⊥ := by
  apply (Subgroup.eq_bot_iff_card _).mpr
  rw [P.card_eq_multiplicity, (Nat.factorization_eq_zero_iff _ _).2 (Or.inr (Or.inl h)),
    pow_zero]

private theorem congruence_of_nonnormal_sylow {G : Type*} [Group G] [Finite G]
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (heq : Nat.card G = p ^ a * q ^ b) (P : Sylow p G)
    (hn : ¬ (P : Subgroup G).Normal) : HasPrimeCongruence (Nat.card G) := by
  let : Fact p.Prime := ⟨hp⟩
  have hidx : Nat.card (Sylow p G) ∣ Nat.card G :=
    P.card_dvd_index.trans (Subgroup.index_dvd_card (P : Subgroup G))
  have hdiv : Nat.card (Sylow p G) ∣ q ^ b := by
    apply (Nat.dvd_ordCompl_of_dvd_not_dvd hidx (not_dvd_card_sylow p G)).trans
    rw [heq, Nat.ordCompl_self_pow_mul _ _ hp,
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hp).2 (Or.inr ?_)]
    exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  obtain ⟨j, _, hcount⟩ := (Nat.dvd_prime_pow hq).mp hdiv
  have hj0 : 0 < j := by
    by_contra! h
    have hzero : j = 0 := by omega
    rw [hzero, pow_zero, P.card_eq_index_normalizer, Subgroup.index_eq_one] at hcount
    exact hn (Subgroup.normalizer_eq_top_iff.mp hcount)
  have hpdiv : p ∣ Nat.card G := by
    by_contra h
    apply hn
    rw [sylow_eq_bot P h]
    infer_instance
  exact ⟨q, p, j, hq, hp, hpq.symm, hpdiv, hj0, hcount ▸ hidx,
    hcount ▸ card_sylow_modEq_one p G⟩

/-- The two-prime step in the published nilpotent-number proof. -/
theorem prime_congruence_of_biprimary {G : Type*} [Group G] [Finite G]
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcard : Nat.card G = p ^ a * q ^ b) (hnil : ¬ Group.IsNilpotent G) :
    HasPrimeCongruence (Nat.card G) := by
  classical
  by_contra hno
  apply hnil
  apply (Group.isNilpotent_of_finite_tfae (G := G)).out 4 1 rfl rfl |>.mp
  intro l hl P
  by_cases hd : l ∣ Nat.card G
  · rw [hcard] at hd
    rcases hl.out.dvd_mul.mp hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hl.out hp).mp (hl.out.dvd_of_dvd_pow h)
      subst l
      by_contra hn
      exact hno (congruence_of_nonnormal_sylow hp hq hpq hcard P hn)
    · have he := (Nat.prime_dvd_prime_iff_eq hl.out hq).mp (hl.out.dvd_of_dvd_pow h)
      subst l
      by_contra hn
      exact hno (congruence_of_nonnormal_sylow hq hp hpq.symm
        (hcard.trans (Nat.mul_comm _ _)) P hn)
  · rw [sylow_eq_bot P hd]
    infer_instance

private theorem congruence_mono {a b : ℕ} (hab : a ∣ b) :
    HasPrimeCongruence a → HasPrimeCongruence b := by
  rintro ⟨p, q, s, hp, hq, hpq, hqn, hs, hpn, hmod⟩
  exact ⟨p, q, s, hp, hq, hpq, hqn.trans hab, hs, hpn.trans hab, hmod⟩

private theorem card_lt_of_ne_top {G : Type*} [Group G] [Finite G]
    (S : Subgroup G) (hS : S ≠ ⊤) : Nat.card S < Nat.card G :=
  (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hS)).trans_eq Subgroup.card_top

private theorem card_quotient_lt {G : Type*} [Group G] [Finite G]
    (S : Subgroup G) [S.Normal] (hS : S ≠ ⊥) : Nat.card (G ⧸ S) < Nat.card G := by
  have hcard := S.index_mul_card
  rw [S.index_eq_card] at hcard
  have hpos : 0 < Nat.card (G ⧸ S) := Nat.card_pos
  have hS' := (S.one_lt_card_iff_ne_bot).2 hS
  calc
    Nat.card (G ⧸ S) = Nat.card (G ⧸ S) * 1 := (Nat.mul_one _).symm
    _ < Nat.card (G ⧸ S) * Nat.card S := Nat.mul_lt_mul_of_pos_left hS' hpos
    _ = Nat.card G := hcard

private theorem nontrivial_normal_p_group {G : Type*} [Group G] [Finite G]
    (S : Subgroup G) [S.Normal] (hS : S ≠ ⊥) [Group.IsNilpotent S] :
    ∃ p : ℕ, p.Prime ∧ ∃ P : Subgroup G, P.Normal ∧ P ≠ ⊥ ∧ IsPGroup p P := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt ((S.one_lt_card_iff_ne_bot).2 hS))
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p S := Sylow.nonempty.some
  let : (P : Subgroup S).Characteristic := P.characteristic_of_normal inferInstance
  let T := (P : Subgroup S).map S.subtype
  refine ⟨p, hp, T, inferInstance, ?_, P.isPGroup'.map _⟩
  intro ht
  have he : (P : Subgroup S) = ⊥ := Subgroup.map_injective S.subtype_injective
    (ht.trans (Subgroup.map_bot _).symm)
  exact P.ne_bot_of_dvd_card hdvd he

private theorem biprimary_of_nilpotent_proper_sections {G : Type*} [Group G] [Finite G]
    (hnon : ¬ Group.IsNilpotent G)
    (hproper : ∀ S : Subgroup G, S < ⊤ → Group.IsNilpotent S)
    (hquot : ∀ (S : Subgroup G) [S.Normal], S ≠ ⊥ → Group.IsNilpotent (G ⧸ S)) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ a * q ^ b := by
  classical
  obtain ⟨S, hSn, hSb, hSt⟩ := exists_proper_normal_of_minimal_nonnilpotent hnon hproper
  let := hSn
  let := hproper S (lt_top_iff_ne_top.mpr hSt)
  obtain ⟨p, hp, P, hPn, hPb, hpP⟩ := nontrivial_normal_p_group S hSb
  let : Fact p.Prime := ⟨hp⟩
  let := hPn
  let := hquot P hPb
  let π := QuotientGroup.mk' P
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
  let Z : Sylow p (G ⧸ P) := Sylow.nonempty.some
  have hker : IsPGroup p π.ker := by
    change IsPGroup p (QuotientGroup.mk' P).ker
    rwa [QuotientGroup.ker_mk']
  let A : Sylow p G := Z.comapOfKerIsPGroup π hker
    (by rw [π.range_eq_top_of_surjective hπ]; exact le_top)
  have hA : (A : Subgroup G).Normal := (show (Z : Subgroup (G ⧸ P)).Normal from inferInstance).comap π
  have hAb : (A : Subgroup G) ≠ ⊥ := by
    intro he
    apply hPb
    apply bot_unique
    have hle : π.ker ≤ (A : Subgroup G) := Subgroup.ker_le_comap _ _
    change (QuotientGroup.mk' P).ker ≤ _ at hle
    rwa [QuotientGroup.ker_mk', he] at hle
  have exists_Q : ∃ (q : ℕ) (hq : Fact q.Prime) (Q : Sylow q G), ¬ (Q : Subgroup G).Normal := by
    by_contra! h
    exact hnon (((Group.isNilpotent_of_finite_tfae (G := G)).out 4 1 rfl rfl).mp h)
  obtain ⟨q, hq, Q, hQ⟩ := exists_Q
  let : Fact q.Prime := hq
  have hpq : p ≠ q := by
    intro h
    subst q
    let := A.unique_of_normal hA
    have hAQ : A = Q := Subsingleton.elim A Q
    exact hQ (hAQ ▸ hA)
  let A' : Subgroup G := A
  let : A'.Normal := hA
  let := hquot A' hAb
  let σ := QuotientGroup.mk' A'
  have hσ : Function.Surjective σ := QuotientGroup.mk'_surjective A'
  let Q' := Q.mapSurjective hσ
  let B := (Q' : Subgroup (G ⧸ A')).comap σ
  let : B.Normal := inferInstance
  have hQB : (Q : Subgroup G) ≤ B := Subgroup.le_comap_map
    (f := σ) (Q : Subgroup G)
  have hB : B = ⊤ := by
    by_contra hn
    let := hproper B (lt_top_iff_ne_top.mpr hn)
    let U : Sylow q B := (Q.isPGroup'.comap_of_injective B.subtype B.subtype_injective).toSylow
      (fun h => Q.not_dvd_index (by
        change q ∣ (Q : Subgroup G).relIndex B at h
        exact h.trans (Subgroup.relIndex_dvd_index_of_le hQB)))
    have hu : (U : Subgroup B).Characteristic := U.characteristic_of_normal inferInstance
    let := hu
    have hNormal : ((U : Subgroup B).map B.subtype).Normal := inferInstance
    change (((Q : Subgroup G).subgroupOf B).map B.subtype).Normal at hNormal
    rw [Subgroup.map_subgroupOf_eq_of_le hQB] at hNormal
    exact hQ hNormal
  have hQtop : (Q' : Subgroup (G ⧸ A')) = ⊤ :=
    (Subgroup.comap_injective hσ) (hB.trans (Subgroup.comap_top σ).symm)
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp A.isPGroup'
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp Q'.isPGroup'
  rw [hQtop, Subgroup.card_top] at hb
  refine ⟨p, q, a, b, hp, hq.out, hpq, ?_⟩
  have hcard := A'.index_mul_card
  rw [A'.index_eq_card, hb] at hcard
  exact hcard.symm.trans (by rw [ha, Nat.mul_comm])

/-- The group-theoretic direction of the Pakianathan–Shankar criterion. -/
def PakianathanShankarBridge : Prop :=
  ∀ n : ℕ, 0 < n → DasAntecedent n → HasPrimeCongruence n

/-- The necessary group-theoretic direction of Pakianathan–Shankar, proved
by minimal order, the proper normal subgroup argument, and Sylow counts. -/
theorem pakianathan_shankar_bridge : PakianathanShankarBridge := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro hn ⟨H, hH, hnon⟩
    classical
    by_contra hno
    let G := H.Carrier
    have hproper (S : Subgroup G) (hS : S < ⊤) : Group.IsNilpotent S := by
      by_contra h
      have hlt := (card_lt_of_ne_top S hS.ne).trans_eq hH
      have hc := ih (Nat.card S) hlt Nat.card_pos
        ⟨⟨S, inferInstance, inferInstance⟩, rfl, h⟩
      exact hno (congruence_mono (hH ▸ Subgroup.card_subgroup_dvd_card S) hc)
    have hquot (S : Subgroup G) [S.Normal] (hS : S ≠ ⊥) : Group.IsNilpotent (G ⧸ S) := by
      by_contra h
      have hlt := (card_quotient_lt S hS).trans_eq hH
      have hc := ih (Nat.card (G ⧸ S)) hlt Nat.card_pos
        ⟨⟨G ⧸ S, inferInstance, inferInstance⟩, rfl, h⟩
      have hd := S.index_dvd_card
      rw [S.index_eq_card, hH] at hd
      exact hno (congruence_mono hd hc)
    obtain ⟨p, q, a, b, hp, hq, hpq, hab⟩ :=
      biprimary_of_nilpotent_proper_sections hnon hproper hquot
    exact hno (hH ▸ prime_congruence_of_biprimary hp hq hpq hab hnon)

/-- Das Problem 7.1, sufficiency, for every positive integer. -/
theorem das_problem_7_1_sufficiency :
    ∀ n : ℕ, 0 < n → DasAntecedent n → DasConclusion n :=
  sufficiency_of_prime_witness_bridge
    (fun n hn hnon => prime_witness_of_congruence hn (pakianathan_shankar_bridge n hn hnon))

end D5.S3.FiniteGroups.NormalSubgroupOrders
