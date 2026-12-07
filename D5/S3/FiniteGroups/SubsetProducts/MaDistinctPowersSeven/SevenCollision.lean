/- GID: D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/SevenCollision
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/SevenCollision
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Doubling paths and the large-order seven-coordinate collision bound. -/

/- admission_basis: escape-witness (GitHub #38571)
   Doubling components restrict the joint multiplier count. This gives weight
   at most 41, strictly below the threshold 42 in the arrangement theorem. -/

/- The §3.9 escape audit for the supporting theorems is unfinished.
   See https://github.com/the-omega-institute/trureturing/issues/41053. -/

import D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven.CollisionCounting

namespace D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven

open scoped BigOperators

private theorem block7_ratio_bound : ∀ a b : Fin 7, a ≠ b →
    ratioMultiplicity block7 (block7 a) (block7 b) ≤
      1 + (if sameRatio (block7 a) (block7 b) 2 1 then 2 else 0) +
        (if sameRatio (block7 a) (block7 b) 3 1 then 1 else 0) +
        (if sameRatio (block7 a) (block7 b) 3 2 then 1 else 0) := by decide

private def sevenTwo {m : ℕ} (hcop : m.Coprime 210) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime 2 (hcop.symm.of_dvd_left (by decide))

private def sevenThree {m : ℕ} (hcop : m.Coprime 210) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime 3 (hcop.symm.of_dvd_left (by decide))

@[local simp] private theorem coe_sevenTwo {m : ℕ} (hcop : m.Coprime 210) :
    (sevenTwo hcop : ZMod m) = 2 := by
  simp [sevenTwo]

@[local simp] private theorem coe_sevenThree {m : ℕ} (hcop : m.Coprime 210) :
    (sevenThree hcop : ZMod m) = 3 := by
  simp [sevenThree]

private theorem block7_cross_le : ∀ a c : Fin 7, block7 a * block7 c ≤ 49 :=
  by decide

private theorem block7_dvd_210_sq : ∀ a : Fin 7, block7 a ∣ 210 ^ 2 := by decide

private theorem weight_le_multiplierEdges7 {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210)
    (u : Fin 7 → (ZMod m)ˣ) :
    (∑ ij ∈ pairs 7, pairWeight (productTable block7 u) ij) ≤
      21 + 2 * (multiplierEdges u (sevenTwo hcop)).card +
        (multiplierEdges u (sevenThree hcop)).card +
        (multiplierEdges u (sevenThree hcop * (sevenTwo hcop)⁻¹)).card := by
  have hm' : 49 < m := lt_of_le_of_ne hm
    (fun he => (by decide : ¬ (49 : ℕ).Coprime 210) (he ▸ hcop))
  have hbound (a c : Fin 7) : block7 a * block7 c < m :=
    (block7_cross_le a c).trans_lt hm'
  let two := sevenTwo hcop
  let three := sevenThree hcop
  let edgesTwo := multiplierEdges u two
  let edgesThree := multiplierEdges u three
  let edgesThreeHalves := multiplierEdges u (three * two⁻¹)
  have hpair (ij : Fin 7 × Fin 7) (hij : ij ∈ pairs 7) :
      pairWeight (productTable block7 u) ij ≤
        1 + (if ij ∈ edgesTwo then 2 else 0) + (if ij ∈ edgesThree then 1 else 0) +
          (if ij ∈ edgesThreeHalves then 1 else 0) := by
    let collisions := Finset.univ.filter fun ab : Fin 7 × Fin 7 =>
      ab.1 ≠ ab.2 ∧ productTable block7 u ij.1 ab.1 = productTable block7 u ij.2 ab.2
    by_cases hnonempty : collisions.Nonempty
    · obtain ⟨ab, hab⟩ := hnonempty
      obtain ⟨hne, hcollision⟩ := (Finset.mem_filter.mp hab).2
      have hb : IsUnit (block7 ab.2 : ZMod m) := by
        simpa using (ZMod.unitOfCoprime (block7 ab.2)
          ((hcop.symm.pow_left 2).of_dvd_left (block7_dvd_210_sq ab.2))).isUnit
      have edge_of_ratio (r t : ℕ) (numerator denominator : (ZMod m)ˣ)
          (hr : (numerator : ZMod m) = r) (ht : (denominator : ZMod m) = t)
          (he : block7 ab.1 * t = r * block7 ab.2 ∨
            block7 ab.1 * r = t * block7 ab.2) :
          ij ∈ multiplierEdges u (numerator * denominator⁻¹) := by
        apply mem_multiplierEdges_of_collision block7 u hij hb hcollision
        rw [hr, ht]
        rcases he with he | he
        · exact Or.inl (by simpa only [Nat.cast_mul] using congrArg (fun k : ℕ => (k : ZMod m)) he)
        · exact Or.inr (by simpa only [Nat.cast_mul] using congrArg (fun k : ℕ => (k : ZMod m)) he)
      have hratio := block7_ratio_bound ab.1 ab.2 hne
      let a := block7 ab.1
      let b := block7 ab.2
      change ratioMultiplicity block7 a b ≤
        1 + (if decide (a * 1 = 2 * b ∨ a * 2 = 1 * b) then 2 else 0) +
          (if decide (a * 1 = 3 * b ∨ a * 3 = 1 * b) then 1 else 0) +
          (if decide (a * 2 = 3 * b ∨ a * 3 = 2 * b) then 1 else 0) at hratio
      simp only [decide_eq_true_eq] at hratio
      have htwo : (if a * 1 = 2 * b ∨ a * 2 = 1 * b then 2 else 0) ≤
          (if ij ∈ edgesTwo then 2 else 0) := by
        by_cases he : a * 1 = 2 * b ∨ a * 2 = 1 * b
        · rw [ite_eq_left he]
          have hmem : ij ∈ edgesTwo := by
            simpa [edgesTwo] using edge_of_ratio 2 1 two 1 (by simp [two, sevenTwo]) (by simp) he
          simp [hmem]
        · rw [ite_eq_right he]
          exact Nat.zero_le _
      have hthree : (if a * 1 = 3 * b ∨ a * 3 = 1 * b then 1 else 0) ≤
          (if ij ∈ edgesThree then 1 else 0) := by
        by_cases he : a * 1 = 3 * b ∨ a * 3 = 1 * b
        · rw [ite_eq_left he]
          have hmem : ij ∈ edgesThree := by
            simpa [edgesThree] using edge_of_ratio 3 1 three 1 (by simp [three, sevenThree]) (by simp) he
          simp [hmem]
        · rw [ite_eq_right he]
          exact Nat.zero_le _
      have hthreeHalves : (if a * 2 = 3 * b ∨ a * 3 = 2 * b then 1 else 0) ≤
          (if ij ∈ edgesThreeHalves then 1 else 0) := by
        by_cases he : a * 2 = 3 * b ∨ a * 3 = 2 * b
        · rw [ite_eq_left he]
          have hmem : ij ∈ edgesThreeHalves :=
            edge_of_ratio 3 2 three two (by simp [three, sevenThree]) (by simp [two, sevenTwo]) he
          simp [hmem]
        · rw [ite_eq_right he]
          exact Nat.zero_le _
      exact (pairWeight_le_ratioMultiplicity block7 u hbound ij ab hcollision).trans
        (hratio.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left htwo 1) hthree) hthreeHalves))
    · change collisions.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty, Finset.card_empty]
      exact Nat.zero_le _
  have htwo (ij : Fin 7 × Fin 7) :
      (if ij ∈ edgesTwo then 2 else 0) = 2 * (if ij ∈ edgesTwo then 1 else 0) := by
    split <;> simp_all
  calc
    _ ≤ ∑ ij ∈ pairs 7,
        (1 + (if ij ∈ edgesTwo then 2 else 0) + (if ij ∈ edgesThree then 1 else 0) +
          (if ij ∈ edgesThreeHalves then 1 else 0)) := Finset.sum_le_sum hpair
    _ = _ := by
      simp only [htwo, Finset.sum_add_distrib, ← Finset.mul_sum, edgesTwo, edgesThree,
        edgesThreeHalves, sum_multiplierEdges_indicator, two, three]
      rw [Finset.sum_const_nat (fun _ _ => rfl)]
      exact rfl

private def edgeSources {G : Type*} [Group G] [DecidableEq G] (s : Finset G) (v : G) : Finset G :=
  s.filter fun x => v * x ∈ s

private theorem card_multiplierEdges_le_sources {G : Type*} [Group G] [DecidableEq G] {n : ℕ}
    (u : Fin n → G) (hu : Function.Injective u) (v : G) :
    (multiplierEdges u v).card ≤ (edgeSources (Finset.univ.image u) v).card := by
  let src (ij : Fin n × Fin n) := if v * u ij.1 = u ij.2 then u ij.1 else u ij.2
  have mem (ij) (hij : ij ∈ multiplierEdges u v) :
      ij.1 < ij.2 ∧ (v * u ij.1 = u ij.2 ∨ v * u ij.2 = u ij.1) := by
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2, (Finset.mem_filter.mp hij).2⟩
  apply Finset.card_le_card_of_injOn src
  · rintro ij hij
    obtain ⟨_, hd⟩ := mem ij hij
    by_cases h : v * u ij.1 = u ij.2
    · simp [src, h, edgeSources]
    · have h' := hd.resolve_left h
      simp [src, h, h', edgeSources]
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    obtain ⟨hij', hd⟩ := mem (i,j) hij
    obtain ⟨hkl', hd'⟩ := mem (k,l) hkl
    simp only at hij' hkl' hd hd'
    change (if v * u i = u j then u i else u j) =
      (if v * u k = u l then u k else u l) at he
    split at he <;> split at he
    · rename_i h₁ h₂
      exact Prod.ext (hu he) (hu (h₁.symm.trans (by rw [he, h₂])))
    · rename_i h₁ h₂
      have h₃ := hd'.resolve_left h₂
      have hik : i = l := hu he
      have hjk : j = k := hu (h₁.symm.trans (by rw [he, h₃]))
      omega
    · rename_i h₁ h₂
      have h₃ := hd.resolve_left h₁
      have hjk : j = k := hu he
      have hil : i = l := hu (h₃.symm.trans (by rw [he, h₂]))
      omega
    · rename_i h₁ h₂
      have h₃ := hd.resolve_left h₁
      have h₄ := hd'.resolve_left h₂
      exact Prod.ext (hu (h₃.symm.trans (by rw [he, h₄]))) (hu he)

private theorem pow_eq_of_saturated_sources {G : Type*} [CommGroup G] [DecidableEq G]
    (s : Finset G) (v : G) (h : (edgeSources s v).card = s.card) :
    v ^ s.card = 1 := by
  have hfilter : edgeSources s v = s :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
  have hclosed : ∀ x ∈ s, v * x ∈ s := by
    intro x hx
    exact (Finset.mem_filter.mp (show x ∈ edgeSources s v from by simpa only [hfilter] using hx)).2
  have himage : s.image (v * ·) = s := by
    apply Finset.eq_of_subset_of_card_le
    · rintro _ hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact hclosed x hx
    · rw [Finset.card_image_of_injective _ (mul_right_injective v)]
  have hp : (∏ x ∈ s, v * x) = ∏ x ∈ s, x := by
    calc
      _ = ∏ z ∈ s.image (v * ·), z :=
        (Finset.prod_image (f := id) (fun _ _ _ _ he => mul_left_cancel he)).symm
      _ = _ := by rw [himage]
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hp
  exact mul_right_cancel (hp.trans (one_mul _).symm)

private theorem seventhPowers_eq_of_saturated_sources {G : Type*} [CommGroup G] [DecidableEq G]
    (s : Finset G) (v : G) (hs : s.card = 7) (hv : v ≠ 1)
    (h : (edgeSources s v).card = 7) :
    ∀ x ∈ s, ∀ y ∈ s, x ^ 7 = y ^ 7 := by
  have hpow : v ^ 7 = 1 := hs ▸ pow_eq_of_saturated_sources s v (h.trans hs.symm)
  have hord : orderOf v = 7 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one hpow) with he | he
    · exact (hv (orderOf_eq_one_iff.mp he)).elim
    · exact he
  have hfilter : edgeSources s v = s :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (h.trans hs.symm).ge
  intro x hx y hy
  let f (i : Fin 7) := v ^ (i : ℕ) * x
  have hf : Function.Injective f := by
    intro i j he
    have hm := (pow_eq_pow_iff_modEq.mp (mul_right_cancel he : v ^ (i : ℕ) = v ^ (j : ℕ)))
    rw [hord] at hm
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hm)
  have hmem (i : ℕ) : v ^ i * x ∈ s := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (Finset.mem_filter.mp (show v ^ i * x ∈ edgeSources s v from by simpa only [hfilter] using ih)).2
  have horbit : Finset.univ.image f = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hmem i
    · simp [Finset.card_image_of_injective _ hf, hs]
  rw [← horbit] at hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  simp [f, mul_pow, pow_right_comm v (i : ℕ) 7, hpow]

private theorem mul_pow_eq_one_of_seventhPowers_eq {G : Type*} [CommGroup G] {v x y : G}
    (he : v * x = y) (hp : x ^ 7 = y ^ 7) : v ^ 7 = 1 := by
  rw [← he, mul_pow] at hp
  exact mul_right_cancel (hp.symm.trans (one_mul _).symm)

/-- Reduce a residue equality to a positive integer divisibility bound. -/
private theorem dvd_natAbs_sub_of_cast_eq {m : ℕ} {a b : ℤ} (h : (a : ZMod m) = b) :
    m ∣ (b - a).natAbs :=
  Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub a b m).mp h)

private theorem sevenTwo_pow_seven_modulus {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210)
    (h : sevenTwo hcop ^ 7 = 1) : m = 127 := by
  have he := congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) h
  have hd : m ∣ 127 := by
    have he' : ((128 : ℤ) : ZMod m) = ((1 : ℤ) : ZMod m) := by
      push_cast
      simpa only [Units.val_pow_eq_pow_val, coe_sevenTwo, Units.val_one, show (128 : ZMod m) = 2^7 by ring] using he
    exact dvd_natAbs_sub_of_cast_eq he'
  exact ((Nat.dvd_prime (by decide : Nat.Prime 127)).mp hd).resolve_left (by omega)

private theorem sevenTwo_three_pow_seven_incompatible {m : ℕ} (hm : 49 ≤ m)
    (hcop : m.Coprime 210) (h₂ : sevenTwo hcop ^ 7 = 1) :
    sevenThree hcop ^ 7 ≠ 1 := by
  have he := sevenTwo_pow_seven_modulus hm hcop h₂
  subst m
  intro h₃
  have hcast := congrArg (fun z : (ZMod 127)ˣ => (z : ZMod 127)) h₃
  exact (by decide : (3 : ZMod 127) ^ 7 ≠ 1)
    (by simpa only [Units.val_pow_eq_pow_val, coe_sevenThree, Units.val_one] using hcast)

private theorem sevenThree_ne_one {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210) :
    sevenThree hcop ≠ 1 := by
  intro h
  have he : ((3 : ℤ) : ZMod m) = ((1 : ℤ) : ZMod m) := by
    simpa using congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) h
  have hd : m ∣ 2 := dvd_natAbs_sub_of_cast_eq he
  exact (by omega : ¬m ≤ 2) (Nat.le_of_dvd (by decide) hd)

private theorem sevenThreeHalves_ne_one {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210) :
    sevenThree hcop * (sevenTwo hcop)⁻¹ ≠ 1 := by
  intro h
  have h' : sevenThree hcop = sevenTwo hcop := by
    simpa [mul_assoc] using congrArg (· * sevenTwo hcop) h
  have he : ((3 : ℤ) : ZMod m) = ((2 : ℤ) : ZMod m) := by
    simpa using congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) h'
  have hd : m ∣ 1 := dvd_natAbs_sub_of_cast_eq he
  exact (by omega : ¬m ≤ 1) (Nat.le_of_dvd (by decide) hd)

private theorem sevenTwo_no_short_period {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210)
    (d : ℕ) (hd : 0 < d) (hd' : d ≤ 6) : sevenTwo hcop ^ d ≠ 1 := by
  intro he
  have hcast : (((2 ^ d : ℤ) : ZMod m)) = ((1 : ℤ) : ZMod m) := by
    simpa using congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) he
  have hdiv := dvd_natAbs_sub_of_cast_eq hcast
  have hbound (n : ℕ) (hn : 0 < n) (hn' : n < 49) (h : m ∣ n) : False := by
    have := Nat.le_of_dvd hn h
    omega
  interval_cases d <;> norm_num at hdiv
  · omega
  · exact hbound 3 (by decide) (by decide) hdiv
  · exact hbound 7 (by decide) (by decide) hdiv
  · exact hbound 15 (by decide) (by decide) hdiv
  · exact hbound 31 (by decide) (by decide) hdiv
  · exact hbound 9 (by decide) (by decide)
      ((hcop.of_dvd_right (by decide : 7 ∣ 210)).dvd_mul_right.mp hdiv)

private theorem no_short_extra_ratio {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210)
    {v : (ZMod m)ˣ} (hv : v = sevenThree hcop ∨ v = sevenThree hcop * (sevenTwo hcop)⁻¹)
    {d : ℕ} (hd : d ≤ 4) :
    v ≠ sevenTwo hcop ^ d ∧ v * sevenTwo hcop ^ d ≠ 1 := by
  let two := sevenTwo hcop
  let three := sevenThree hcop
  have forbid {a b : ℤ} (ha : 0 < (b-a).natAbs) (hb : (b-a).natAbs < 49) :
      (a : ZMod m) ≠ b := by
    intro he
    have := Nat.le_of_dvd ha (dvd_natAbs_sub_of_cast_eq he)
    omega
  rcases hv with rfl | rfl
  · constructor
    · intro he
      have hcast : ((3 : ℤ) : ZMod m) = ((2 ^ d : ℤ) : ZMod m) := by
        simpa using congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) he
      exact forbid (by interval_cases d <;> decide) (by interval_cases d <;> decide) hcast
    · intro he
      have hcast : ((3 * 2 ^ d : ℤ) : ZMod m) = ((1 : ℤ) : ZMod m) := by
        simpa using congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) he
      exact forbid (by interval_cases d <;> decide) (by interval_cases d <;> decide) hcast
  · constructor
    · intro he
      have he' : three = two ^ (d + 1) := by
        simpa [two, three, pow_succ, mul_assoc] using congrArg (· * two) he
      have hcast : ((3 : ℤ) : ZMod m) = ((2 ^ (d + 1) : ℤ) : ZMod m) := by
        simpa [two, three] using congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) he'
      exact forbid (by interval_cases d <;> decide) (by interval_cases d <;> decide) hcast
    · intro he
      have he' : three * two ^ d = two := by
        have hh := congrArg (· * two) he
        simpa [two, three, mul_assoc, mul_left_comm, mul_comm] using hh
      have hcast : ((3 * 2 ^ d : ℤ) : ZMod m) = ((2 : ℤ) : ZMod m) := by
        simpa [two, three] using congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) he'
      exact forbid (by interval_cases d <;> decide) (by interval_cases d <;> decide) hcast

private theorem no_short_squared_threeHalves {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210)
    {d : ℕ} (hd : d ≤ 3) :
    (sevenThree hcop * (sevenTwo hcop)⁻¹)^2 ≠ sevenTwo hcop ^ d ∧
      (sevenThree hcop * (sevenTwo hcop)⁻¹)^2 * sevenTwo hcop ^ d ≠ 1 := by
  let two := sevenTwo hcop
  let three := sevenThree hcop
  have forbid {a b : ℤ} (ha : 0 < (b-a).natAbs) (hb : (b-a).natAbs < 49) :
      (a : ZMod m) ≠ b := by
    intro he
    have := Nat.le_of_dvd ha (dvd_natAbs_sub_of_cast_eq he)
    omega
  constructor
  · intro he
    have he' : three ^ 2 = two ^ 2 * two ^ d := by
      have h := congrArg (· * two ^ 2) he
      change (three * two⁻¹)^2 * two^2 = two^d * two^2 at h
      rw [mul_pow, inv_pow, mul_assoc, inv_mul_cancel, mul_one] at h
      exact h.trans (mul_comm _ _)
    have hcast : ((4 * 2 ^ d : ℤ) : ZMod m) = ((9 : ℤ) : ZMod m) := by
      have h := congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) he'.symm
      simpa [two, three, show (2 : ZMod m)^2 = 4 by ring,
        show (3 : ZMod m)^2 = 9 by ring] using h
    exact forbid (by interval_cases d <;> decide) (by interval_cases d <;> decide) hcast
  · intro he
    have he' : three ^ 2 * two ^ d = two ^ 2 := by
      have h := congrArg (· * two ^ 2) he
      change (three * two⁻¹)^2 * two^d * two^2 = 1 * two^2 at h
      rw [mul_pow, inv_pow] at h
      calc
        three^2 * two^d = (three^2 * two^d) * ((two^2)⁻¹ * two^2) := by simp
        _ = (three^2 * (two^2)⁻¹) * two^d * two^2 := by ac_rfl
        _ = two^2 := h.trans (one_mul _)
    have hcast : ((9 * 2 ^ d : ℤ) : ZMod m) = ((4 : ℤ) : ZMod m) := by
      have h := congrArg (fun z : (ZMod m)ˣ => (z : ZMod m)) he'
      simpa [two, three, show (2 : ZMod m)^2 = 4 by ring,
        show (3 : ZMod m)^2 = 9 by ring] using h
    by_cases heq : d = 3
    · subst d
      have hdiv : m ∣ 68 := dvd_natAbs_sub_of_cast_eq hcast
      have hsmall : m ∣ 17 :=
        ((hcop.of_dvd_right (by decide : 2 ∣ 210)).pow_right 2).dvd_mul_right.mp hdiv
      have := Nat.le_of_dvd (by decide : 0 < 17) hsmall
      omega
    · have hd' : d ≤ 2 := by omega
      exact forbid (by interval_cases d <;> decide) (by interval_cases d <;> decide) hcast

private theorem sevenTwo_ne_one {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210) :
    sevenTwo hcop ≠ 1 := by
  simpa using sevenTwo_no_short_period hm hcop 1 (by decide) (by decide)

private theorem source_empty_of_saturated_doubling {m : ℕ} (hm : 49 ≤ m)
    (hcop : m.Coprime 210) (s : Finset (ZMod m)ˣ) (hs : s.card = 7)
    (h : (edgeSources s (sevenTwo hcop)).card = 7)
    {v : (ZMod m)ˣ} (hv : v = sevenThree hcop ∨ v = sevenThree hcop * (sevenTwo hcop)⁻¹) :
    (edgeSources s v).card = 0 := by
  have h₂ : sevenTwo hcop ^ 7 = 1 := hs ▸
    pow_eq_of_saturated_sources s (sevenTwo hcop) (h.trans hs.symm)
  have hp := seventhPowers_eq_of_saturated_sources s _ hs (sevenTwo_ne_one hm hcop) h
  apply Finset.card_eq_zero.mpr
  ext x
  simp only [edgeSources, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hx'⟩
  have hv₇ := mul_pow_eq_one_of_seventhPowers_eq rfl (hp x hx _ hx')
  apply sevenTwo_three_pow_seven_incompatible hm hcop h₂
  rcases hv with rfl | rfl
  · exact hv₇
  · rwa [mul_pow, inv_pow, h₂, inv_one, mul_one] at hv₇

private theorem source_lt_seven_of_doubling {m : ℕ} (hm : 49 ≤ m)
    (hcop : m.Coprime 210) (s : Finset (ZMod m)ˣ) (hs : s.card = 7)
    (h₂ : (edgeSources s (sevenTwo hcop)).Nonempty)
    {v : (ZMod m)ˣ} (hv : v = sevenThree hcop ∨ v = sevenThree hcop * (sevenTwo hcop)⁻¹) :
    (edgeSources s v).card ≤ 6 := by
  have hv₀ : v ≠ 1 := hv.elim (· ▸ sevenThree_ne_one hm hcop) (· ▸ sevenThreeHalves_ne_one hm hcop)
  have hle : (edgeSources s v).card ≤ 7 := hs ▸ Finset.card_filter_le _ _
  by_contra! hc
  have hc' : (edgeSources s v).card = 7 := by omega
  have hp := seventhPowers_eq_of_saturated_sources s v hs hv₀ hc'
  obtain ⟨x, hx⟩ := h₂
  obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
  have htwo := mul_pow_eq_one_of_seventhPowers_eq rfl (hp x hx _ hx')
  have hv₇ : v ^ 7 = 1 := hs ▸ pow_eq_of_saturated_sources s v (hc'.trans hs.symm)
  apply sevenTwo_three_pow_seven_incompatible hm hcop htwo
  rcases hv with rfl | rfl
  · exact hv₇
  · rwa [mul_pow, inv_pow, htwo, inv_one, mul_one] at hv₇

private theorem joint_multiplierEdges_le_of_small_doubling {m : ℕ} (hm : 49 ≤ m)
    (hcop : m.Coprime 210) (u : Fin 7 → (ZMod m)ˣ) (hu : Function.Injective u)
    (h₂ : (multiplierEdges u (sevenTwo hcop)).card ≤ 4) :
    2 * (multiplierEdges u (sevenTwo hcop)).card +
        (multiplierEdges u (sevenThree hcop)).card +
        (multiplierEdges u (sevenThree hcop * (sevenTwo hcop)⁻¹)).card ≤ 20 := by
  by_cases h : (multiplierEdges u (sevenTwo hcop)).card ≤ 3
  · have h₃ := card_multiplierEdges_le u hu (sevenThree hcop)
    have h₃₂ := card_multiplierEdges_le u hu (sevenThree hcop * (sevenTwo hcop)⁻¹)
    omega
  · let s := Finset.univ.image u
    have hs : s.card = 7 := by simp [s, Finset.card_image_of_injective _ hu]
    have he : (edgeSources s (sevenTwo hcop)).Nonempty :=
      Finset.card_pos.mp (by
        have hh : (multiplierEdges u (sevenTwo hcop)).card ≤ (edgeSources s (sevenTwo hcop)).card :=
          card_multiplierEdges_le_sources u hu (sevenTwo hcop)
        omega)
    have h₃ := (card_multiplierEdges_le_sources u hu (sevenThree hcop)).trans
      (source_lt_seven_of_doubling hm hcop s hs he (Or.inl rfl))
    have h₃₂ := (card_multiplierEdges_le_sources u hu (sevenThree hcop * (sevenTwo hcop)⁻¹)).trans
      (source_lt_seven_of_doubling hm hcop s hs he (Or.inr rfl))
    omega

section Group
variable {G : Type*} [CommGroup G] [DecidableEq G]

private def doublingStarts (s : Finset G) (v : G) : Finset G :=
  s.filter fun x => v⁻¹ * x ∉ s

private def powerSegment (v x : G) (n : ℕ) : Finset G :=
  (Finset.range n).image fun i => v ^ i * x

private theorem card_starts_add_sources (s : Finset G) (v : G) :
    (doublingStarts s v).card + (edgeSources s v).card = s.card := by
  have himage : (edgeSources s v).image (v * ·) = s.filter (fun x => v⁻¹ * x ∈ s) := by
    ext x
    simp only [Finset.mem_image, edgeSources, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hxy⟩, rfl⟩
      exact ⟨hxy, by simpa [mul_assoc] using hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨v⁻¹ * x, ⟨hy, by simpa [mul_assoc] using hx⟩, by simp⟩
  rw [← Finset.card_image_of_injective (edgeSources s v) (mul_right_injective v), himage]
  simpa only [doublingStarts, add_comm] using
    Finset.card_filter_add_card_filter_not (s := s) (p := fun x => v⁻¹ * x ∈ s)

omit [DecidableEq G] in
private theorem pow_mul_inj_of_short {v : G}
    (hv : ∀ d : ℕ, 0 < d → d ≤ 6 → v ^ d ≠ 1)
    {x : G} {i j : ℕ} (hi : i < 7) (hj : j < 7)
    (h : v ^ i * x = v ^ j * x) : i = j := by
  have he := mul_right_cancel h
  rcases lt_trichotomy i j with hlt | hEq | hgt
  · have hp : v ^ j = v ^ (j - i) * v ^ i := by rw [← pow_add]; congr 1; omega
    rw [hp, ← one_mul (v ^ i)] at he
    simp only [one_mul] at he
    exact (hv (j - i) (by omega) (by omega)
      (mul_right_cancel (he.symm.trans (one_mul _).symm))).elim
  · exact hEq
  · have hp : v ^ i = v ^ (i - j) * v ^ j := by rw [← pow_add]; congr 1; omega
    rw [hp] at he
    exact (hv (i - j) (by omega) (by omega)
      (mul_right_cancel (he.trans (one_mul _).symm))).elim

private theorem card_powerSegment {v x : G} {n : ℕ} (hn : n ≤ 7)
    (hv : ∀ d : ℕ, 0 < d → d ≤ 6 → v ^ d ≠ 1) :
    (powerSegment v x n).card = n := by
  rw [powerSegment, Finset.card_image_of_injOn]
  · exact Finset.card_range n
  · intro i hi j hj eq
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact pow_mul_inj_of_short hv (by omega) (by omega) eq

private theorem exists_power_exit {s : Finset G} {v : G} (hs : s.card = 7)
    (hv : ∀ d : ℕ, 0 < d → d ≤ 6 → v ^ d ≠ 1)
    (hopen : ∃ y ∈ s, v * y ∉ s) (x : G) :
    ∃ i : ℕ, i ≤ 7 ∧ v ^ i * x ∉ s := by
  by_contra! hn
  have hseg : powerSegment v x 7 = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact hn i (by have := Finset.mem_range.mp hi; omega)
    · rw [card_powerSegment (by decide) hv, hs]
  obtain ⟨y, hy, hyn⟩ := hopen
  rw [← hseg] at hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  apply hyn
  rw [← mul_assoc, ← pow_succ']
  exact hn (i + 1) (Finset.mem_range.mp hi)

private theorem exists_start_segment {s : Finset G} {v : G} (hs : s.card = 7)
    (hv : ∀ d : ℕ, 0 < d → d ≤ 6 → v ^ d ≠ 1)
    (hopen : (doublingStarts s v).Nonempty) {x : G} (hx : x ∈ s) :
    ∃ y ∈ doublingStarts s v, ∃ i : ℕ, i < 7 ∧ v ^ i * y = x ∧
      ∀ j ≤ i, v ^ j * y ∈ s := by
  have hv' (d : ℕ) (hd : 0 < d) (hd' : d ≤ 6) : (v⁻¹)^d ≠ 1 := by
    simpa [inv_pow] using hv d hd hd'
  obtain ⟨z, hz⟩ := hopen
  obtain ⟨hzs, hzn⟩ := Finset.mem_filter.mp hz
  obtain ⟨k, hk, hkn⟩ := exists_power_exit hs hv' ⟨z, hzs, hzn⟩ x
  let P (i : ℕ) := (v⁻¹)^i * x ∉ s
  have hp : ∃ i, P i := ⟨k, hkn⟩
  let n := Nat.find hp
  have hn : n ≤ 7 := (Nat.find_min' hp hkn).trans hk
  have hpos : n ≠ 0 := by
    intro he
    have h := Nat.find_spec hp
    change P n at h
    exact h (by simpa [P, he] using hx)
  let i := n - 1
  have hi : i + 1 = n := by omega
  let y := (v⁻¹)^i * x
  have hprefix (j : ℕ) (hj : j ≤ i) : v ^ j * y ∈ s := by
    have hm := Nat.find_min hp (m := i - j) (show i - j < n by omega)
    simp only [P, not_not] at hm
    convert hm using 1
    dsimp [y]
    rw [← Nat.add_sub_of_le hj, add_tsub_cancel_left, pow_add, ← mul_assoc, ← mul_assoc,
      inv_pow v j, mul_inv_cancel, one_mul]
  refine ⟨y, Finset.mem_filter.mpr ⟨by simpa using hprefix 0 (Nat.zero_le i), ?_⟩,
    i, by omega, ?_, hprefix⟩
  · have h := Nat.find_spec hp
    change P n at h
    change (v⁻¹)^n * x ∉ s at h
    rw [← hi, pow_succ', mul_assoc] at h
    exact h
  · simp [y, inv_pow, ← mul_assoc]

private theorem exists_maximal_powerSegment {s : Finset G} {v : G} (hs : s.card = 7)
    (hv : ∀ d : ℕ, 0 < d → d ≤ 6 → v ^ d ≠ 1)
    (hopen : ∃ y ∈ s, v * y ∉ s) {x : G} (hx : x ∈ s) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 7 ∧ powerSegment v x n ⊆ s ∧ v ^ n * x ∉ s := by
  obtain ⟨k, hk, hkn⟩ := exists_power_exit hs hv hopen x
  let P (i : ℕ) := v ^ i * x ∉ s
  have hp : ∃ i, P i := ⟨k, hkn⟩
  refine ⟨Nat.find hp, ?_, (Nat.find_min' hp hkn).trans hk, ?_, Nat.find_spec hp⟩
  · have h := Nat.find_spec hp
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at h
    exact h (by simpa [P] using hx)
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact not_not.mp (Nat.find_min hp (Finset.mem_range.mp hi))

private theorem powerSegment_disjoint_of_starts {s : Finset G} {v x y : G} {a b : ℕ}
    (hx : x ∈ doublingStarts s v) (hy : y ∈ doublingStarts s v) (hne : x ≠ y)
    (ha : powerSegment v x a ⊆ s) (hb : powerSegment v y b ⊆ s) :
    Disjoint (powerSegment v x a) (powerSegment v y b) := by
  have hbefore {z w : G} {i j n : ℕ} (hlt : i < j) (hj : j < n)
      (he : v ^ i * z = v ^ j * w)
      (hz : z ∈ doublingStarts s v) (hw : powerSegment v w n ⊆ s) : False := by
    have hz' : z = v ^ (j - i) * w := by
      have hji : j = i + (j - i) := by omega
      apply mul_left_cancel (a := v ^ i)
      calc
        _ = v ^ j * w := he
        _ = _ := by rw [← mul_assoc, ← pow_add, ← hji]
    have hm : v ^ (j - i - 1) * w ∈ s :=
      hw (Finset.mem_image.mpr ⟨j - i - 1, Finset.mem_range.mpr (by omega), rfl⟩)
    apply (Finset.mem_filter.mp hz).2
    have hd : j - i = (j - i - 1) + 1 := by omega
    rw [hz', hd, pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hm
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hz'
  rcases lt_trichotomy i j with h | rfl | h
  · exact hbefore h (Finset.mem_range.mp hj) he.symm hx hb
  · exact hne (mul_left_cancel he.symm)
  · exact hbefore h (Finset.mem_range.mp hi) he hy ha

private theorem cover_by_maximal_powerSegments {s : Finset G} {v : G} (hs : s.card = 7)
    (hv : ∀ d : ℕ, 0 < d → d ≤ 6 → v ^ d ≠ 1)
    (hopen : (doublingStarts s v).Nonempty) (n : G → ℕ)
    (hsub : ∀ y ∈ doublingStarts s v, powerSegment v y (n y) ⊆ s)
    (hout : ∀ y ∈ doublingStarts s v, v ^ n y * y ∉ s) :
    (doublingStarts s v).biUnion (fun y => powerSegment v y (n y)) = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hm⟩ := Finset.mem_biUnion.mp hx
    exact hsub y hy hm
  · intro hx
    obtain ⟨y, hy, i, _, rfl, hprefix⟩ := exists_start_segment hs hv hopen hx
    have hi : i < n y := by
      by_contra! h
      exact hout y hy (hprefix (n y) h)
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩

end Group

section Group
variable {G : Type*} [CommGroup G] [DecidableEq G]

omit [DecidableEq G] in
private theorem multiplier_of_powers {v w x : G} {i j : ℕ}
    (h : w * (v ^ i * x) = v ^ j * x) :
    (i ≤ j ∧ w = v ^ (j - i)) ∨ (j ≤ i ∧ w * v ^ (i - j) = 1) := by
  rw [← mul_assoc] at h
  have he := mul_right_cancel h
  rcases le_total i j with hij | hji
  · refine Or.inl ⟨hij, mul_right_cancel (b := v ^ i) ?_⟩
    rw [he, ← pow_add, Nat.sub_add_cancel hij]
  · refine Or.inr ⟨hji, mul_right_cancel (b := v ^ j) ?_⟩
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hji, he, one_mul]

/-- Only these indices can have another point at distance at least five. -/
private def outerIndices (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => i + 5 < n ∨ 5 ≤ i

private theorem card_sources_segment_le (v w x : G) (n : ℕ)
    (hgap : ∀ d ≤ 4, w ≠ v ^ d ∧ w * v ^ d ≠ 1) :
    (edgeSources (powerSegment v x n) w).card ≤
      (outerIndices n).card := by
  have hsub : edgeSources (powerSegment v x n) w ⊆
      (outerIndices n).image (fun i => v ^ i * x) := by
    intro z hz
    obtain ⟨hz, hwz⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hwz
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
    have hj' := Finset.mem_range.mp hj
    rcases multiplier_of_powers he.symm with ⟨hle, hw⟩ | ⟨hle, hw⟩
    · left
      by_contra! hn
      exact (hgap (j - i) (by omega)).1 hw
    · right
      by_contra! hn
      exact (hgap (i - j) (by omega)).2 hw
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem card_sources_union_le_of_cross (a b : Finset G) (v : G) {k : ℕ}
    (hcross : ((a.filter fun x => v * x ∈ b) ∪ (b.filter fun x => v * x ∈ a)).card ≤ k) :
    (edgeSources (a ∪ b) v).card ≤
      (edgeSources a v).card + (edgeSources b v).card + k := by
  let cross := (a.filter fun x => v * x ∈ b) ∪ (b.filter fun x => v * x ∈ a)
  have hsub : edgeSources (a ∪ b) v ⊆ (edgeSources a v ∪ edgeSources b v) ∪ cross := by
    intro x
    simp only [edgeSources, cross, Finset.mem_filter, Finset.mem_union]
    tauto
  calc
    _ ≤ ((edgeSources a v ∪ edgeSources b v) ∪ cross).card := Finset.card_le_card hsub
    _ ≤ _ := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) hcross)

private theorem card_sources_union_le (a b : Finset G) (v : G) :
    (edgeSources (a ∪ b) v).card ≤
      (edgeSources a v).card + (edgeSources b v).card + 2 * a.card := by
  apply card_sources_union_le_of_cross
  have hf : (a.filter fun x => v * x ∈ b).card ≤ a.card := Finset.card_filter_le _ _
  have hb : (b.filter fun x => v * x ∈ a).card ≤ a.card := by
    apply Finset.card_le_card_of_injOn (v * ·) (fun _ h => (Finset.mem_filter.mp h).2)
    exact (mul_right_injective v).injOn
  have hu := Finset.card_union_le (a.filter fun x => v * x ∈ b) (b.filter fun x => v * x ∈ a)
  omega

private theorem card_sources_union_le_of_one_cross (a b : Finset G) (v : G)
    (hdisj : Disjoint a b)
    (hunique : ∀ x ∈ a, v * x ∈ b → v⁻¹ * x ∉ b) :
    (edgeSources (a ∪ b) v).card ≤
      (edgeSources a v).card + (edgeSources b v).card + a.card := by
  apply card_sources_union_le_of_cross
  let f (x : G) := if x ∈ a then x else v * x
  have hout {x : G} (hx : x ∈ b) : x ∉ a :=
    fun ha => Finset.disjoint_left.mp hdisj ha hx
  have hcases {x : G}
      (hx : x ∈ (a.filter fun x => v * x ∈ b) ∪ (b.filter fun x => v * x ∈ a)) :
      (x ∈ a ∧ v * x ∈ b) ∨ (x ∈ b ∧ v * x ∈ a) := by
    simpa using hx
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    rcases hcases hx with ⟨ha, _⟩ | ⟨hb, ha⟩
    · simp [f, ha]
    · simpa [f, hout hb] using ha
  · intro x hx y hy h
    rcases hcases hx with ⟨hxa, hxt⟩ | ⟨hxb, hxt⟩ <;>
      rcases hcases hy with ⟨hya, hyt⟩ | ⟨hyb, hyt⟩
    · simpa [f, hxa, hya] using h
    · have he : x = v * y := by simpa [f, hxa, hout hyb] using h
      exact (hunique x hxa hxt (by simpa [he, mul_assoc] using hyb)).elim
    · have he : y = v * x := by simpa [f, hya, hout hxb] using h.symm
      exact (hunique y hya hyt (by simpa [he, mul_assoc] using hxb)).elim
    · simpa [f, hout hxb, hout hyb] using h

private theorem no_two_cross_of_short_square (v w y : G) {n : ℕ} (hn : n ≤ 4)
    (hgap : ∀ d ≤ 3, w^2 ≠ v ^ d ∧ w^2 * v ^ d ≠ 1)
    (x : G) (h₁ : w * x ∈ powerSegment v y n) (h₂ : w⁻¹ * x ∈ powerSegment v y n) :
    False := by
  obtain ⟨i, hi, ei⟩ := Finset.mem_image.mp h₂
  obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp h₁
  have he : w ^ 2 * (v ^ i * y) = v ^ j * y := by
    rw [ei, ej, pow_two, mul_assoc]
    simp
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases multiplier_of_powers he with ⟨_, h⟩ | ⟨_, h⟩
  · exact (hgap (j - i) (by omega)).1 h
  · exact (hgap (i - j) (by omega)).2 h

end Group

/-- With at least five doubling edges, the set is either a seven-cycle or
the union of at most two finite doubling paths. -/
private theorem joint_sources_le_of_many_doubling {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210)
    (s : Finset (ZMod m)ˣ) (hs : s.card = 7)
    (hmany : 5 ≤ (edgeSources s (sevenTwo hcop)).card) :
    2 * (edgeSources s (sevenTwo hcop)).card + (edgeSources s (sevenThree hcop)).card +
      (edgeSources s (sevenThree hcop * (sevenTwo hcop)⁻¹)).card ≤ 20 := by
  let two := sevenTwo hcop
  let three := sevenThree hcop
  let half := three * two⁻¹
  change 2 * (edgeSources s two).card + (edgeSources s three).card +
    (edgeSources s half).card ≤ 20
  change 5 ≤ (edgeSources s two).card at hmany
  have hle : (edgeSources s two).card ≤ 7 := hs ▸ Finset.card_filter_le _ _
  by_cases hsat : (edgeSources s two).card = 7
  · have hthree : (edgeSources s three).card = 0 :=
      source_empty_of_saturated_doubling hm hcop s hs hsat (Or.inl rfl)
    have hhalf : (edgeSources s half).card = 0 :=
      source_empty_of_saturated_doubling hm hcop s hs hsat (Or.inr rfl)
    omega
  have hshort := sevenTwo_no_short_period hm hcop
  let starts := doublingStarts s two
  have hcard : starts.card + (edgeSources s two).card = 7 := by
    rw [card_starts_add_sources, hs]
  have hstart : starts.Nonempty := Finset.card_pos.mp (by omega)
  have hopen : ∃ y ∈ s, two * y ∉ s := by
    by_contra! h
    have hfull : edgeSources s two = s := by
      ext x
      simp only [edgeSources, Finset.mem_filter]
      exact ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩
    apply hsat
    rw [hfull, hs]
  have hmax (y : (ZMod m)ˣ) : ∃ n : ℕ, y ∈ starts →
      0 < n ∧ n ≤ 7 ∧ powerSegment two y n ⊆ s ∧ two^n * y ∉ s := by
    by_cases hy : y ∈ starts
    · obtain ⟨n, hn⟩ := exists_maximal_powerSegment hs hshort hopen (Finset.mem_filter.mp hy).1
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose n hn using hmax
  have hcover : starts.biUnion (fun y => powerSegment two y (n y)) = s :=
    cover_by_maximal_powerSegments hs hshort hstart n
      (fun y hy => (hn y hy).2.2.1) (fun y hy => (hn y hy).2.2.2)
  have internalThree (x : (ZMod m)ˣ) (k : ℕ) :
      (edgeSources (powerSegment two x k) three).card ≤ (outerIndices k).card :=
    card_sources_segment_le two three x k (fun d hd => no_short_extra_ratio hm hcop (Or.inl rfl) hd)
  have internalHalf (x : (ZMod m)ˣ) (k : ℕ) :
      (edgeSources (powerSegment two x k) half).card ≤ (outerIndices k).card :=
    card_sources_segment_le two half x k (fun d hd => no_short_extra_ratio hm hcop (Or.inr rfl) hd)
  by_cases hone : starts.card = 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hone
    have hxmem : x ∈ starts := by simp [hx]
    have hpath : powerSegment two x (n x) = s := by simpa [hx] using hcover
    have hnx : n x = 7 := by
      rw [← card_powerSegment (hn x hxmem).2.1 hshort, hpath, hs]
    have hthree := internalThree x (n x)
    have hhalf := internalHalf x (n x)
    rw [hpath, hnx] at hthree hhalf
    have houter : (outerIndices 7).card = 4 := by decide
    omega
  · have htwo : starts.card = 2 := by omega
    obtain ⟨x, y, hxy, hstarts⟩ := Finset.card_eq_two.mp htwo
    have hx : x ∈ starts := by simp [hstarts]
    have hy : y ∈ starts := by simp [hstarts]
    have hpaths : powerSegment two x (n x) ∪ powerSegment two y (n y) = s := by
      simpa [hstarts, Finset.biUnion_insert] using hcover
    have hdisj : Disjoint (powerSegment two x (n x)) (powerSegment two y (n y)) :=
      powerSegment_disjoint_of_starts hx hy hxy (hn x hx).2.2.1 (hn y hy).2.2.1
    have hcx := card_powerSegment (hn x hx).2.1 (v := two) (x := x) hshort
    have hcy := card_powerSegment (hn y hy).2.1 (v := two) (x := y) hshort
    have hsum : n x + n y = 7 := by
      rw [← hcx, ← hcy, ← Finset.card_union_of_disjoint hdisj, hpaths, hs]
    have count (x y : (ZMod m)ˣ) (a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
        (hab7 : a + b = 7) (hcover : powerSegment two x a ∪ powerSegment two y b = s)
        (hdisj : Disjoint (powerSegment two x a) (powerSegment two y b)) :
        (edgeSources s three).card + (edgeSources s half).card ≤ 9 := by
      let A := powerSegment two x a
      let B := powerSegment two y b
      have hca : A.card = a := card_powerSegment (by omega) hshort
      have hi₁ := internalThree x a
      have hi₂ := internalThree y b
      have hi₃ := internalHalf x a
      have hi₄ := internalHalf y b
      change A ∪ B = s at hcover
      have hc₁ := card_sources_union_le A B three
      rw [hcover, hca] at hc₁
      change (edgeSources s three).card ≤
        (edgeSources (powerSegment two x a) three).card +
        (edgeSources (powerSegment two y b) three).card + 2 * a at hc₁
      by_cases ha₃ : a = 3
      · have hb₄ : b = 4 := by omega
        have hc₂ := card_sources_union_le_of_one_cross A B half hdisj (by
          intro z _ hz hz'
          exact no_two_cross_of_short_square two half y (by omega)
            (fun _ hd => no_short_squared_threeHalves hm hcop hd) z hz hz')
        rw [hcover, hca] at hc₂
        change (edgeSources s half).card ≤
          (edgeSources (powerSegment two x a) half).card +
          (edgeSources (powerSegment two y b) half).card + a at hc₂
        have ho₁ : (outerIndices a).card = 0 := by rw [ha₃]; decide
        have ho₂ : (outerIndices b).card = 0 := by rw [hb₄]; decide
        rw [ho₁] at hi₁ hi₃
        rw [ho₂] at hi₂ hi₄
        omega
      · have hc₂ := card_sources_union_le A B half
        rw [hcover, hca] at hc₂
        change (edgeSources s half).card ≤
          (edgeSources (powerSegment two x a) half).card +
          (edgeSources (powerSegment two y b) half).card + 2 * a at hc₂
        by_cases ha₁ : a = 1
        · have hb₆ : b = 6 := by omega
          have ho₁ : (outerIndices a).card = 0 := by rw [ha₁]; decide
          have ho₂ : (outerIndices b).card = 2 := by rw [hb₆]; decide
          rw [ho₁] at hi₁ hi₃
          rw [ho₂] at hi₂ hi₄
          omega
        · have ha₂ : a = 2 := by omega
          have hb₅ : b = 5 := by omega
          have ho₁ : (outerIndices a).card = 0 := by rw [ha₂]; decide
          have ho₂ : (outerIndices b).card = 0 := by rw [hb₅]; decide
          rw [ho₁] at hi₁ hi₃
          rw [ho₂] at hi₂ hi₄
          omega
    have hbound : (edgeSources s three).card + (edgeSources s half).card ≤ 9 := by
      rcases le_total (n x) (n y) with h | h
      · exact count x y (n x) (n y) (hn x hx).1 h hsum hpaths hdisj
      · exact count y x (n y) (n x) (hn y hy).1 h (by omega)
          ((Finset.union_comm _ _).trans hpaths) hdisj.symm
    omega

private theorem joint_multiplierEdges_le {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210)
    (u : Fin 7 → (ZMod m)ˣ) (hu : Function.Injective u) :
    2 * (multiplierEdges u (sevenTwo hcop)).card + (multiplierEdges u (sevenThree hcop)).card +
      (multiplierEdges u (sevenThree hcop * (sevenTwo hcop)⁻¹)).card ≤ 20 := by
  by_cases h : (multiplierEdges u (sevenTwo hcop)).card ≤ 4
  · exact joint_multiplierEdges_le_of_small_doubling hm hcop u hu h
  · let s := Finset.univ.image u
    have hs : s.card = 7 := by simp [s, Finset.card_image_of_injective _ hu]
    have hle (v : (ZMod m)ˣ) : (multiplierEdges u v).card ≤ (edgeSources s v).card :=
      card_multiplierEdges_le_sources u hu v
    have hmany : 5 ≤ (edgeSources s (sevenTwo hcop)).card := by
      have := hle (sevenTwo hcop)
      omega
    have hbound := joint_sources_le_of_many_doubling hm hcop s hs hmany
    have := hle (sevenTwo hcop)
    have := hle (sevenThree hcop)
    have := hle (sevenThree hcop * (sevenTwo hcop)⁻¹)
    omega

/-- The collision weight for seven distinct unit coordinates is at most 41. -/
private theorem largeWeights7 :
  ∀ m : ℕ, 49 ≤ m → m.Coprime 210 →
    ∀ u : Fin 7 → (ZMod m)ˣ, Function.Injective u →
      (∑ ij ∈ pairs 7, pairWeight (productTable block7 u) ij) ≤ 41 := by
  intro m hm hcop u hu
  have hw := weight_le_multiplierEdges7 hm hcop u
  have he := joint_multiplierEdges_le hm hcop u hu
  omega

theorem arrange_large7 {m : ℕ} (hm : 49 ≤ m) (hcop : m.Coprime 210)
    (u : Fin 7 → (ZMod m)ˣ) (hu : Function.Injective u) :
    ∃ π : Equiv.Perm (Fin 7), Function.Injective
      (fun i => (block7 i : ZMod m) * (u (π i) : ZMod m)) :=
  arrange_of_modular_weight (n := 5) block7 u
    ((largeWeights7 m hm hcop u hu).trans_lt (by decide))

end D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven
