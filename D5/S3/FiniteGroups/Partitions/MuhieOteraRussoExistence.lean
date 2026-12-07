/- GID: D5/S3/FiniteGroups/Partitions/MuhieOteraRussoExistence
   generality: I
   mirror-B: none(waiver:no-separate-boolean-mirror-claimed)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Simple and nonsimple nonpartitioned groups meet the global breadth bound. -/

import D5.S3.FiniteGroups.Partitions.MuhieOteraRussoBreadth
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# The existence assertion of Muhie–Otera–Russo Conjecture 4.3

The witnesses are the alternating group on seven points and the direct product
of the quaternion group of order eight with the cyclic group of order two.
-/

set_option autoImplicit false

namespace D5.S3.FiniteGroups.MuhieOteraRussoExistence

open D5.S3.FiniteGroups.MuhieOteraRussoBreadth

section Alternating

open Equiv Equiv.Perm

private abbrev A7 := alternatingGroup (Fin 7)

private theorem a7_card : Nat.card A7 = 2520 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private theorem a7_simple : IsSimpleGroup A7 :=
  alternatingGroup.isSimpleGroup (by simp)

private theorem a7_roots_lower : 280 ≤ rootCount A7 3 := by
  classical
  let m : Multiset ℕ := {3, 3}
  let S : Finset (Perm (Fin 7)) := Finset.univ.filter (fun g => g.cycleType = m)
  -- Two 3-cycles and one fixed point give the count 7! / (1! * 3^2 * 2!).
  have hcard : S.card = 280 := by
    unfold S
    rw [card_of_cycleType (Fin 7) m]
    simp [m, Nat.factorial_succ]
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let toRoot (g : S) : {x : A7 // x ^ 3 = 1} := by
    have hg : g.val.cycleType = m := (Finset.mem_filter.mp g.property).2
    refine ⟨⟨g.val, mem_alternatingGroup.mpr ?_⟩, ?_⟩
    · rw [sign_of_cycleType, hg]
      decide +kernel
    · apply Subtype.ext
      apply pow_prime_eq_one_iff.mpr
      rw [hg]
      simp [m]
  have hinj : Function.Injective toRoot := by
    intro x y h
    exact Subtype.ext (congrArg (fun g => g.val.val) h)
  have hle := Nat.card_le_card_of_injective toRoot hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard] at hle
  exact hle

private theorem a7_breadth_lower : 93 ≤ globalBreadth A7 := by
  have hdiv : 3 ∈ (Nat.card A7).divisors := by
    rw [a7_card]
    decide
  calc
    93 ≤ localBreadth A7 3 := by
      unfold localBreadth
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by
        calc
          93 * 3 ≤ 280 := by decide
          _ ≤ rootCount A7 3 := a7_roots_lower)
    _ ≤ globalBreadth A7 := Finset.le_sup hdiv

private theorem eq_member_of_shared_nonidentity {G : Type*} [Group G]
    (part : NontrivialSubgroupPartition G) {P Q : Subgroup G}
    (hP : P ∈ part.members) (hQ : Q ∈ part.members)
    {x : G} (hx : x ≠ 1) (hxP : x ∈ P) (hxQ : x ∈ Q) : Q = P := by
  obtain ⟨R, _, hR⟩ := part.unique_member x hx
  exact (hR Q ⟨hQ, hxQ⟩).trans (hR P ⟨hP, hxP⟩).symm

private theorem mem_of_pow_mem_partition_member {G : Type*} [Group G]
    (part : NontrivialSubgroupPartition G) {P : Subgroup G} (hP : P ∈ part.members)
    {x : G} {n : ℕ} (hx : x ^ n ≠ 1) (hpow : x ^ n ∈ P) : x ∈ P := by
  have hx' : x ≠ 1 := fun he => hx (by simp [he])
  obtain ⟨Q, ⟨hQ, hxQ⟩, _⟩ := part.unique_member x hx'
  exact eq_member_of_shared_nonidentity part hP hQ hx hpow (Q.pow_mem hxQ n) ▸ hxQ

private theorem partition_member_ne_top {G : Type*} [Group G]
    (part : NontrivialSubgroupPartition G) {P : Subgroup G} (hP : P ∈ part.members) :
    P ≠ ⊤ := by
  intro htop
  obtain ⟨A, hA, B, hB, hAB⟩ := part.exists_distinct
  have eq_of_member (Q : Subgroup G) (hQ : Q ∈ part.members) : Q = P := by
    obtain ⟨x, hxQ, hx⟩ :=
      IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr (part.member_ne_bot Q hQ))
    have hx' : x ≠ 1 := fun he => hx (he.symm ▸ (⊥ : Subgroup G).one_mem)
    exact eq_member_of_shared_nonidentity part hP hQ hx'
      (htop.symm ▸ Subgroup.mem_top x) hxQ
  exact hAB ((eq_of_member A hA).trans (eq_of_member B hB).symm)

private def threeCycle (a b c : Fin 7) (hab : a ≠ b) (hbc : b ≠ c) : A7 :=
  ⟨swap a b * swap b c, mul_mem_alternatingGroup_of_isSwap
    (swap_isSwap_iff.mpr hab) (swap_isSwap_iff.mpr hbc)⟩

private def fourCycleWithSwap (a b c d : Fin 7)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) : A7 :=
  ⟨(swap a b * swap b c) * (swap c d * swap 4 5),
    (alternatingGroup (Fin 7)).mul_mem
      (mul_mem_alternatingGroup_of_isSwap (swap_isSwap_iff.mpr hab) (swap_isSwap_iff.mpr hbc))
      (mul_mem_alternatingGroup_of_isSwap (swap_isSwap_iff.mpr hcd)
        (swap_isSwap_iff.mpr (by decide)))⟩

private theorem a7_ext {g h : A7} (hpoints : ∀ i : Fin 7, g.val i = h.val i) :
    g = h :=
  Subtype.ext (Equiv.ext hpoints)

private theorem a7_ne_one_at (i : Fin 7) {g : A7} (hmoves : g.val i ≠ i) : g ≠ 1 :=
  fun h => hmoves (congrArg (fun p : A7 => p.val i) h)

-- The points are numbered from 0 to 6. The squares of r and s are distinct
-- double transpositions on the first four points.
private abbrev z : A7 := threeCycle 4 5 6 (by decide) (by decide)
private abbrev t : A7 := threeCycle 2 3 6 (by decide) (by decide)
private abbrev r : A7 := fourCycleWithSwap 0 1 2 3 (by decide) (by decide) (by decide)
private abbrev s : A7 := fourCycleWithSwap 0 3 1 2 (by decide) (by decide) (by decide)
private abbrev w : A7 := r ^ 2
private abbrev v : A7 := s ^ 2
-- This word is the double transposition (0 1)(4 5).
private abbrev mixed : A7 := w * s

private theorem a7_eq_top_of_dvd_card (P : Subgroup A7) (hcard : 420 ∣ Nat.card P) :
    P = ⊤ := by
  by_contra hproper
  let _ := a7_simple
  -- A proper subgroup of a simple group has trivial normal core.
  have hcore : P.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.normalCore with h | h
    · exact h
    · exact (hproper (top_unique (h ▸ P.normalCore_le))).elim
  have hc : P.index * Nat.card P = 2520 := P.index_mul_card.trans a7_card
  have hp : 420 ≤ Nat.card P := Nat.le_of_dvd Nat.card_pos hcard
  have hi : P.index ≤ 6 := by
    have hmul := Nat.mul_le_mul_left P.index hp
    omega
  have hbound := P.index_normalCore_le_factorial_index
  rw [hcore, Subgroup.index_bot, a7_card] at hbound
  have hle := Nat.factorial_le hi
  exact (by decide : ¬ 2520 ≤ Nat.factorial 6) (hbound.trans hle)

private theorem a7_nonpartitioned : ¬ Nonempty (NontrivialSubgroupPartition A7) := by
  rintro ⟨part⟩
  have hz : z ≠ 1 := a7_ne_one_at 4 (by decide +kernel)
  have hw : w ≠ 1 := a7_ne_one_at 0 (by decide +kernel)
  have hv : v ≠ 1 := a7_ne_one_at 0 (by decide +kernel)
  have hm : mixed ≠ 1 := a7_ne_one_at 0 (by decide +kernel)
  obtain ⟨P, ⟨hP, hzP⟩, _⟩ := part.unique_member z hz
  -- The third and fourth powers of each product link its two factors.
  have hwP : w ∈ P := by
    have h3 : (w * z) ^ 3 = w := a7_ext (by decide +kernel)
    have h4 : (w * z) ^ 4 = z := a7_ext (by decide +kernel)
    exact h3 ▸ P.pow_mem
      (mem_of_pow_mem_partition_member part hP (h4.symm ▸ hz) (h4.symm ▸ hzP)) 3
  have hvP : v ∈ P := by
    have h3 : (v * z) ^ 3 = v := a7_ext (by decide +kernel)
    have h4 : (v * z) ^ 4 = z := a7_ext (by decide +kernel)
    exact h3 ▸ P.pow_mem
      (mem_of_pow_mem_partition_member part hP (h4.symm ▸ hz) (h4.symm ▸ hzP)) 3
  have hrP : r ∈ P := mem_of_pow_mem_partition_member part hP hw hwP
  have hsP : s ∈ P := mem_of_pow_mem_partition_member part hP hv hvP
  have hmP : mixed ∈ P := P.mul_mem hwP hsP
  have htP : t ∈ P := by
    have h3 : (mixed * t) ^ 3 = mixed := a7_ext (by decide +kernel)
    have h4 : (mixed * t) ^ 4 = t := a7_ext (by decide +kernel)
    exact h4 ▸ P.pow_mem
      (mem_of_pow_mem_partition_member part hP (h3.symm ▸ hm) (h3.symm ▸ hmP)) 4
  -- The cycles in z and t overlap at one point. Their product moves five points,
  -- and the conjugate of t by w joins the other two.
  let five := z * t
  let seven := five * (w * t * w)
  have hfive : five ∈ P := P.mul_mem hzP htP
  have hseven : seven ∈ P := P.mul_mem hfive (P.mul_mem (P.mul_mem hwP htP) hwP)
  have horder3 : orderOf z = 3 := by
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime (a7_ext (by decide +kernel)) hz
  have horder4 : orderOf r = 4 := by
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) hw (a7_ext (by decide +kernel))
  have horder5 : orderOf five = 5 := by
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact orderOf_eq_prime (a7_ext (by decide +kernel)) (a7_ne_one_at 2 (by decide +kernel))
  have horder7 : orderOf seven = 7 := by
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact orderOf_eq_prime (a7_ext (by decide +kernel)) (a7_ne_one_at 0 (by decide +kernel))
  have h3 := P.orderOf_dvd_natCard hzP
  have h4 := P.orderOf_dvd_natCard hrP
  have h5 := P.orderOf_dvd_natCard hfive
  have h7 := P.orderOf_dvd_natCard hseven
  rw [horder3] at h3
  rw [horder4] at h4
  rw [horder5] at h5
  rw [horder7] at h7
  exact partition_member_ne_top part hP
    (a7_eq_top_of_dvd_card P (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd h3 h4) h5) h7))

/-- The alternating group on seven points satisfies the breadth bound and has no
nontrivial subgroup partition. -/
private theorem alternatingGroup_seven_simple_nonpartitioned_breadth :
    IsSimpleGroup (alternatingGroup (Fin 7)) ∧
    ¬ Nonempty (NontrivialSubgroupPartition (alternatingGroup (Fin 7))) ∧
    Nat.card (alternatingGroup (Fin 7)) ≤
      globalBreadth (alternatingGroup (Fin 7)) *
        (globalBreadth (alternatingGroup (Fin 7)) + 1) := by
  refine ⟨a7_simple, a7_nonpartitioned, ?_⟩
  rw [a7_card]
  calc
    2520 ≤ 93 * (93 + 1) := by decide
    _ ≤ _ := Nat.mul_le_mul a7_breadth_lower (Nat.succ_le_succ a7_breadth_lower)

/-- The simple nonpartitioned existence clause of Muhie–Otera–Russo, Conjecture 4.3. -/
private theorem exists_simple_nonpartitioned_globalBreadth :
    ∃ (G : Type) (_groupG : Group G) (_finiteG : Finite G),
      IsSimpleGroup G ∧ ¬ Nonempty (NontrivialSubgroupPartition G) ∧
      Nat.card G ≤ globalBreadth G * (globalBreadth G + 1) :=
  ⟨A7, inferInstance, inferInstance, alternatingGroup_seven_simple_nonpartitioned_breadth⟩

end Alternating

section Quaternion

open QuaternionGroup

private abbrev Q := QuaternionGroup 2
private abbrev C := Multiplicative (ZMod 2)

/-- The direct product of the quaternion group of order eight and the cyclic group of order two. -/
private abbrev QuaternionTimesC2 := QuaternionGroup 2 × Multiplicative (ZMod 2)

private def twist : C := Multiplicative.ofAdd 1
private def u : QuaternionTimesC2 := (a 1, 1)
private def generatorX : QuaternionTimesC2 := (xa 0, 1)
private def commonSquare : QuaternionTimesC2 := (a 2, 1)

private theorem card_c2 : Nat.card C = 2 := by
  rw [Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_eq_fintype_card, ZMod.card]

private theorem card_product : Nat.card QuaternionTimesC2 = 16 := by
  rw [Nat.card_prod, card_c2, Nat.card_eq_fintype_card, QuaternionGroup.card]

private theorem c2_sq (c : C) : c ^ 2 = 1 := by
  simpa only [card_c2] using (pow_card_eq_one' (x := c))

private theorem z_ne_one : commonSquare ≠ 1 := by
  intro h
  have hfst : (a 2 : Q) = a 0 := congrArg Prod.fst h
  exact (by decide : (2 : ZMod 4) ≠ 0) (a.inj hfst)

private theorem eq_top_of_mem_generators {H : Subgroup QuaternionTimesC2}
    (hu : u ∈ H) (hv : generatorX ∈ H) (hw : u * (1, twist) ∈ H) : H = ⊤ := by
  have ht : (1, twist) ∈ H := (H.mul_mem_cancel_left hu).mp hw
  have ha (i : ZMod 4) : (a i, 1) ∈ H := by
    have he : u ^ i.val = (a i, 1) := by
      change ((a 1 : Q) ^ i.val, (1 : C) ^ i.val) = _
      simp only [a_one_pow, ZMod.natCast_zmod_val, one_pow]
    exact he ▸ H.pow_mem hu _
  have hc (c : C) : (1, c) ∈ H := by
    have he : ((1, twist) : QuaternionTimesC2) ^ c.toAdd.val = (1, c) := by
      change ((1 : Q) ^ c.toAdd.val, twist ^ c.toAdd.val) = _
      rw [one_pow]
      congr 1
      change c.toAdd.val • (1 : ZMod 2) = c.toAdd
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    exact he ▸ H.pow_mem ht _
  apply top_unique
  rintro ⟨q, c⟩ _
  cases q with
  | a i => simpa using H.mul_mem (ha i) (hc c)
  | xa i => simpa [generatorX] using H.mul_mem (H.mul_mem hv (ha i)) (hc c)

private theorem no_partition : ¬ Nonempty (NontrivialSubgroupPartition QuaternionTimesC2) := by
  rintro ⟨part⟩
  obtain ⟨H, ⟨hH, _⟩, hUnique⟩ := part.unique_member commonSquare z_ne_one
  have mem_of_sq {g : QuaternionTimesC2} (h : g ^ 2 = commonSquare) : g ∈ H := by
    have hg : g ≠ 1 := by
      rintro rfl
      exact z_ne_one (h.symm.trans (one_pow 2))
    obtain ⟨K, ⟨hK, hgK⟩, _⟩ := part.unique_member g hg
    have hKH := hUnique K ⟨hK, h ▸ K.pow_mem hgK 2⟩
    exact hKH ▸ hgK
  have hu : u ^ 2 = commonSquare := by
    change ((a 1 : Q) ^ 2, (1 : C) ^ 2) = _
    simp [commonSquare]
  have hv : generatorX ^ 2 = commonSquare := by
    change ((xa 0 : Q) ^ 2, (1 : C) ^ 2) = _
    simp [commonSquare]
  have hw : (u * (1, twist)) ^ 2 = commonSquare := by
    change (((a 1 : Q) * 1) ^ 2, ((1 : C) * twist) ^ 2) = _
    simp [commonSquare, c2_sq]
  have htop := eq_top_of_mem_generators (mem_of_sq hu) (mem_of_sq hv) (mem_of_sq hw)
  obtain ⟨A, hA, B, hB, hAB⟩ := part.exists_distinct
  have eq_of_member (K : Subgroup QuaternionTimesC2) (hK : K ∈ part.members) : K = H := by
    obtain ⟨g, hgK, hgBot⟩ :=
      IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr (part.member_ne_bot K hK))
    have hg : g ≠ 1 := fun he => hgBot (he.symm ▸ (⊥ : Subgroup _).one_mem)
    obtain ⟨L, _, hL⟩ := part.unique_member g hg
    exact (hL K ⟨hK, hgK⟩).trans
      (hL H ⟨hH, htop.symm ▸ Subgroup.mem_top g⟩).symm
  exact hAB ((eq_of_member A hA).trans (eq_of_member B hB).symm)

private theorem not_simple : ¬ IsSimpleGroup QuaternionTimesC2 := by
  intro h
  let H := (MonoidHom.fst Q C).ker
  have ht : ((1, twist) : QuaternionTimesC2) ∈ H := rfl
  have hnt : ((1, twist) : QuaternionTimesC2) ≠ 1 := by
    intro he
    have hsnd : twist = 1 := congrArg Prod.snd he
    exact (by decide : (1 : ZMod 2) ≠ 0) hsnd
  have hz : commonSquare ∉ H := by
    intro he
    have hfst : (a 2 : Q) = a 0 := he
    exact (by decide : (2 : ZMod 4) ≠ 0) (a.inj hfst)
  rcases Subgroup.Normal.eq_bot_or_eq_top H with hbot | htop
  · exact hnt (Subgroup.mem_bot.mp (hbot ▸ ht))
  · exact hz (htop.symm ▸ Subgroup.mem_top commonSquare)

private theorem q_sq_eq_one_iff (q : Q) : q ^ 2 = 1 ↔ q = a 0 ∨ q = a 2 := by
  cases q with
  | a i =>
    have h : ∀ j : ZMod 4, j + j = 0 ↔ j = 0 ∨ j = 2 := by decide
    simpa only [pow_two, a_mul_a, QuaternionGroup.one_def, a.injEq] using h i
  | xa i =>
    have h : (2 : ZMod 4) ≠ 0 := by decide
    simp only [xa_sq, QuaternionGroup.one_def, a.injEq, Nat.cast_ofNat, h,
      reduceCtorEq, or_self]

private theorem q_sq_count : Nat.card {q : Q // q ^ 2 = 1} = 2 := by
  let roots : Bool → {q : Q // q ^ 2 = 1} := fun b =>
    if b then ⟨a 2, (q_sq_eq_one_iff _).mpr (Or.inr rfl)⟩
    else ⟨a 0, (q_sq_eq_one_iff _).mpr (Or.inl rfl)⟩
  have hne : (a 2 : Q) ≠ a 0 := fun h => (by decide : (2 : ZMod 4) ≠ 0) (a.inj h)
  have hinj : Function.Injective roots := by
    rintro (a | a) (b | b) h <;> first | rfl | exact
      (hne (congrArg Subtype.val h)).elim | exact (hne (congrArg Subtype.val h.symm)).elim
  have hsurj : Function.Surjective roots := by
    rintro ⟨q, hq⟩
    rcases (q_sq_eq_one_iff q).mp hq with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  rw [← Nat.card_eq_of_bijective roots ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card,
    Fintype.card_bool]

private theorem rootCount_two : rootCount QuaternionTimesC2 2 = 4 := by
  let e : {g : QuaternionTimesC2 // g ^ 2 = 1} ≃ {q : Q // q ^ 2 = 1} × C :=
    (Equiv.subtypeEquivRight fun g => by
      change (g.1 ^ 2, g.2 ^ 2) = ((1 : Q), (1 : C)) ↔ g.1 ^ 2 = 1 ∧ True
      simp [c2_sq]).trans
      (Equiv.subtypeProdEquivProd.trans
        ((Equiv.refl _).prodCongr (Equiv.subtypeUnivEquiv fun _ => trivial)))
  change Nat.card {g : QuaternionTimesC2 // g ^ 2 = 1} = 4
  rw [Nat.card_congr e, Nat.card_prod, q_sq_count, card_c2]

private theorem rootCount_four : rootCount QuaternionTimesC2 4 = 16 := by
  have hq (q : Q) : q ^ 4 = 1 := by
    have h := Monoid.pow_exponent_eq_one q
    rwa [QuaternionGroup.exponent] at h
  have hg (g : QuaternionTimesC2) : g ^ 4 = 1 := by
    change (g.1 ^ 4, g.2 ^ 4) = ((1 : Q), (1 : C))
    rw [hq, show g.2 ^ 4 = (g.2 ^ 2) ^ 2 from (pow_mul g.2 2 2), c2_sq]
  change Nat.card {g : QuaternionTimesC2 // g ^ 4 = 1} = 16
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hg), card_product]

private theorem breadth_four : globalBreadth QuaternionTimesC2 = 4 := by
  unfold globalBreadth
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun d hd => ?_
    have hd' : d ∣ 16 := (Nat.mem_divisors.mp (card_product ▸ hd)).1
    unfold localBreadth
    by_cases hlarge : 4 ≤ d
    · have hcard : rootCount QuaternionTimesC2 d ≤ 16 :=
        card_product ▸ Nat.card_le_card_of_injective _ Subtype.val_injective
      exact (Nat.div_le_div_right hcard).trans
        ((Nat.div_le_div_left hlarge (by decide : 0 < 4)).trans (by decide))
    · have hc : d = 1 ∨ d = 2 := by
        have h : ∀ i : Fin 4, (i : ℕ) ∣ 16 → (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by decide
        exact h ⟨d, Nat.lt_of_not_ge hlarge⟩ hd'
      rcases hc with rfl | rfl
      · have hr : rootCount QuaternionTimesC2 1 = 1 := by
          change Nat.card {g : QuaternionTimesC2 // g ^ 1 = 1} = 1
          have root_eq_one (g : {g : QuaternionTimesC2 // g ^ 1 = 1}) :
              g = ⟨1, one_pow 1⟩ := Subtype.ext (by simpa using g.property)
          exact Nat.card_eq_one_iff_unique.mpr
            ⟨⟨fun a b => (root_eq_one a).trans (root_eq_one b).symm⟩, ⟨⟨1, one_pow 1⟩⟩⟩
        simp [hr]
      · rw [rootCount_two]
        decide
  · have hd : 4 ∈ (Nat.card QuaternionTimesC2).divisors := by
      rw [card_product]
      decide
    have h := Finset.le_sup (f := localBreadth QuaternionTimesC2) hd
    simpa [localBreadth, rootCount_four] using h

/-- The order, global breadth, and structural properties of the explicit witness. -/
private theorem quaternionTimesC2_witness :
    Nat.card QuaternionTimesC2 = 16 ∧
      globalBreadth QuaternionTimesC2 = 4 ∧
      ¬ IsSimpleGroup QuaternionTimesC2 ∧
      ¬ Nonempty (NontrivialSubgroupPartition QuaternionTimesC2) :=
  ⟨card_product, breadth_four, not_simple, no_partition⟩

/-- The non-simple, nonpartitioned existence assertion in Conjecture 4.3. -/
private theorem exists_nonsimple_nonpartitioned :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      ¬ IsSimpleGroup G ∧ ¬ Nonempty (NontrivialSubgroupPartition G) ∧
        Nat.card G ≤ globalBreadth G * (globalBreadth G + 1) := by
  obtain ⟨hcard, hb, hs, hp⟩ := quaternionTimesC2_witness
  refine ⟨QuaternionTimesC2, inferInstance, inferInstance, hs, hp, ?_⟩
  rw [hcard, hb]
  decide

end Quaternion

/-- The second assertion of Conjecture 4.3. There is a simple finite group and
a nonsimple finite group in the breadth class, each without a nontrivial partition. -/
theorem exists_simple_and_nonsimple_nonpartitioned :
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsSimpleGroup G ∧ ¬ Nonempty (NontrivialSubgroupPartition G) ∧
        Nat.card G ≤ globalBreadth G * (globalBreadth G + 1)) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      ¬ IsSimpleGroup G ∧ ¬ Nonempty (NontrivialSubgroupPartition G) ∧
        Nat.card G ≤ globalBreadth G * (globalBreadth G + 1)) :=
  ⟨exists_simple_nonpartitioned_globalBreadth, exists_nonsimple_nonpartitioned⟩

end D5.S3.FiniteGroups.MuhieOteraRussoExistence
