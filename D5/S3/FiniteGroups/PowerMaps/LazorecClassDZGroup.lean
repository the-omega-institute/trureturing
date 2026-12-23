/- GID: D5/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: A finite group with cyclic Sylow subgroups belongs to Lazorec's class D exactly when cyclic. -/

import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Data.Nat.GCD.Basic

/-! # Lazorec's class D for groups with cyclic Sylow subgroups

Count roots of unity in each coset of a normal cyclic Sylow subgroup. In a
finite group with cyclic Sylow subgroups the commutator subgroup is cyclic and
Hall, and the quotient by it is cyclic. The coset count forces the Sylow
components of the commutator subgroup to be central if the group belongs to D.
-/

open Subgroup
open scoped Classical

namespace LazorecSecond

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
private theorem commute_of_pow_root {a b : G} (h : Commute a b)
    (ha : a ^ n = 1) (hab : (a * b) ^ n = 1) : b ^ n = 1 := by
  simpa [h.mul_pow, ha] using hab

private theorem conj_of_noncentral {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    [P.Normal] [IsCyclic P] {g : G} (hg : g ^ P.1.index = 1)
    (hn : g ∉ centralizer (P.1 : Set G)) :
    ∀ y : P, ∃ a : P, (a : G) * g * (a : G)⁻¹ = (y : G) * g := by
  let K := zpowers g
  have hgK : g ∈ K := mem_zpowers g
  have hKn : Nat.card K ∣ P.1.index :=
    (Nat.card_zpowers g).symm ▸ orderOf_dvd_of_pow_eq_one hg
  have hPK := P.card_coprime_index.coprime_dvd_right hKn
  let hKN : K ≤ normalizer (P.1 : Set G) := P.normalizer_eq_top ▸ le_top
  let : MulDistribMulAction K P := MulDistribMulAction.compHom P
    (P.1.normalizerMonoidHom.comp (Subgroup.inclusion hKN))
  let k : K := ⟨g, hgK⟩
  let f := MulDistribMulAction.toMonoidHomZModOfIsCyclic P K rfl
  have hf : f k ≠ 1 := by
    intro hf1
    apply hn
    rw [mem_centralizer_iff]
    intro a ha
    have h := MulDistribMulAction.toMonoidHomZModOfIsCyclic_apply
      (G := P) (M := K) rfl k ⟨a, ha⟩ 1 (by simpa using hf1)
    have hG := congrArg (fun t : P => (t : G)) h
    change g * a * g⁻¹ = a ^ (1 : ℤ) at hG
    rw [zpow_one, mul_inv_eq_iff_eq_mul] at hG
    exact hG.symm
  obtain ⟨j, hj⟩ := P.2.exists_card_eq
  have hunit := (ZMod.eq_one_or_isUnit_sub_one hj (f k)
    (hPK.symm.coprime_dvd_left ((orderOf_map_dvd f k).trans (orderOf_dvd_natCard k)))).resolve_left hf
  obtain ⟨⟨u,v,_,hvu⟩,hu⟩ := hunit
  have hdelta (a : P) : k • a * a⁻¹ = a ^ (u.cast : ℤ) := by
    have h := MulDistribMulAction.toMonoidHomZModOfIsCyclic_apply
      (G := P) (M := K) rfl k a ((u.cast : ℤ) + 1) (by
        change f k = _
        change u = f k - 1 at hu
        rw [Int.cast_add, ZMod.intCast_zmod_cast, Int.cast_one, hu, sub_add_cancel])
    rw [h, zpow_add_one, mul_inv_cancel_right]
  rw [← u.intCast_zmod_cast, ← v.intCast_zmod_cast, ← Int.cast_mul, ← Int.cast_one,
    ZMod.intCast_eq_intCast_iff] at hvu
  have hsurj (y : P) : ∃ a : P, k • a * a⁻¹ = y := by
    refine ⟨y ^ (v.cast : ℤ), ?_⟩
    rw [hdelta, ← zpow_mul]
    conv_rhs => rw [← zpow_one y]
    rw [zpow_eq_zpow_iff_modEq]
    apply hvu.of_dvd
    exact Int.natCast_dvd_natCast.mpr (orderOf_dvd_natCard y)
  intro y
  obtain ⟨a, ha⟩ := hsurj y⁻¹
  refine ⟨a, ?_⟩
  have ha' := congrArg (fun t : P => (t : G)) ha
  change g * (a : G) * g⁻¹ * (a : G)⁻¹ = (y : G)⁻¹ at ha'
  calc
    (a : G) * g * (a : G)⁻¹ =
        (g * (a : G) * g⁻¹ * (a : G)⁻¹)⁻¹ * g := by group
    _ = (y : G) * g := by rw [ha', inv_inv]

private theorem root_coset_card_of_root {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    [P.Normal] [IsCyclic P] (g : G) (hg : g ^ P.1.index = 1) :
    Nat.card {x : G // (x : G ⧸ P.1) = g ∧ x ^ P.1.index = 1} =
      if g ∈ centralizer (P.1 : Set G) then 1 else Nat.card P := by
  classical
  split_ifs with h
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, ⟨⟨g,rfl,hg⟩⟩⟩
    suffices aux : ∀ x : {x : G // (x : G ⧸ P.1) = g ∧ x ^ P.1.index = 1},
        (x : G) = g from Subtype.ext ((aux x).trans (aux y).symm)
    intro x
    let a : P := ⟨(x : G) / g, QuotientGroup.eq_iff_div_mem.mp x.2.1⟩
    have hax : (a : G) * g = x := div_mul_cancel _ _
    have hcomm : Commute g (a : G) := ((mem_centralizer_iff.mp h) _ a.2).symm
    have ha : a ^ P.1.index = 1 := by
      apply Subtype.ext
      change (a : G) ^ P.1.index = 1
      exact commute_of_pow_root hcomm hg (by rw [hcomm.eq, hax]; exact x.2.2)
    have ha1 : a = 1 := (powCoprime P.card_coprime_index).injective
      (ha.trans (powCoprime_one P.card_coprime_index).symm)
    rwa [ha1, OneMemClass.coe_one, one_mul, eq_comm] at hax
  · let e : {x : G // (x : G ⧸ P.1) = g ∧ x ^ P.1.index = 1} ≃ P :=
      { toFun x := ⟨(x : G) / g, QuotientGroup.eq_iff_div_mem.mp x.2.1⟩
        invFun a := ⟨(a : G) * g, QuotientGroup.eq_iff_div_mem.mpr (by simp), by
          obtain ⟨b, hb⟩ := conj_of_noncentral P hg h a
          rw [← hb, conj_pow, hg]
          simp⟩
        left_inv x := Subtype.ext (by simp)
        right_inv a := Subtype.ext (by simp) }
    exact Nat.card_congr e

/-- A coset contains one index-th root if it meets the centralizer, and all its lifts otherwise. -/
theorem root_coset_card {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    [P.Normal] [IsCyclic P] (q : G ⧸ P.1) :
    Nat.card {x : G // (x : G ⧸ P.1) = q ∧ x ^ P.1.index = 1} =
      if ∃ g ∈ centralizer (P.1 : Set G), (g : G ⧸ P.1) = q then 1 else Nat.card P := by
  classical
  obtain ⟨K,hK⟩ := Subgroup.exists_left_complement'_of_coprime P.card_coprime_index
  let g := hK.QuotientMulEquiv q
  have hq : ((g : G) : G ⧸ P.1) = q := hK.QuotientMulEquiv.symm_apply_apply q
  have hg : (g : G) ^ P.1.index = 1 := by
    rw [hK.index_eq_card]
    exact congrArg (fun x : K => (x : G)) (pow_card_eq_one' (x := g))
  rw [← hq, root_coset_card_of_root P g hg]
  congr 1
  apply propext
  refine ⟨fun hc => ⟨g,hc,rfl⟩, ?_⟩
  rintro ⟨a, ha, hag⟩
  have hd := P.le_centralizer (QuotientGroup.eq_iff_div_mem.mp hag)
  simpa using (centralizer (P.1 : Set G)).mul_mem ((centralizer _).inv_mem hd) ha

private theorem root_total {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    [P.Normal] [IsCyclic P] :
    Nat.card {x : G // x ^ P.1.index = 1} =
      P.1.relIndex (centralizer (P.1 : Set G)) +
      (P.1.index - P.1.relIndex (centralizer (P.1 : Set G))) * Nat.card P := by
  classical
  let C := centralizer (P.1 : Set G)
  let Q := G ⧸ P.1
  let f := QuotientGroup.mk' P.1
  let T := C.map f
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype T := Fintype.ofFinite T
  let : ∀ y : Q, Fintype {x : G // (x : G ⧸ P.1) = y ∧ x ^ P.1.index = 1} :=
    fun _ => Fintype.ofFinite _
  let proj : {x : G // x ^ P.1.index = 1} → Q := fun x => f x
  let e (y : Q) : {x // proj x = y} ≃ {x : G // (x : G ⧸ P.1) = y ∧ x ^ P.1.index = 1} :=
    { toFun := fun x => ⟨x.1, x.2, x.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := (Equiv.sigmaCongrRight e).symm.trans (Equiv.sigmaFiberEquiv proj)
  rw [← Nat.card_congr E, Nat.card_sigma]
  have ht : Nat.card T = P.1.relIndex C := by
    change Nat.card (C.map f) = _
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  have hT (y : Q) : (∃ g ∈ C, (g : G ⧸ P.1) = y) ↔ y ∈ T := Iff.rfl
  change (∑ y : Q, Nat.card {x : G // (x : G ⧸ P.1) = y ∧ x ^ P.1.index = 1}) = _
  calc
    _ = ∑ y : Q, if y ∈ T then 1 else Nat.card P := by
      apply Finset.sum_congr rfl
      intro y _
      rw [root_coset_card]
      exact if_congr (hT y) rfl rfl
    _ = _ := by
      let : Fintype {x : Q // x ∉ T} := Fintype.ofFinite _
      simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
      rw [← Fintype.card_subtype (fun y : Q => y ∈ T),
        ← Fintype.card_subtype (fun y : Q => y ∉ T), Fintype.card_subtype_compl]
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ht]
      rfl

private theorem center_of_root_dvd {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    [P.Normal] [IsCyclic P]
    (hd : Nat.card {x : G // x ^ P.1.index = 1} ∣ Nat.card G) :
    (P : Subgroup G) ≤ center G := by
  let C := centralizer (P.1 : Set G)
  let t := P.1.relIndex C
  let d := C.index
  let q := Nat.card P
  have hm : t * d = P.1.index := relIndex_mul_index P.le_centralizer
  have ht : 0 < t := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  have hdpos : 0 < d := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  by_cases hC : C = ⊤
  · exact centralizer_eq_top_iff_subset.mp hC
  have hdgt : 1 < d := by
    have hdne : d ≠ 1 := fun he => hC (Subgroup.index_eq_one.mp he)
    omega
  have hqgt : 1 < q := by
    have hqpos : 0 < q := Nat.card_pos
    suffices hne : q ≠ 1 by omega
    intro h1
    have hbot : P.1 = ⊥ := Subgroup.card_eq_one.mp h1
    exact hC (by simp [C, hbot])
  rw [root_total P] at hd
  change t + (P.1.index - t) * q ∣ Nat.card G at hd
  have hr : t + (P.1.index - t) * q = t * (1 + (d - 1) * q) := by
    rw [← hm, ← Nat.mul_sub_one]; ring
  rw [hr, ← P.1.card_mul_index, ← hm] at hd
  have hd' : (1 + (d - 1) * q) ∣ d * q := by
    apply Nat.dvd_of_mul_dvd_mul_left ht
    simpa [mul_comm, mul_left_comm, mul_assoc] using hd
  have hc : (1 + (d - 1) * q).Coprime q :=
    (Nat.coprime_add_mul_right_left 1 q (d - 1)).2 (Nat.coprime_one_left q)
  have hle := Nat.le_of_dvd hdpos (hc.dvd_of_dvd_mul_right hd')
  have hgt : d < 1 + (d - 1) * q := by
    have hh : (d - 1) * 1 < (d - 1) * q := Nat.mul_lt_mul_of_pos_left hqgt (by omega)
    omega
  omega

private def rootDivisibility (G : Type*) [Group G] : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ y : G,
    0 < Nat.card {x : G // x ^ n = y} → Nat.card {x : G // x ^ n = y} ∣ Nat.card G

private theorem cyclic_of_zgroup_identity_fibers [IsZGroup G]
    (h : ∀ n : ℕ, 0 < n → Nat.card {x : G // x ^ n = 1} ∣ Nat.card G) :
    IsCyclic G := by
  let A := commutator G
  have hcen : A ≤ center G := by
    let B := (center G).subgroupOf A
    suffices B.index = 1 by
      have hB := Subgroup.index_eq_one.mp this
      intro x hx
      exact show ⟨x,hx⟩ ∈ B from hB ▸ Subgroup.mem_top _
    by_contra hne
    obtain ⟨p, hp, hpB⟩ := Nat.exists_prime_and_dvd hne
    let := Fact.mk hp
    let P : Sylow p A := default
    let S := P.1.map A.subtype
    have hS : IsPGroup p S := P.isPGroup'.map A.subtype
    have hcop : (Nat.card A).Coprime A.index := IsZGroup.coprime_commutator_index G
    have hpA : p ∣ Nat.card A := hpB.trans B.index_dvd_card
    have hpAi : ¬ p ∣ A.index := fun hi =>
      hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpA hi)
    have hsi : ¬ p ∣ S.index := by
      have hrel : S.relIndex A = P.1.index := by
        change (S.subgroupOf A).index = _
        rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective A.subtype_injective]
      have hmul := relIndex_mul_index (show S ≤ A from Subgroup.map_subtype_le _)
      rw [hrel] at hmul
      exact hmul ▸ hp.not_dvd_mul P.not_dvd_index hpAi
    let R : Sylow p G := hS.toSylow hsi
    let : IsCyclic A := IsZGroup.isCyclic_commutator G
    let : P.1.Characteristic := P.characteristic_of_normal inferInstance
    let : S.Characteristic := inferInstanceAs (P.1.map A.subtype).Characteristic
    let : R.1.Normal := inferInstanceAs S.Normal
    have hcentral := center_of_root_dvd R (h _ R.1.index_ne_zero_of_finite.pos)
    have hPB : P.1 ≤ B := fun x hx =>
      hcentral (show (x : G) ∈ S from ⟨x,hx,rfl⟩)
    exact P.not_dvd_index (hpB.trans (Subgroup.index_dvd_of_le hPB))
  let := commGroupOfCyclicCenterQuotient Abelianization.of
    (by simpa [Abelianization.ker_of] using hcen)
  exact isCyclic_of_surjective Abelianization.equivOfComm.symm
    Abelianization.equivOfComm.symm.surjective

private theorem mersenne_dvd_iff {r N : ℕ} : (2 ^ r - 1 : ℕ) ∣ (2 ^ N - 1) ↔ r ∣ N := by
  rw [← Nat.gcd_eq_left_iff_dvd, Nat.pow_sub_one_gcd_pow_sub_one]
  have hp (n : ℕ) : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_pow _ _ (by decide)
  rw [← Nat.gcd_eq_left_iff_dvd]
  constructor
  · intro h
    apply Nat.pow_right_injective (a := 2) (by decide)
    change (2 : ℕ) ^ (r.gcd N) = 2 ^ r
    have := hp (r.gcd N)
    have := hp r
    omega
  · intro h
    rw [h]


/-- Lazorec's divisibility condition for all attainable nonempty images under positive powers. -/
def classD (G : Type*) [Group G] : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (L : Set G), L.Nonempty →
    let r := Nat.card {S : Set G // (fun x => x ^ n) '' S = L}
    0 < r → r ∣ Nat.card {S : Set G // S.Nonempty} ^ Nat.card L

private theorem card_nonempty_sets (α : Type*) [Finite α] :
    Nat.card { S : Set α // S.Nonempty } = 2 ^ Nat.card α - 1 := by
  classical
  let : Fintype α := Fintype.ofFinite _
  let : Fintype { S : Set α // S.Nonempty } := Fintype.ofFinite _
  let : Fintype { S : Set α // S = ∅ } := Fintype.ofFinite _
  let : Fintype { S : Set α // ¬S = ∅ } := Fintype.ofFinite _
  let e : { S : Set α // S.Nonempty } ≃ { S : Set α // ¬ S = ∅ } :=
    Equiv.subtypeEquivRight fun _ => Set.nonempty_iff_ne_empty
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_set, ← Nat.card_eq_fintype_card]

private def imageSetEquiv {α β : Type*} (f : α → β) (L : Set β) :
    {S : Set α // f '' S = L} ≃
      (∀ y : L, {T : Set {x : α // f x = y.1} // T.Nonempty}) where
  toFun S y :=
    ⟨{x | x.1 ∈ S.1}, by
      have hy : y.1 ∈ f '' S.1 := S.2.symm ▸ y.2
      obtain ⟨x,hx,hxy⟩ := hy
      exact ⟨⟨x,hxy⟩,hx⟩⟩
  invFun T :=
    ⟨{x | ∃ hx : f x ∈ L, (⟨x,rfl⟩ : {a : α // f a = f x}) ∈ (T ⟨f x,hx⟩).1}, by
      ext y
      constructor
      · rintro ⟨x, ⟨hx,_⟩, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x,hx⟩ := (T ⟨y,hy⟩).2
        refine ⟨x.1, ?_, x.2⟩
        obtain ⟨x,hxy⟩ := x
        change f x = y at hxy
        subst y
        exact ⟨hy,hx⟩⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    change (∃ hx : f x ∈ L, x ∈ S.1) ↔ x ∈ S.1
    exact ⟨fun h => h.2, fun h => ⟨S.2 ▸ Set.mem_image_of_mem f h,h⟩⟩
  right_inv T := by
    funext y
    apply Subtype.ext
    ext x
    obtain ⟨y,hy⟩ := y
    obtain ⟨x,hxy⟩ := x
    change (∃ hx : f x ∈ L,
      (⟨x,rfl⟩ : {a : α // f a = f x}) ∈ (T ⟨f x,hx⟩).1) ↔
      (⟨x,hxy⟩ : {a : α // f a = y}) ∈ (T ⟨y,hy⟩).1
    change f x = y at hxy
    subst y
    exact ⟨fun h => h.2, fun h => ⟨hy,h⟩⟩

private theorem card_image_sets {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (L : Set β) :
    letI : Fintype L := Fintype.ofFinite L
    Nat.card {S : Set α // f '' S = L} =
      ∏ y : L, (2 ^ Nat.card {x : α // f x = y.1} - 1) := by
  let : Fintype L := Fintype.ofFinite L
  let : ∀ y : L, Fintype {T : Set {x : α // f x = y.1} // T.Nonempty} :=
    fun _ => Fintype.ofFinite _
  rw [Nat.card_congr (imageSetEquiv f L), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [← Nat.card_eq_fintype_card, card_nonempty_sets]

private theorem classD_iff_rootDivisibility : classD G ↔ rootDivisibility G := by
  classical
  constructor
  · intro h n hn y hpos
    let R := {x : G // x ^ n = y}
    have hr : Nonempty R := Nat.card_pos_iff.mp hpos |>.1
    obtain ⟨r⟩ := hr
    let L : Set G := {y}
    let : Fintype L := Fintype.ofFinite L
    have hS : Nonempty {S : Set G // (fun x => x ^ n) '' S = L} :=
      ⟨⟨{r.1}, by simpa [L] using r.2⟩⟩
    have hposS : 0 < Nat.card {S : Set G // (fun x => x ^ n) '' S = L} := Nat.card_pos
    have hc := h n hn L (Set.singleton_nonempty y) hposS
    have hL : Nat.card L = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩, ⟨⟨y,rfl⟩⟩⟩
    have hprod : Nat.card {S : Set G // (fun x => x ^ n) '' S = L} = 2 ^ Nat.card R - 1 := by
      rw [card_image_sets]
      let a : L := ⟨y,rfl⟩
      have heq (z : L) : z = a := Subtype.ext z.2
      have : (Finset.univ : Finset L) = {a} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ _, fun z _ => heq z⟩
      rw [this, Finset.prod_singleton]
    change Nat.card {S : Set G // (fun x => x ^ n) '' S = L} ∣ _ at hc
    rw [hprod, hL, pow_one, card_nonempty_sets] at hc
    exact mersenne_dvd_iff.mp hc
  · intro h n hn L _
    change 0 < Nat.card {S : Set G // (fun x => x ^ n) '' S = L} → _
    intro hpos
    have hS : Nonempty {S : Set G // (fun x => x ^ n) '' S = L} := Nat.card_pos_iff.mp hpos |>.1
    let : Fintype L := Fintype.ofFinite L
    rw [card_image_sets, card_nonempty_sets, Nat.card_eq_fintype_card (α := L), ← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro y _
    obtain ⟨S⟩ := hS
    have hy : y.1 ∈ (fun x : G => x ^ n) '' S.1 := S.2.symm ▸ y.2
    obtain ⟨x,_,hx⟩ := hy
    have : Nonempty {x : G // x ^ n = y.1} := ⟨⟨x,hx⟩⟩
    exact mersenne_dvd_iff.mpr (h n hn y Nat.card_pos)

private theorem rootDivisibility_of_comm (G : Type*) [CommGroup G] [Finite G] :
    rootDivisibility G := by
  intro n _ y hpos
  let F := powMonoidHom (α := G) n
  let R := {x : G // x ^ n = y}
  have hr : Nonempty R := Nat.card_pos_iff.mp hpos |>.1
  obtain ⟨r⟩ := hr
  have hr : F r = y := r.2
  let e : R ≃ F.ker :=
    { toFun := fun x => ⟨(x : G) / r, by
        change F ((x : G) / r) = 1
        rw [map_div, hr]
        change (x : G) ^ n / y = 1
        rw [x.2, div_self']⟩
      invFun := fun k => ⟨(k : G) * r, by
        change F ((k : G) * r) = y
        rw [map_mul, k.2, one_mul, hr]⟩
      left_inv := fun _ => Subtype.ext (div_mul_cancel _ _)
      right_inv := fun _ => Subtype.ext (mul_div_cancel_right _ _) }
  change Nat.card R ∣ Nat.card G
  rw [Nat.card_congr e]
  exact F.ker.card_subgroup_dvd_card

private theorem singleton_failure_of_not_isCyclic [IsZGroup G] (hc : ¬ IsCyclic G) :
    ∃ n : ℕ, 0 < n ∧
      0 < Nat.card {S : Set G // (fun x => x ^ n) '' S = {1}} ∧
      ¬ Nat.card {S : Set G // (fun x => x ^ n) '' S = {1}} ∣
        Nat.card {S : Set G // S.Nonempty} := by
  classical
  have hfailure := mt (cyclic_of_zgroup_identity_fibers (G := G)) hc
  push Not at hfailure
  obtain ⟨n, hn, hd⟩ := hfailure
  let L : Set G := {1}
  let : Fintype L := Fintype.ofFinite L
  let a : L := ⟨1, rfl⟩
  have hS : Nonempty {S : Set G // (fun x => x ^ n) '' S = L} :=
    ⟨⟨{1}, by simp [L]⟩⟩
  refine ⟨n, hn, Nat.card_pos, ?_⟩
  change ¬ Nat.card {S : Set G // (fun x => x ^ n) '' S = L} ∣ _
  rw [card_image_sets, card_nonempty_sets]
  have hL : (Finset.univ : Finset L) = {a} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_univ _, fun y _ => Subtype.ext y.2⟩
  rw [hL, Finset.prod_singleton, mersenne_dvd_iff]
  exact hd

/-- A finite group with cyclic Sylow subgroups belongs to Lazorec's class D exactly when cyclic. -/
theorem classD_iff_cyclic_of_zgroup [IsZGroup G] : classD G ↔ IsCyclic G := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨n, hn, hpos, hfail⟩ := singleton_failure_of_not_isCyclic hc
    have hL : Nat.card ({1} : Set G) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩, ⟨⟨1, rfl⟩⟩⟩
    have hdiv := h n hn {1} (Set.singleton_nonempty 1) hpos
    exact hfail (by simpa only [hL, pow_one] using hdiv)
  · intro hc
    rw [classD_iff_rootDivisibility]
    let : IsCyclic G := hc
    let : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
    exact rootDivisibility_of_comm G

end LazorecSecond
