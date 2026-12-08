/- GID: D5/S3/FiniteGroups/StructureGraphs/PrimeIndexHamiltonicityRefutation
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/StructureGraphs/PrimeIndexHamiltonicityRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/FiniteGroups/StructureGraphs/PrimeIndexHamiltonicityRefutation.claim; result=D5/S3/FiniteGroups/StructureGraphs/PrimeIndexHamiltonicityRefutation.result; claim=D5/S3/FiniteGroups/StructureGraphs/PrimeIndexHamiltonicityRefutation.claim
   digest: Both Manna–Mandal bounds can hold for nontrivial odd nilpotent groups without Hamiltonicity. -/

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.NormNum

/-! # Prime-index element graphs and Hamiltonicity

Pallabi Manna and Santanu Mandal, *On the prime index elements graph of finite groups*,
arXiv:2611.27642v1, Problem 7.10, first question.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MannaMandal
/-- On deleting a nonempty vertex set from a Hamiltonian graph, any surjective coloring
that is constant along surviving edges uses at most as many colors as deleted vertices. -/
private theorem card_colors_le_deleted_of_isHamiltonian {V C : Type*}
    [Fintype V] [DecidableEq V] [Fintype C]
    (G : SimpleGraph V) (deleted : Finset V) (color : {v : V // v ∉ deleted} → C)
    (hG : G.IsHamiltonian) (hdeleted : deleted.Nonempty)
    (hsurj : Function.Surjective color)
    (hconst : ∀ u v : {w : V // w ∉ deleted}, G.Adj u.val v.val → color u = color v) :
    Fintype.card C ≤ deleted.card := by
  classical
  obtain ⟨start, hstart⟩ := hdeleted
  -- Start the Hamiltonian path at a deleted vertex.
  obtain ⟨finish, path, hpath⟩ : ∃ finish, ∃ path : G.Walk start finish, path.IsHamiltonian := by
    by_cases hcard : Fintype.card V = 1
    · let _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      exact ⟨start, .nil, .of_subsingleton⟩
    · obtain ⟨v, cycle, hcycle⟩ := hG hcard
      let rotated := cycle.rotate start (hcycle.mem_support start)
      have hrotated : rotated.IsHamiltonianCycle := hcycle.rotate _
      exact ⟨_, rotated.dropLast, hrotated.isHamiltonian_dropLast⟩
  let pathColor (i : ℕ) : Option C :=
    if hi : path.getVert i ∉ deleted then some (color ⟨_, hi⟩) else none
  have occurs (c : C) : ∃ i, i < path.support.length ∧ pathColor i = some c := by
    obtain ⟨v, hv⟩ := hsurj c
    obtain ⟨i, hi⟩ := hpath.getVertEquiv.surjective v.val
    change path.getVert i.val = v.val at hi
    have hsurv : path.getVert i.val ∉ deleted := hi.symm ▸ v.property
    have hv' : (⟨path.getVert i.val, hsurv⟩ : {w : V // w ∉ deleted}) = v := Subtype.ext hi
    exact ⟨i.val, i.isLt, by simp [pathColor, hsurv, hv', hv]⟩
  let first (c : C) : ℕ := Nat.find (occurs c)
  have first_spec (c : C) : first c < path.support.length ∧ pathColor (first c) = some c :=
    Nat.find_spec (occurs c)
  have first_pos (c : C) : 0 < first c := by
    by_contra! hc
    have hc0 : first c = 0 := Nat.eq_zero_of_le_zero hc
    simpa [hc0, pathColor, path.getVert_zero, hstart] using (first_spec c).2
  -- The predecessor of the first occurrence of a color must be deleted.
  have pred_deleted (c : C) : path.getVert (first c - 1) ∈ deleted := by
    by_contra hsurv
    have hpos := first_pos c
    have hbound := (first_spec c).1
    have hpred : first c - 1 < first c := by omega
    have hsucc : first c - 1 + 1 = first c := by omega
    have hstep : first c - 1 < path.length := by
      rw [SimpleGraph.Walk.length_support] at hbound
      omega
    have hsurv' : path.getVert (first c) ∉ deleted := by
      intro h
      simpa [pathColor, h] using (first_spec c).2
    have hc : color ⟨path.getVert (first c), hsurv'⟩ = c := by
      simpa [pathColor, hsurv'] using (first_spec c).2
    have hadj := path.adj_getVert_succ hstep
    rw [hsucc] at hadj
    have heq := hconst ⟨_, hsurv⟩ ⟨_, hsurv'⟩ hadj
    have hprev : pathColor (first c - 1) = some c := by
      simp [pathColor, hsurv, heq, hc]
    exact Nat.find_min (occurs c) hpred ⟨hpred.trans (first_spec c).1, hprev⟩
  let before (c : C) : deleted := ⟨path.getVert (first c - 1), pred_deleted c⟩
  have before_injective : Function.Injective before := by
    intro a b hab
    have pred_lt (c : C) : first c - 1 < path.support.length :=
      (Nat.sub_le (first c) 1).trans_lt (first_spec c).1
    have hindex : (⟨first a - 1, pred_lt a⟩ : Fin path.support.length) =
        ⟨first b - 1, pred_lt b⟩ :=
      hpath.getVertEquiv.injective (congrArg Subtype.val hab)
    have hpred : first a - 1 = first b - 1 := congrArg Fin.val hindex
    have hfirst : first a = first b := by
      have ha := first_pos a
      have hb := first_pos b
      omega
    exact Option.some.inj ((first_spec a).2.symm.trans (hfirst.symm ▸ (first_spec b).2))
  simpa using Fintype.card_le_of_injective before before_injective

private abbrev MannaP3 := Multiplicative (Fin 4 → ZMod 3)
private abbrev MannaP5 := Multiplicative (Fin 2 → ZMod 5)
private abbrev MannaK := MannaP3 × MannaP5

/-- The subgroups of order `p` in a group. -/
abbrev PrimeOrderSubgroups (p : ℕ) (P : Type*) [Group P] :=
  { A : Subgroup P // Nat.card A = p }

/-- The number of order-`p` subgroups, denoted by `Nₚ(P)` in Theorem 7.6. -/
noncomputable def orderPSubgroupCount (p : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card (PrimeOrderSubgroups p G)

/-- The number of cyclic supergroups in which `C` is a maximal proper subgroup. -/
noncomputable def cyclicChildCount {G : Type*} [Group G] (C : Subgroup G) : ℕ :=
  Nat.card {D : Subgroup G // IsCyclic D ∧ C ⋖ D}

private theorem vectorCard (p n : ℕ) [NeZero p] :
    Nat.card (Multiplicative (Fin n → ZMod p)) = p ^ n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]

private theorem vectorPow {p n : ℕ} (x : Multiplicative (Fin n → ZMod p)) :
    x ^ p = 1 := by
  change p • x.toAdd = 0
  funext i
  change p • x.toAdd i = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem mannaK_card : Nat.card MannaK = 2025 := by
  rw [Nat.card_prod, vectorCard, vectorCard]
  decide

private theorem mannaK_odd : Odd (Nat.card MannaK) := by
  rw [mannaK_card]
  exact ⟨1012, rfl⟩

private theorem mannaK_nilpotent : Group.IsNilpotent MannaK := inferInstance

private theorem sylowProjectionEqOne {G H : Type*} [Group G] [Group H]
    {p q : ℕ} (P : Sylow p G) (f : G →* H) (hq : ∀ y : H, y ^ q = 1)
    (hcop : p.Coprime q) (x : P) :
    f (x : G) = 1 := by
  obtain ⟨n, hn⟩ := P.isPGroup' x
  have hambient : (x : G) ^ p ^ n = 1 := congrArg Subtype.val hn
  have hpower : (f (x : G)) ^ p ^ n = 1 := by
    rw [← map_pow, hambient, map_one]
  exact orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes (hcop.pow_left n)
    (orderOf_dvd_of_pow_eq_one hpower) (orderOf_dvd_of_pow_eq_one (hq _))

private theorem sylow3_eq (P : Sylow 3 MannaK) :
    (P : Subgroup MannaK) = (⊤ : Subgroup MannaP3).prod (⊥ : Subgroup MannaP5) := by
  refine (P.is_maximal' ?_ ?_).symm
  · intro x
    refine ⟨1, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact vectorPow (x : MannaK).1
    · have hx := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp x.property).2
      change (x : MannaK).2 ^ (3 ^ 1) = 1
      rw [hx, one_pow]
  · intro x hx
    exact Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr
      (sylowProjectionEqOne P (MonoidHom.snd _ _) vectorPow (by decide) ⟨x, hx⟩)⟩

private theorem sylow5_eq (P : Sylow 5 MannaK) :
    (P : Subgroup MannaK) = (⊥ : Subgroup MannaP3).prod (⊤ : Subgroup MannaP5) := by
  refine (P.is_maximal' ?_ ?_).symm
  · intro x
    refine ⟨1, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have hx := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp x.property).1
      change (x : MannaK).1 ^ (5 ^ 1) = 1
      rw [hx, one_pow]
    · exact vectorPow (x : MannaK).2
  · intro x hx
    exact Subgroup.mem_prod.mpr ⟨Subgroup.mem_bot.mpr
      (sylowProjectionEqOne P (MonoidHom.fst _ _) vectorPow (by decide) ⟨x, hx⟩),
      Subgroup.mem_top _⟩

private theorem sylow3_pow (P : Sylow 3 MannaK) (x : P) : x ^ 3 = 1 := by
  have hx : (x : MannaK).2 = 1 := by
    have hm : (x : MannaK) ∈ (P : Subgroup MannaK) := x.property
    rw [sylow3_eq P] at hm
    exact Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hm).2
  apply Subtype.ext (Prod.ext (vectorPow (x : MannaK).1) ?_)
  change (x : MannaK).2 ^ 3 = 1
  rw [hx, one_pow]

private theorem sylow5_pow (P : Sylow 5 MannaK) (x : P) : x ^ 5 = 1 := by
  have hx : (x : MannaK).1 = 1 := by
    have hm : (x : MannaK) ∈ (P : Subgroup MannaK) := x.property
    rw [sylow5_eq P] at hm
    exact Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hm).1
  apply Subtype.ext (Prod.ext ?_ (vectorPow (x : MannaK).2))
  change (x : MannaK).1 ^ 5 = 1
  rw [hx, one_pow]

private theorem subgroupProdCard {G H : Type*} [Group G] [Group H]
    (A : Subgroup G) (B : Subgroup H) : Nat.card (A.prod B) = Nat.card A * Nat.card B :=
  (Nat.card_congr (Subgroup.prodEquiv A B).toEquiv).trans (Nat.card_prod _ _)

private theorem orderOf_eq_prime_of_pow_eq_one {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) {x : G} (hx : x ^ p = 1) (hne : x ≠ 1) : orderOf x = p := by
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hx) with h | h
  · exact (hne (orderOf_eq_one_iff.mp h)).elim
  · exact h

private theorem cardNonidentity (G : Type*) [Group G] [Finite G] :
    Nat.card {x : G // x ≠ 1} = Nat.card G - 1 := by
  classical
  let := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-- Each order-`p` subgroup has exactly `p - 1` nonidentity generators. -/
private theorem orderPSubgroupCount_mul {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hpow : ∀ x : G, x ^ p = 1) :
    orderPSubgroupCount p G * (p - 1) = Nat.card G - 1 := by
  classical
  let Lines := PrimeOrderSubgroups p G
  let Vectors := {x : G // x ≠ 1}
  let line (x : Vectors) : Lines :=
    ⟨Subgroup.zpowers x.val, (Nat.card_zpowers x.val).trans
      (orderOf_eq_prime_of_pow_eq_one hp (hpow x.val) x.property)⟩
  have line_eq (H : Lines) (x : Vectors) (hx : x.val ∈ H.val) : line x = H := by
    apply Subtype.ext
    have hle : Subgroup.zpowers x.val ≤ H.val := Subgroup.zpowers_le.mpr hx
    by_contra hne
    have hlt := Subgroup.card_lt_of_lt (lt_of_le_of_ne hle hne)
    change Nat.card (line x).val < Nat.card H.val at hlt
    rw [(line x).property, H.property] at hlt
    exact (Nat.lt_irrefl p) hlt
  let fiberEquiv (H : Lines) : {x : Vectors // line x = H} ≃ {y : H.val // y ≠ 1} :=
    { toFun := fun x =>
        ⟨⟨x.val.val, by
          have hx : x.val.val ∈ (line x.val).val := Subgroup.mem_zpowers _
          exact (congrArg (fun L : Lines => x.val.val ∈ L.val) x.property).mp hx⟩, fun h => x.val.property (congrArg Subtype.val h)⟩
      invFun := fun y =>
        ⟨⟨y.val.val, fun h => y.property (Subtype.ext h)⟩,
          line_eq H _ y.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have fiber_card (H : Lines) : Nat.card {x : Vectors // line x = H} = p - 1 :=
    (Nat.card_congr (fiberEquiv H)).trans ((cardNonidentity H.val).trans
      (congrArg (· - 1) H.property))
  let : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let : Fintype Lines := Fintype.ofFinite Lines
  calc
    orderPSubgroupCount p G * (p - 1) = ∑ _H : Lines, (p - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
      congr 1
      exact Nat.card_eq_fintype_card
    _ = ∑ H : Lines, Nat.card {x : Vectors // line x = H} :=
      Finset.sum_congr rfl fun H _ => (fiber_card H).symm
    _ = Nat.card (Σ H : Lines, {x : Vectors // line x = H}) := Nat.card_sigma.symm
    _ = Nat.card G - 1 :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv line)).trans (cardNonidentity G)

private theorem cyclicSubgroupCard {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hpow : ∀ x : G, x ^ p = 1) (C : Subgroup G)
    (hC : C ≠ ⊥) (hcyc : IsCyclic C) : Nat.card C = p := by
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hdiv : orderOf x ∣ p :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (hpow (x : G)))
  rcases (Nat.dvd_prime hp).mp hdiv with h | h
  · exact (hC (C.eq_bot_of_card_eq (hx.symm.trans h))).elim
  · exact hx.symm.trans h

private theorem cyclicChildCount_eq_zero {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hpow : ∀ x : G, x ^ p = 1) (C : Subgroup G)
    (hC : C ≠ ⊥) (hcyc : IsCyclic C) : cyclicChildCount C = 0 := by
  let : IsEmpty {D : Subgroup G // IsCyclic D ∧ C ⋖ D} :=
    ⟨fun D => by
      have hlt := Subgroup.card_lt_of_lt D.property.2.lt
      have hD : D.val ≠ ⊥ := ne_bot_of_gt (bot_le.trans_lt D.property.2.lt)
      rw [cyclicSubgroupCard hp hpow C hC hcyc,
        cyclicSubgroupCard hp hpow D.val hD D.property.1] at hlt
      exact (Nat.lt_irrefl p) hlt⟩
  simp [cyclicChildCount]

private theorem mannaK_sylow3 (P : Sylow 3 MannaK) :
    Nat.card P = 81 ∧ orderPSubgroupCount 3 P = 40 ∧
      2 * (Nat.card MannaK / Nat.card P) = 50 := by
  have hcard : Nat.card P = 81 := by
    rw [sylow3_eq, subgroupProdCard, Subgroup.card_top, Subgroup.card_bot, vectorCard]
    decide
  have hcount : orderPSubgroupCount 3 P * (3 - 1) = Nat.card P - 1 :=
    orderPSubgroupCount_mul Nat.prime_three (sylow3_pow P)
  rw [hcard] at hcount
  exact ⟨hcard, by omega, by norm_num [mannaK_card, hcard]⟩

private theorem mannaK_sylow5 (P : Sylow 5 MannaK) :
    Nat.card P = 25 ∧ orderPSubgroupCount 5 P = 6 ∧
      2 * (Nat.card MannaK / Nat.card P) = 162 := by
  have hcard : Nat.card P = 25 := by
    rw [sylow5_eq, subgroupProdCard, Subgroup.card_top, Subgroup.card_bot, vectorCard]
    decide
  have hcount : orderPSubgroupCount 5 P * (5 - 1) = Nat.card P - 1 :=
    orderPSubgroupCount_mul (by decide : Nat.Prime 5) (sylow5_pow P)
  rw [hcard] at hcount
  exact ⟨hcard, by omega, by norm_num [mannaK_card, hcard]⟩

private theorem prime_eq_three_or_five {p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ Nat.card MannaK) : p = 3 ∨ p = 5 := by
  have h : p ∣ 2025 := mannaK_card ▸ hdiv
  change p ∣ 3 ^ 4 * 5 ^ 2 at h
  rcases hp.dvd_mul.mp h with h3 | h5
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow h3))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      (hp.dvd_of_dvd_pow h5))

private theorem mannaK_sylowCyclicChildCount (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card MannaK) (P : Sylow p MannaK)
    (C : Subgroup P) (hC : C ≠ ⊥) (hcyc : IsCyclic C) :
    cyclicChildCount C = 0 := by
  rcases prime_eq_three_or_five Fact.out hp with rfl | rfl
  · exact cyclicChildCount_eq_zero Fact.out (sylow3_pow P) C hC hcyc
  · exact cyclicChildCount_eq_zero Fact.out (sylow5_pow P) C hC hcyc

private theorem mannaK_sylow_H1_H2 (p : ℕ) [Fact p.Prime]
    (hp : p ∣ Nat.card MannaK) (P : Sylow p MannaK) :
    orderPSubgroupCount p P ≤ 2 * (Nat.card MannaK / Nat.card P) ∧
      ∀ C : Subgroup P, C ≠ ⊥ → IsCyclic C →
        cyclicChildCount C ≤
          2 * (Nat.card C).totient * (Nat.card MannaK / Nat.card P) - 1 := by
  constructor
  · rcases prime_eq_three_or_five Fact.out hp with rfl | rfl
    · obtain ⟨_, hc, hcap⟩ := mannaK_sylow3 P
      rw [hc, hcap]
      decide
    · obtain ⟨_, hc, hcap⟩ := mannaK_sylow5 P
      rw [hc, hcap]
      decide
  · intro C hC hcyc
    rw [mannaK_sylowCyclicChildCount p hp P C hC hcyc]
    have hindex : 0 < Nat.card MannaK / Nat.card P :=
      Nat.div_pos (P : Subgroup MannaK).card_le_card_group Nat.card_pos
    have htotient : 0 < (Nat.card C).totient := Nat.totient_pos.mpr Nat.card_pos
    have hcapacity : 1 ≤ 2 * (Nat.card C).totient * (Nat.card MannaK / Nat.card P) :=
      Nat.mul_pos (Nat.mul_pos (by decide) htotient) hindex
    exact Nat.le_sub_of_add_le (by simpa using hcapacity)

/-- The prime index elements graph of Manna–Mandal, Definition 1.1.
The smaller cyclic subgroup is the first argument of `Subgroup.relIndex`. -/
def primeIndexGraph (H : Type*) [Group H] : SimpleGraph H where
  Adj g h :=
    (Subgroup.zpowers g < Subgroup.zpowers h ∧
      Nat.Prime ((Subgroup.zpowers g).relIndex (Subgroup.zpowers h))) ∨
    (Subgroup.zpowers h < Subgroup.zpowers g ∧
      Nat.Prime ((Subgroup.zpowers h).relIndex (Subgroup.zpowers g)))
  symm.symm _ _ := Or.symm
  loopless.irrefl g := by simp

private def productCut {P Q R : Type*} [Group P] [Group Q] : Set ((P × Q) × R) :=
  {x | x.1.1 = 1 ∨ x.1.2 = 1}

private theorem card_productCut {P Q R : Type*} [Group P] [Group Q]
    [Fintype P] [Fintype Q] [Fintype R] :
    Nat.card (productCut (P := P) (Q := Q) (R := R)) =
      Nat.card R * (Nat.card P + Nat.card Q - 1) := by
  classical
  let e : {x : P × Q // x.1 = (1 : P) ∨ x.2 = (1 : Q)} ≃
      Q ⊕ {x : P // x ≠ 1} := {
    toFun := fun x => if h : x.val.1 = 1 then .inl x.val.2 else .inr ⟨x.val.1, h⟩
    invFun := fun x => x.elim (fun y => ⟨(1, y), Or.inl rfl⟩)
      (fun y => ⟨(y.val, 1), Or.inr rfl⟩)
    left_inv := by
      intro ⟨⟨x, y⟩, hxy⟩
      by_cases hx : x = 1
      · subst x
        simp
      · have hy : y = 1 := hxy.resolve_left hx
        subst y
        simp [hx]
    right_inv := by
      intro x
      cases x with
      | inl y => simp
      | inr y => simp [y.property] }
  change Nat.card {x : (P × Q) × R // x.1.1 = 1 ∨ x.1.2 = 1} = _
  rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd.trans
    (Equiv.prodCongr e (Equiv.refl R))), Nat.card_prod, Nat.card_sum, cardNonidentity, mul_comm]
  have hpos : 0 < Nat.card P := Nat.card_pos
  congr 1
  omega

private theorem exists_primeOrderSubgroup_le_zpowers {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) {x : P} (hx : x ≠ 1) :
    ∃ A : PrimeOrderSubgroups p P, A.val ≤ Subgroup.zpowers x := by
  have hdvd : p ∣ Nat.card (Subgroup.zpowers x) := by
    rw [Nat.card_zpowers]
    exact hP.dvd_orderOf hx
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hdvd
  refine ⟨⟨Subgroup.zpowers (y : P), ?_⟩, Subgroup.zpowers_le_of_mem y.property⟩
  rw [Nat.card_zpowers]
  exact (Subgroup.orderOf_coe y).trans hy

private theorem primeOrderSubgroup_unique {P : Type*} [Group P] [Finite P]
    {p : ℕ} {x : P} {A B : PrimeOrderSubgroups p P}
    (hA : A.val ≤ Subgroup.zpowers x) (hB : B.val ≤ Subgroup.zpowers x) : A = B := by
  have hcardA := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv
  have hcardB := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB).toEquiv
  have heq : A.val.subgroupOf (Subgroup.zpowers x) = B.val.subgroupOf (Subgroup.zpowers x) :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (hcardA.trans (A.property.trans
      (B.property.symm.trans hcardB.symm)))
  apply Subtype.ext
  simpa only [inf_eq_left.mpr hA, inf_eq_left.mpr hB] using Subgroup.subgroupOf_inj.mp heq

private noncomputable def primeOrderLabel {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) {x : P} (hx : x ≠ 1) :
    PrimeOrderSubgroups p P :=
  (exists_primeOrderSubgroup_le_zpowers hP hx).choose

private theorem primeOrderLabel_le {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) {x : P} (hx : x ≠ 1) :
    (primeOrderLabel hP hx).val ≤ Subgroup.zpowers x :=
  (exists_primeOrderSubgroup_le_zpowers hP hx).choose_spec

private theorem primeOrderLabel_surjective {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) :
    Function.Surjective (fun x : {x : P // x ≠ 1} => primeOrderLabel hP x.property) := by
  intro A
  have : Fact (Nat.card A.val).Prime := ⟨A.property.symm ▸ Fact.out⟩
  have : IsCyclic A.val := isCyclic_of_prime_card rfl
  obtain ⟨x, hx⟩ := A.val.isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
  have hxne : x ≠ 1 := by
    intro h
    have hc := A.property
    rw [← hx, h, Nat.card_zpowers, orderOf_one] at hc
    exact (Fact.out : p.Prime).ne_one hc.symm
  exact ⟨⟨x, hxne⟩, primeOrderSubgroup_unique (primeOrderLabel_le hP hxne) hx.ge⟩

private theorem primeOrderLabel_eq_of_le {G P : Type*} [Group G] [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (f : G →* P) {x y : G}
    (hx : f x ≠ 1) (hy : f y ≠ 1) (h : Subgroup.zpowers x ≤ Subgroup.zpowers y) :
    primeOrderLabel hP hx = primeOrderLabel hP hy := by
  have hle : Subgroup.zpowers (f x) ≤ Subgroup.zpowers (f y) := by
    simpa only [MonoidHom.map_zpowers] using Subgroup.map_mono (f := f) h
  exact primeOrderSubgroup_unique ((primeOrderLabel_le hP hx).trans hle) (primeOrderLabel_le hP hy)

/-- A Hamiltonian prime-index graph has at least as many vertices with a trivial selected
coordinate as there are pairs of prime-order subgroups of the two prime-power factors. -/
private theorem product_cut_bound {P Q R : Type*} [Group P] [Group Q] [Group R]
    [Fintype P] [Fintype Q] [Fintype R] [DecidableEq ((P × Q) × R)]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hP : IsPGroup p P) (hQ : IsPGroup q Q)
    (hG : (primeIndexGraph ((P × Q) × R)).IsHamiltonian) :
    Nat.card (PrimeOrderSubgroups p P) * Nat.card (PrimeOrderSubgroups q Q) ≤
      Nat.card R * (Nat.card P + Nat.card Q - 1) := by
  classical
  let cut := productCut (P := P) (Q := Q) (R := R)
  let deleted := cut.toFinset
  have hd (x : (P × Q) × R) : x ∈ deleted ↔ x.1.1 = 1 ∨ x.1.2 = 1 := Set.mem_toFinset
  have hdeleted : deleted.Nonempty := ⟨1, (hd 1).mpr (Or.inl rfl)⟩
  have hs (x : {x // x ∉ deleted}) : x.val.1.1 ≠ 1 ∧ x.val.1.2 ≠ 1 :=
    not_or.mp (fun h => x.property ((hd x.val).mpr h))
  let color (x : {x // x ∉ deleted}) :
      PrimeOrderSubgroups p P × PrimeOrderSubgroups q Q :=
    (primeOrderLabel hP (hs x).1, primeOrderLabel hQ (hs x).2)
  have hsurj : Function.Surjective color := by
    intro A
    obtain ⟨x, hx⟩ := primeOrderLabel_surjective hP A.1
    obtain ⟨y, hy⟩ := primeOrderLabel_surjective hQ A.2
    refine ⟨⟨((x.val, y.val), 1), ?_⟩, ?_⟩
    · exact fun h => ((hd _).mp h).elim x.property y.property
    · exact Prod.ext hx hy
  let f := (MonoidHom.fst P Q).comp (MonoidHom.fst (P × Q) R)
  let g := (MonoidHom.snd P Q).comp (MonoidHom.fst (P × Q) R)
  have hle (x y : {x // x ∉ deleted}) (h : Subgroup.zpowers x.val ≤ Subgroup.zpowers y.val) :
      color x = color y :=
    Prod.ext (primeOrderLabel_eq_of_le hP f (hs x).1 (hs y).1 h)
      (primeOrderLabel_eq_of_le hQ g (hs x).2 (hs y).2 h)
  have hconst (x y : {x // x ∉ deleted}) (h : (primeIndexGraph _).Adj x.val y.val) :
      color x = color y :=
    h.elim (fun h => hle x y h.1.le) (fun h => (hle y x h.1.le).symm)
  let : Fintype (PrimeOrderSubgroups p P × PrimeOrderSubgroups q Q) := Fintype.ofFinite _
  have hc := card_colors_le_deleted_of_isHamiltonian _ deleted color hG hdeleted hsurj hconst
  have hdcard : deleted.card = Nat.card cut :=
    (Set.toFinset_card cut).trans Nat.card_eq_fintype_card.symm
  rw [hdcard] at hc
  change _ ≤ Nat.card (productCut (P := P) (Q := Q) (R := R)) at hc
  rw [card_productCut] at hc
  rwa [← Nat.card_prod, Nat.card_eq_fintype_card]

/-- Conditions (H1) and (H2) in Theorem 7.6 for every prime divisor. -/
def sylowBounds (K : Type*) [Group K] : Prop :=
  ∀ (p : ℕ), p.Prime → p ∣ Nat.card K → ∀ S : Sylow p K,
    orderPSubgroupCount p S ≤ 2 * (Nat.card K / Nat.card S) ∧
    ∀ C : Subgroup S, C ≠ ⊥ → IsCyclic C →
      cyclicChildCount C ≤
        2 * Nat.totient (Nat.card C) * (Nat.card K / Nat.card S) - 1

/-- The sufficiency question from Problem 7.10 restricted to nontrivial `K`. -/
def claim : Prop :=
  ∀ (K : Type) [Group K] [Fintype K],
    Group.IsNilpotent K → Odd (Nat.card K) → 1 < Nat.card K → sylowBounds K →
      let _ : DecidableEq K := Classical.decEq K
      (primeIndexGraph (K × Multiplicative (ZMod 2))).IsHamiltonian

/-- The elementary-abelian product satisfies both bounds but violates the product cut. -/
theorem result : ¬ claim := by
  intro hclaim
  have hbound : sylowBounds MannaK := by
    intro p hp hdiv P
    let : Fact p.Prime := ⟨hp⟩
    exact mannaK_sylow_H1_H2 p hdiv P
  have hnontrivial : 1 < Nat.card MannaK := by
    rw [mannaK_card]
    decide
  let : DecidableEq MannaK := Classical.decEq MannaK
  have hham : (primeIndexGraph (MannaK × Multiplicative (ZMod 2))).IsHamiltonian :=
    hclaim MannaK mannaK_nilpotent mannaK_odd hnontrivial hbound
  have hcard3 : Nat.card MannaP3 = 81 := vectorCard 3 4
  have hcard5 : Nat.card MannaP5 = 25 := vectorCard 5 2
  have hcount3 : Nat.card (PrimeOrderSubgroups 3 MannaP3) = 40 := by
    have h := orderPSubgroupCount_mul Nat.prime_three (G := MannaP3) vectorPow
    change Nat.card (PrimeOrderSubgroups 3 MannaP3) * (3 - 1) = Nat.card MannaP3 - 1 at h
    rw [hcard3] at h
    omega
  have hcount5 : Nat.card (PrimeOrderSubgroups 5 MannaP5) = 6 := by
    have h := orderPSubgroupCount_mul (by decide : Nat.Prime 5) (G := MannaP5) vectorPow
    change Nat.card (PrimeOrderSubgroups 5 MannaP5) * (5 - 1) = Nat.card MannaP5 - 1 at h
    rw [hcard5] at h
    omega
  have hcard2 : Nat.card (Multiplicative (ZMod 2)) = 2 := Nat.card_zmod 2
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := product_cut_bound (IsPGroup.of_card (p := 3) (n := 4) hcard3)
    (IsPGroup.of_card (p := 5) (n := 2) hcard5) hham
  rw [hcount3, hcount5, hcard2, hcard3, hcard5] at h
  omega

end MannaMandal
