/- GID: D5/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/Frobenius/SubgroupPowerDivisibility
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Power-map divisibility for conjugation-invariant targets. -/

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Power-map divisibility for invariant subsets of finite groups

Frobenius (1903), §§1–4, DOI 10.3931/e-rara-18876, proves the
centralizer root-count theorem and its full-group invariant-subset form.

For a subgroup acting by conjugation, each orbit contributes its size
times the common root count of its elements. The stabilizer injects into
the ambient centralizer. Applying the resulting divisibility with the
normalizer of a subgroup answers Lazorec (2026), §2 after Lemma 2.1,
DOI 10.1007/s13366-026-00844-y.

The orbit contribution and cyclic-root partition are live proof steps.
The subgroup conclusion applies the invariant-subset theorem to its own
normalizer action. Direct frozen D5 dependencies are empty.
-/

namespace SubgroupPowerDivisibility

open scoped BigOperators
open MulAction
noncomputable section

variable {G : Type*} [Group G] [Finite G]

private abbrev roots (n : ℕ) (l : G) := {x : G // x ^ n = l}

private def rootCount (n : ℕ) (l : G) : ℕ := Nat.card (roots n l)

private def FrobeniusInput (G : Type*) [Group G] [Finite G] (n : ℕ) : Prop :=
  ∀ l : G, n.gcd (Nat.card (Subgroup.centralizer ({l} : Set G))) ∣ rootCount n l

omit [Finite G] in
private theorem rootCount_conj (n : ℕ) (g l : G) :
    rootCount n (g * l * g⁻¹) = rootCount n l := by
  apply Eq.symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (MulAut.conj g).toEquiv
  intro x
  change x ^ n = l ↔ MulAut.conj g x ^ n = g * l * g⁻¹
  rw [← map_pow, ← MulAut.conj_apply g l]
  exact (MulAut.conj g).injective.eq_iff.symm

/-- The count of roots with target in S is the sum of all its fibers. -/
private theorem preimage_card_eq_sum (n : ℕ) (S : Set G) [Fintype S] :
    Nat.card {x : G // x ^ n ∈ S} = ∑ l : S, rootCount n (l : G) := by
  classical
  let e : {x : G // x ^ n ∈ S} ≃ Σ l : S, roots n (l : G) :=
    { toFun := fun x => ⟨⟨x.1 ^ n, x.2⟩, ⟨x.1, rfl⟩⟩
      invFun := fun x => ⟨x.2.1, x.2.2.symm ▸ x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨l, hl⟩, ⟨x, hx⟩⟩ => by
        change x ^ n = l at hx
        subst l
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  rfl

/-- Every conjugation-invariant target subset has the proposed divisibility. -/
private theorem invariant_subset_of_local (n : ℕ) (H : Subgroup G) (S : Set G)
    (hS : ∀ (h : H) (l : G), l ∈ S → (h : G) * l * (h : G)⁻¹ ∈ S)
    (hf : ∀ l ∈ S, n.gcd (Nat.card (Subgroup.centralizer ({l} : Set G))) ∣ rootCount n l) :
    n.gcd (Nat.card H) ∣ Nat.card {x : G // x ^ n ∈ S} := by
  classical
  let : MulAction H G := MulAction.compHom G
    (ConjAct.toConjAct.toMonoidHom.comp H.subtype)
  let T : SubMulAction H G := ⟨S, fun h l hl => hS h l hl⟩
  let : Fintype T := Fintype.ofFinite _
  let : Fintype H := Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient H T) := Fintype.ofFinite _
  let (w : orbitRel.Quotient H T) : Fintype (orbit H w.out) := Fintype.ofFinite _
  let (l : T) : Fintype (stabilizer H l) := Fintype.ofFinite _
  let _ : Fintype S := (inferInstance : Fintype T)
  rw [preimage_card_eq_sum n S]
  -- Use the invariant-subset action on the same underlying subtype.
  change n.gcd (Nat.card H) ∣ ∑ l : T, rootCount n (l : G)
  rw [Fintype.sum_equiv (selfEquivSigmaOrbits H T) _
    (fun x => rootCount n (x.2.1 : G)) (by intro x; rfl), Fintype.sum_sigma]
  apply Finset.dvd_sum
  intro w _
  have hconst (y : orbit H w.out) :
      rootCount n (y.1 : G) = rootCount n (w.out : G) := by
    obtain ⟨h, hh⟩ := mem_orbit_iff.mp y.2
    have hh' : (h : G) * (w.out : G) * (h : G)⁻¹ = (y.1 : G) :=
      congrArg (fun z : T => (z : G)) hh
    rw [← hh', rootCount_conj]
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let C := Subgroup.centralizer ({(w.out : G)} : Set G)
  let f : stabilizer H w.out →* C :=
    { toFun := fun h => ⟨h.1.1, by
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        have he : h.1 • w.out = w.out := mem_stabilizer_iff.mp h.2
        have he' : (h.1 : G) * (w.out : G) * (h.1 : G)⁻¹ = (w.out : G) :=
          congrArg (fun z : T => (z : G)) he
        exact mul_inv_eq_iff_eq_mul.mp he'⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hs : Nat.card (stabilizer H w.out) ∣ Nat.card C :=
    Subgroup.card_dvd_of_injective f (by
      intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun c : C => (c : G)) hab)))
  have hd : n.gcd (Nat.card (stabilizer H w.out)) ∣ rootCount n (w.out : G) :=
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hs)).trans
      (hf (w.out : G) w.out.2)
  have ho : Fintype.card (orbit H w.out) * Nat.card (stabilizer H w.out) = Nat.card H := by
    simpa only [Nat.card_eq_fintype_card] using
      card_orbit_mul_card_stabilizer_eq_card_group H w.out
  rw [← ho]
  exact (gcd_mul_dvd_mul_gcd n _ _).trans
    (mul_dvd_mul (Nat.gcd_dvd_right _ _) hd)

private theorem invariant_subset (n : ℕ) (H : Subgroup G) (S : Set G)
    (hS : ∀ (h : H) (l : G), l ∈ S → (h : G) * l * (h : G)⁻¹ ∈ S)
    (hf : FrobeniusInput G n) :
    n.gcd (Nat.card H) ∣ Nat.card {x : G // x ^ n ∈ S} :=
  invariant_subset_of_local n H S hS (fun l _ => hf l)

omit [Finite G] in
/-- Every solution lies in the centralizer of its target, with no loss of solutions. -/
private theorem rootCount_centralizer (n : ℕ) (l : G) :
    rootCount n l = rootCount n
      (⟨l, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
        Subgroup.centralizer ({l} : Set G)) := by
  apply Nat.card_congr
  let C := Subgroup.centralizer ({l} : Set G)
  refine
    { toFun := fun x => ⟨⟨x.1, Subgroup.mem_centralizer_singleton_iff.mpr
          (by simpa only [x.2] using (Commute.self_pow x.1 n).eq)⟩, Subtype.ext x.2⟩
      invFun := fun x => ⟨x.1.1, congrArg (fun c : C => (c : G)) x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The root count in a cyclic subgroup containing a specified solution. -/
private theorem cyclic_roots_card (n : ℕ) (x : G) :
    rootCount n ((⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) ^ n) =
      (orderOf x).gcd n := by
  let : CommGroup (Subgroup.zpowers x) := IsCyclic.commGroup
  let a : Subgroup.zpowers x := ⟨x, Subgroup.mem_zpowers x⟩
  change Nat.card (roots n (a ^ n)) = _
  calc
    _ = Nat.card (powMonoidHom n : Subgroup.zpowers x →* Subgroup.zpowers x).ker :=
      Nat.card_congr (MonoidHom.fiberEquivKer (powMonoidHom n) a)
    _ = _ := by rw [IsCyclic.card_powMonoidHom_ker, Nat.card_zpowers]

/-- If the target has order divisible by p, taking a p^k-th root multiplies
    its order by exactly p^k. -/
private theorem orderOf_root_prime_pow (p k : ℕ) (hp : p.Prime) {x l : G}
    (hx : x ^ p ^ k = l) (hl : p ∣ orderOf l) :
    orderOf x = orderOf l * p ^ k := by
  have hg := Nat.gcd_dvd_right (orderOf x) (p ^ k)
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).mp hg
  have hmul : orderOf l * p ^ j = orderOf x := by
    rw [← hx, orderOf_pow, ← he, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hjk : j = k := by
    by_contra hne
    have hjlt : j < k := lt_of_le_of_ne hj hne
    have hd : p ^ (j + 1) ∣ orderOf x := by
      rw [← hmul, pow_succ, mul_comm (p ^ j)]
      exact Nat.mul_dvd_mul hl dvd_rfl
    have hd' : p ^ (j + 1) ∣ p ^ j := by
      rw [← he]
      exact Nat.dvd_gcd hd (pow_dvd_pow _ (Nat.succ_le_of_lt hjlt))
    exact (Nat.not_succ_le_self j) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd')
  rw [hjk] at hmul
  exact hmul.symm

/-- Frobenius 1903, §3 (VI), in the prime-power case.
    Partition the roots by the cyclic subgroup they generate. -/
private theorem prime_pow_dvd_rootCount_of_dvd_order (p k : ℕ) (hp : p.Prime)
    (l : G) (hl : p ∣ orderOf l) :
    p ^ k ∣ rootCount (p ^ k) l := by
  classical
  let n := p ^ k
  let f : roots n l → Subgroup G := fun x => Subgroup.zpowers x.1
  let q : roots n l → Set.range f := fun x => ⟨f x, ⟨x, rfl⟩⟩
  let _ : Fintype (Set.range f) := Fintype.ofFinite _
  change n ∣ Nat.card (roots n l)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv q), Nat.card_sigma]
  apply Finset.dvd_sum
  intro K _
  obtain ⟨x, hx⟩ := K.2
  have hK : K.1 = Subgroup.zpowers x.1 := hx.symm
  let a : K.1 := ⟨x.1, by rw [hK]; exact Subgroup.mem_zpowers _⟩
  let e : {y : roots n l // q y = K} ≃ roots n (a ^ n) :=
    { toFun := fun y => ⟨⟨y.1.1, by
          have h : f y.1 = K.1 := congrArg Subtype.val y.2
          rw [← h]
          exact Subgroup.mem_zpowers _⟩, Subtype.ext (y.1.2.trans x.2.symm)⟩
      invFun := fun y => ⟨⟨y.1.1, (congrArg (fun c : K.1 => (c : G)) y.2).trans x.2⟩,
        Subtype.ext (by
          change Subgroup.zpowers y.1.1 = K.1
          apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y.1.2)
          rw [congrArg (fun K : Subgroup G => Nat.card K) hK, Nat.card_zpowers, Nat.card_zpowers,
            orderOf_root_prime_pow p k hp x.2 hl,
            orderOf_root_prime_pow p k hp
              ((congrArg (fun c : K.1 => (c : G)) y.2).trans x.2) hl])⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  have ha : rootCount n (a ^ n) = (orderOf x.1).gcd n := by
    have h := cyclic_roots_card n x.1
    -- Transport the cyclic subgroup along its defining equality.
    cases K with
    | mk K hmem =>
      dsimp at hK
      subst K
      exact h
  change n ∣ rootCount n (a ^ n)
  rw [ha, orderOf_root_prime_pow p k hp x.2 hl,
    Nat.gcd_eq_right (dvd_mul_left _ _)]

/-- The central elements of order prime to p constitute a subgroup. -/
private def centralPrimeTo (p : ℕ) (hp : p.Prime) : Subgroup G where
  carrier := {l | l ∈ Subgroup.center G ∧ ¬ p ∣ orderOf l}
  one_mem' := ⟨(Subgroup.center G).one_mem, by simp [hp.not_dvd_one]⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨(Subgroup.center G).mul_mem ha.1 hb.1, fun h =>
      hp.not_dvd_lcm ha.2 hb.2
        (h.trans
          ((show Commute a b from (Subgroup.mem_center_iff.mp ha.1 b).symm).orderOf_mul_dvd_lcm))⟩
  inv_mem' := fun {a} ha =>
    ⟨(Subgroup.center G).inv_mem ha.1, by simpa [orderOf_inv] using ha.2⟩

private theorem centralPrimeTo_card (p : ℕ) (hp : p.Prime) :
    ¬ p ∣ Nat.card (centralPrimeTo (G := G) p hp) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro h
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
  exact x.2.2 (by
    have he := orderOf_injective (centralPrimeTo p hp).subtype Subtype.coe_injective x
    change orderOf (x : G) = orderOf x at he
    rw [he, hx])

omit [Finite G] in
/-- Multiplication by a central n-th root of l identifies its roots with roots of 1. -/
private theorem rootCount_central_coprime (n : ℕ) (l : G) (hc : l ∈ Subgroup.center G)
    (hn : n.Coprime (orderOf l)) : rootCount n l = rootCount n (1 : G) := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (x := l) hn
  let b := l ^ m
  have hb : b ∈ Subgroup.center G := (Subgroup.center G).pow_mem hc _
  have hbn : b ^ n = l := by
    dsimp [b]
    rw [← pow_mul, mul_comm, pow_mul, hm]
  apply Eq.symm
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨b * x.1, by
        rw [(show Commute b x.1 from (Subgroup.mem_center_iff.mp hb x.1).symm).mul_pow,
          hbn, x.2, mul_one]⟩
      invFun := fun x => ⟨b⁻¹ * x.1, by
        rw [(show Commute b⁻¹ x.1 from
          (Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hb) x.1).symm).mul_pow,
          inv_pow, hbn, x.2, inv_mul_cancel]⟩
      left_inv := fun x => Subtype.ext (inv_mul_cancel_left b x.1)
      right_inv := fun x => Subtype.ext (mul_inv_cancel_left b x.1) }

omit [Finite G] in
private theorem centralizer_top (l : G) :
    Subgroup.centralizer ({l} : Set G) = ⊤ ↔ l ∈ Subgroup.center G := by
  rw [Subgroup.centralizer_eq_top_iff_subset]
  exact Set.singleton_subset_iff

omit [Finite G] in
private theorem center_in_centralizer (l : G) :
    (⟨l, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
      Subgroup.centralizer ({l} : Set G)) ∈
        Subgroup.center (Subgroup.centralizer ({l} : Set G)) := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.2)

universe u

/-- Frobenius's prime-power theorem, by induction on the order of the group.
    The central prime-to-p targets all have the same number of roots. -/
private theorem frobenius_prime_pow_induction (p k : ℕ) (hp : p.Prime) (M : ℕ) :
    ∀ (A : Type u) [Group A] [Finite A], Nat.card A = M → FrobeniusInput A (p ^ k) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro A _ _ hM
    classical
    let n := p ^ k
    let T : Subgroup A := centralPrimeTo p hp
    let S : Set A := (T : Set A)ᶜ
    have hknown : ∀ l ∈ S,
        n.gcd (Nat.card (Subgroup.centralizer ({l} : Set A))) ∣ rootCount n l := by
      intro l hl
      by_cases hc : l ∈ Subgroup.center A
      · have hpl : p ∣ orderOf l := by
          by_contra h
          exact hl ⟨hc, h⟩
        exact (Nat.gcd_dvd_left _ _).trans
          (prime_pow_dvd_rootCount_of_dvd_order p k hp l hpl)
      · let C := Subgroup.centralizer ({l} : Set A)
        have hlt : Nat.card C < M := by
          rw [← hM, ← Subgroup.card_top (G := A)]
          exact Subgroup.card_lt_of_lt
            (lt_of_le_of_ne le_top (fun h => hc ((centralizer_top l).mp h)))
        have hF := ih (Nat.card C) hlt C rfl
        let a : C := ⟨l, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
        have hh := hF a
        have ht : Subgroup.centralizer ({a} : Set C) = ⊤ :=
          (centralizer_top a).mpr (center_in_centralizer l)
        rw [ht, Subgroup.card_top] at hh
        exact (rootCount_centralizer n l).symm ▸ hh
    have hS : ∀ (h : (⊤ : Subgroup A)) (l : A), l ∈ S →
        (h : A) * l * (h : A)⁻¹ ∈ S := by
      intro h l hl
      change ¬ ((h : A) * l * (h : A)⁻¹ ∈ T)
      intro hc
      have hc' : MulAut.conj (h : A) l ∈ T := hc
      have hz : l ∈ Subgroup.center A :=
        (MulEquivClass.apply_mem_center_iff (MulAut.conj (h : A))).mp hc'.1
      have ho := orderOf_injective (MulAut.conj (h : A)).toMonoidHom
        (MulAut.conj (h : A)).injective l
      exact hl ⟨hz, fun hd => hc'.2 (ho ▸ hd)⟩
    have hrest := invariant_subset_of_local n (⊤ : Subgroup A) S hS hknown
    rw [Subgroup.card_top] at hrest
    have htotal : Nat.card {x : A // x ^ n ∈ T} +
        Nat.card {x : A // x ^ n ∈ S} = Nat.card A := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl (fun x : A => x ^ n ∈ T))
    have hsum : n.gcd (Nat.card A) ∣ Nat.card {x : A // x ^ n ∈ T} +
        Nat.card {x : A // x ^ n ∈ S} := by
      rw [htotal]
      exact Nat.gcd_dvd_right _ _
    have hdiv : n.gcd (Nat.card A) ∣ Nat.card {x : A // x ^ n ∈ T} := by
      simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hsum hrest
    let _ : Fintype T := Fintype.ofFinite _
    have hcount : Nat.card {x : A // x ^ n ∈ T} = Nat.card T * rootCount n (1 : A) := by
      change Nat.card {x : A // x ^ n ∈ (T : Set A)} = _
      rw [preimage_card_eq_sum n (T : Set A)]
      have hconst (l : T) : rootCount n (l : A) = rootCount n (1 : A) :=
        rootCount_central_coprime n l.1 l.2.1
          ((hp.coprime_iff_not_dvd.mpr l.2.2).pow_left k)
      simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card]
      rfl
    rw [hcount] at hdiv
    have hcop : Nat.Coprime (n.gcd (Nat.card A)) (Nat.card T) :=
      ((hp.coprime_iff_not_dvd.mpr (centralPrimeTo_card (G := A) p hp)).pow_left k).of_dvd_left
        (Nat.gcd_dvd_left _ _)
    have hone : n.gcd (Nat.card A) ∣ rootCount n (1 : A) :=
      hcop.dvd_of_dvd_mul_left hdiv
    intro l
    by_cases hl : l ∈ T
    · have ht := (centralizer_top l).mpr hl.1
      rw [ht, Subgroup.card_top, rootCount_central_coprime n l hl.1
        ((hp.coprime_iff_not_dvd.mpr hl.2).pow_left k)]
      exact hone
    · exact hknown l hl

private theorem frobenius_prime_pow (p k : ℕ) (hp : p.Prime) : FrobeniusInput G (p ^ k) :=
  frobenius_prime_pow_induction p k hp (Nat.card G) G rfl

/-- Coprime exponents compose on conjugation-invariant subsets. -/
theorem normal_subset_all (S : Set G) (n : ℕ)
    (hS : ∀ (g l : G), l ∈ S → g * l * g⁻¹ ∈ S) :
    n.gcd (Nat.card G) ∣ Nat.card {x : G // x ^ n ∈ S} := by
  induction n using Nat.recOnPrimeCoprime generalizing S with
  | zero =>
    classical
    by_cases h : (1 : G) ∈ S
    · have he : {x : G // x ^ (0 : ℕ) ∈ S} ≃ G :=
        Equiv.subtypeUnivEquiv (fun x => by simpa only [pow_zero] using h)
      rw [Nat.card_congr he, Nat.gcd_zero_left]
    · have : IsEmpty {x : G // x ^ (0 : ℕ) ∈ S} :=
        ⟨fun x => h (by simpa only [pow_zero] using x.2)⟩
      rw [Nat.card_of_isEmpty (α := {x : G // x ^ (0 : ℕ) ∈ S})]
      exact dvd_zero _
  | prime_pow p k hp =>
    have h := invariant_subset (p ^ k) (⊤ : Subgroup G) S
      (fun g l hl => hS g.1 l hl) (frobenius_prime_pow p k hp)
    simpa only [Subgroup.card_top] using h
  | coprime a b ha hb hab iha ihb =>
    let Sa : Set G := {y | y ^ b ∈ S}
    let Sb : Set G := {y | y ^ a ∈ S}
    have hSa (g l : G) (hl : l ∈ Sa) : g * l * g⁻¹ ∈ Sa := by
      change (MulAut.conj g l) ^ b ∈ S
      rw [← map_pow, MulAut.conj_apply]
      exact hS g _ hl
    have hSb (g l : G) (hl : l ∈ Sb) : g * l * g⁻¹ ∈ Sb := by
      change (MulAut.conj g l) ^ a ∈ S
      rw [← map_pow, MulAut.conj_apply]
      exact hS g _ hl
    have h1 : a.gcd (Nat.card G) ∣ Nat.card {x : G // x ^ (a * b) ∈ S} := by
      convert iha Sa hSa using 1
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
        change x ^ (a * b) ∈ S ↔ (x ^ a) ^ b ∈ S
        rw [pow_mul]))
    have h2 : b.gcd (Nat.card G) ∣ Nat.card {x : G // x ^ (a * b) ∈ S} := by
      convert ihb Sb hSb using 1
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
        change x ^ (a * b) ∈ S ↔ (x ^ b) ^ a ∈ S
        rw [mul_comm a b, pow_mul]))
    have hc : (a.gcd (Nat.card G)).Coprime (b.gcd (Nat.card G)) :=
      hab.of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    rw [Nat.gcd_comm (a * b), hab.gcd_mul, Nat.gcd_comm (Nat.card G) a,
      Nat.gcd_comm (Nat.card G) b]
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

/-- Frobenius 1903, Theorem II, for every natural exponent. -/
private theorem frobenius (n : ℕ) : FrobeniusInput G n := by
  intro l
  let C := Subgroup.centralizer ({l} : Set G)
  let a : C := ⟨l, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have ha : a ∈ Subgroup.center C := center_in_centralizer l
  have h := normal_subset_all ({a} : Set C) n (by
    intro g y hy
    have hy' : y = a := hy
    subst y
    have hc := Subgroup.mem_center_iff.mp ha g
    change g * a * g⁻¹ = a
    rw [hc, mul_assoc, mul_inv_cancel, mul_one])
  rw [rootCount_centralizer n l]
  exact h

/-- The explicit centralizer divisibility statement. -/
theorem frobenius_root_count (l : G) (n : ℕ) :
    n.gcd (Nat.card (Subgroup.centralizer ({l} : Set G))) ∣
      Nat.card {x : G // x ^ n = l} :=
  frobenius n l

/-- The full strengthening of Lazorec's question for any invariant subset. -/
theorem invariant_subset_divisibility (H : Subgroup G) (S : Set G) (n : ℕ)
    (hS : ∀ (h : H) (l : G), l ∈ S → (h : G) * l * (h : G)⁻¹ ∈ S) :
    n.gcd (Nat.card H) ∣ Nat.card {x : G // x ^ n ∈ S} :=
  invariant_subset_of_local n H S hS (fun l _ => frobenius_root_count l n)

/-- The unconditional answer, valid for every finite group and subgroup. -/
theorem lazorec (L : Subgroup G) (n : ℕ) :
    n.gcd (Nat.card (Subgroup.normalizer (L : Set G))) ∣
      Nat.card {x : G // x ^ n ∈ L} :=
  invariant_subset_divisibility (Subgroup.normalizer (L : Set G)) (L : Set G) n
    (fun h l hl => (Subgroup.mem_normalizer_iff.mp h.2 l).mp hl)

end
end SubgroupPowerDivisibility
