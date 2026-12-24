/- GID: D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator/FiniteFactorization
   generality: G
   mirror-B: none(waiver:internal-proof-support)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Irreducibility in sufficiently large finite alphabets. -/

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.SimpleRing.Principal
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.Grading

section

open Finsupp MvPowerSeries MvPolynomial

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

private theorem polynomial_order_le_totalDegree {σ : Type*} (p : MvPolynomial σ ℚ)
    (hp : p ≠ 0) : (p : MvPowerSeries σ ℚ).order ≤ p.totalDegree := by
  obtain ⟨d,hd⟩ := MvPolynomial.exists_coeff_ne_zero hp
  apply (MvPowerSeries.order_le (f := (p : MvPowerSeries σ ℚ)) (d := d) hd).trans
  exact_mod_cast (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd) :
    d.degree ≤ p.totalDegree)

private theorem polynomial_order_of_homogeneous {σ : Type*} {p : MvPolynomial σ ℚ} {n : ℕ}
    (hp : p ≠ 0) (hh : p.IsHomogeneous n) :
    (p : MvPowerSeries σ ℚ).order = n := by
  apply le_antisymm
  · simpa only [hh.totalDegree hp] using polynomial_order_le_totalDegree p hp
  · apply MvPowerSeries.nat_le_order
    intro d hd
    rw [MvPolynomial.coeff_coe]
    by_contra hc
    have he := hh hc
    change Finsupp.weight (fun _ : σ => (1 : ℕ)) d = n at he
    rw [← Finsupp.degree_eq_weight_one] at he
    omega

private theorem polynomial_homogeneous_of_order_eq_totalDegree {σ : Type*}
    (p : MvPolynomial σ ℚ) (hp : (p : MvPowerSeries σ ℚ).order = p.totalDegree) :
    p.IsHomogeneous p.totalDegree := by
  intro d hd
  have htop : d.degree ≤ p.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd)
  have hlo := MvPowerSeries.order_le (f := (p : MvPowerSeries σ ℚ)) (d := d) hd
  rw [hp] at hlo
  change Finsupp.weight (fun _ : σ => (1 : ℕ)) d = p.totalDegree
  rw [← Finsupp.degree_eq_weight_one]
  exact le_antisymm htop (by exact_mod_cast hlo)

private theorem homogeneous_factors {σ : Type*} {p q : MvPolynomial σ ℚ} {n : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (h : (p*q).IsHomogeneous n) :
    p.IsHomogeneous p.totalDegree ∧ q.IsHomogeneous q.totalDegree := by
  have hp' : (p : MvPowerSeries σ ℚ) ≠ 0 := by exact_mod_cast hp
  have hq' : (q : MvPowerSeries σ ℚ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨i,hi⟩ := ENat.ne_top_iff_exists.mp
    (fun e => hp' (MvPowerSeries.order_eq_top_iff.mp e))
  obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.mp
    (fun e => hq' (MvPowerSeries.order_eq_top_iff.mp e))
  have htotal := h.totalDegree (mul_ne_zero hp hq)
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp hq] at htotal
  have horder := polynomial_order_of_homogeneous (mul_ne_zero hp hq) h
  rw [MvPolynomial.coe_mul, MvPowerSeries.order_mul, ← hi, ← hj] at horder
  have hsum : i + j = n := by exact_mod_cast horder
  have hip := polynomial_order_le_totalDegree p hp
  have hjq := polynomial_order_le_totalDegree q hq
  rw [← hi] at hip
  rw [← hj] at hjq
  have h₁ : i ≤ p.totalDegree := by exact_mod_cast hip
  have h₂ : j ≤ q.totalDegree := by exact_mod_cast hjq
  have hpdeg : i = p.totalDegree := by omega
  have hqdeg : j = q.totalDegree := by omega
  exact ⟨polynomial_homogeneous_of_order_eq_totalDegree p
    (by rw [← hi,hpdeg]), polynomial_homogeneous_of_order_eq_totalDegree q
    (by rw [← hj,hqdeg])⟩

open UniqueFactorizationMonoid in
private theorem map_normalizedFactors_compose
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [NormalizationMonoid A] [NormalizationMonoid B]
    [UniqueFactorizationMonoid A] [UniqueFactorizationMonoid B]
    (φ : A →*₀ B) {a : A} (ha : φ a ≠ 0) :
    normalizedFactors (φ a) =
      ((normalizedFactors a).map (fun p => normalizedFactors (φ p))).sum := by
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  have hprod : Associated ((normalizedFactors a).map φ).prod (φ a) := by
    rw [← map_multiset_prod]
    exact (prod_normalizedFactors ha0).map φ
  have hnot : 0 ∉ (normalizedFactors a).map φ := by
    rintro h
    obtain ⟨p,hp,hz⟩ := Multiset.mem_map.mp h
    have he := map_dvd φ (dvd_of_mem_normalizedFactors hp)
    rw [hz, zero_dvd_iff] at he
    exact ha he
  rw [← hprod.normalizedFactors_eq, normalizedFactors_multiset_prod _ hnot, Multiset.map_map]
  rfl

private theorem positive_weights {A : Type*} (s : Multiset A) (w : A → ℕ)
    (h : ∀ p ∈ s, 0 < w p) :
    s.card ≤ (s.map w).sum ∧
      ((s.map w).sum = s.card → ∀ p ∈ s, w p = 1) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a _)
    have htail := ih fun p hp => h p (Multiset.mem_cons_of_mem hp)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    constructor
    · omega
    · intro he p hp
      rcases Multiset.mem_cons.mp hp with hh | hh
      · subst p
        omega
      · exact htail.2 (by omega) p hh

open UniqueFactorizationMonoid in
private theorem count_map_and_irreducible
    {A B : Type*} [CommMonoidWithZero A] [CommMonoidWithZero B]
    [NormalizationMonoid A] [NormalizationMonoid B]
    [UniqueFactorizationMonoid A] [UniqueFactorizationMonoid B]
    (φ : A →*₀ B) {a : A} (ha : φ a ≠ 0)
    (hunit : ∀ p ∈ normalizedFactors a, ¬ IsUnit (φ p)) :
    (normalizedFactors a).card ≤ (normalizedFactors (φ a)).card ∧
      ((normalizedFactors (φ a)).card = (normalizedFactors a).card →
        ∀ p ∈ normalizedFactors a, Irreducible (φ p)) := by
  have hnonzero : ∀ p ∈ normalizedFactors a, φ p ≠ 0 := by
    intro p hp hz
    have he := map_dvd φ (dvd_of_mem_normalizedFactors hp)
    rw [hz,zero_dvd_iff] at he
    exact ha he
  have hcard (s : Multiset (Multiset B)) : s.sum.card = (s.map Multiset.card).sum := by
    induction s using Multiset.induction <;> simp_all
  have hs := congrArg Multiset.card (map_normalizedFactors_compose φ ha)
  rw [hcard, Multiset.map_map] at hs
  have hweight := positive_weights (normalizedFactors a)
    (fun p => (normalizedFactors (φ p)).card) (fun p hp => by
      apply Multiset.card_pos.mpr
      exact fun hz => hunit p hp ((normalizedFactors_eq_zero_iff (hnonzero p hp)).mp hz))
  refine ⟨by rw [hs]; exact hweight.1, ?_⟩
  intro he p hp
  have hc := hweight.2 (hs.symm.trans he) p hp
  obtain ⟨r,hr⟩ := Multiset.card_eq_one.mp hc
  have hr' : r ∈ normalizedFactors (φ p) := by rw [hr]; simp
  have hprime := prime_of_normalized_factor r hr'
  have hass := prod_normalizedFactors (hnonzero p hp)
  rw [hr, Multiset.prod_singleton] at hass
  exact (hass.prime_iff.mp hprime).irreducible

private theorem homogeneous_killCompl {α β : Type*} {e : α ↪ β} {p : MvPolynomial β ℚ} {n : ℕ}
    (hp : p.IsHomogeneous n) : (p.killCompl e.injective).IsHomogeneous n := by
  intro d hd
  rw [MvPolynomial.coeff_killCompl] at hd
  have he := hp hd
  change Finsupp.weight (fun _ : β => (1 : ℕ)) (d.mapDomain e) = n at he
  rw [← Finsupp.degree_eq_weight_one, degree_mapDomain] at he
  change Finsupp.weight (fun _ : α => (1 : ℕ)) d = n
  rwa [← Finsupp.degree_eq_weight_one]

noncomputable local instance polynomialNormalization (n : ℕ) :
    NormalizationMonoid (MvPolynomial (Fin n) ℚ) :=
  UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid

open UniqueFactorizationMonoid in
private theorem factor_count_restrict {m n d : ℕ} (e : Fin n ↪o Fin m)
    {f : QSym} (hf : f.1.IsHomogeneous d) (hfn : window n f ≠ 0) :
    (normalizedFactors (window m f)).card ≤ (normalizedFactors (window n f)).card ∧
    ((normalizedFactors (window n f)).card = (normalizedFactors (window m f)).card →
      ∀ p ∈ normalizedFactors (window m f),
        Irreducible (MvPolynomial.killCompl e.injective p)) := by
  let φ := MvPolynomial.killCompl (R := ℚ) e.injective
  have hφ : φ (window m f) = window n f := window_order_restrict e f
  have hm : window m f ≠ 0 := fun h => hfn (by rw [← hφ,h,map_zero])
  have hunit : ∀ p ∈ normalizedFactors (window m f), ¬IsUnit (φ p) := by
    intro p hp hu
    have hpprime := prime_of_normalized_factor p hp
    have hnz : φ p ≠ 0 := hu.ne_zero
    obtain ⟨q,hq⟩ := dvd_of_mem_normalizedFactors hp
    have hq0 : q ≠ 0 := fun h => hm (by simp [hq,h])
    have hf' := window_homogeneous m hf
    rw [hq] at hf'
    have hhom := (homogeneous_factors hpprime.ne_zero hq0 hf').1
    have hrestrict := homogeneous_killCompl (e := e.toEmbedding) hhom
    have hdegree : (φ p).totalDegree = p.totalDegree := hrestrict.totalDegree hnz
    have hz : (φ p).totalDegree = 0 :=
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have hpd : p.totalDegree = 0 := hdegree.symm.trans hz
    have hpC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hpd
    have hc : p.coeff 0 ≠ 0 := fun h => hpprime.ne_zero (by rw [hpC,h,map_zero])
    exact hpprime.not_isUnit (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
      ⟨isUnit_iff_ne_zero.mpr hc, hpd⟩)
  have h := count_map_and_irreducible φ.toRingHom.toMonoidWithZeroHom
    (show φ (window m f) ≠ 0 by rwa [hφ]) hunit
  change (normalizedFactors (window m f)).card ≤ (normalizedFactors (φ (window m f))).card ∧
    ((normalizedFactors (φ (window m f))).card = (normalizedFactors (window m f)).card →
      ∀ p ∈ normalizedFactors (window m f), Irreducible (φ p)) at h
  rwa [hφ] at h

open UniqueFactorizationMonoid in
noncomputable def windowFactorCount (f : QSym) (n : ℕ) : ℕ :=
  (normalizedFactors (window n f)).card

private theorem window_factor_count_eventually_constant {f : QSym} {d : ℕ}
    (hf : f ≠ 0) (hhom : f.1.IsHomogeneous d) :
    ∃ n : ℕ, ∀ m ≥ n, window m f ≠ 0 ∧ windowFactorCount f m = windowFactorCount f n := by
  classical
  obtain ⟨n₀, hne⟩ := window_eventually_ne_zero hf
  let P (k : ℕ) := ∃ n ≥ n₀, windowFactorCount f n = k
  have hex : ∃ k : ℕ, P k := ⟨windowFactorCount f n₀, n₀,le_rfl,rfl⟩
  obtain ⟨n, hn, he⟩ := Nat.find_spec hex
  refine ⟨n, fun m hm => ⟨hne m (hn.trans hm), ?_⟩⟩
  have hlow : Nat.find hex ≤ windowFactorCount f m := Nat.find_min' hex
    ⟨m,hn.trans hm,rfl⟩
  have hhigh :=
    (factor_count_restrict (Fin.castLEOrderEmb hm) hhom (hne n hn)).1
  change windowFactorCount f m ≤ windowFactorCount f n at hhigh
  omega

open UniqueFactorizationMonoid in
private theorem normalizedFactors_of_window_restrict {m n d : ℕ} (e : Fin n ↪o Fin m)
    {f : QSym} (hf : f.1.IsHomogeneous d) (hfn : window n f ≠ 0)
    (hc : windowFactorCount f n = windowFactorCount f m) :
    normalizedFactors (window n f) = (normalizedFactors (window m f)).map
      (normalize ∘ MvPolynomial.killCompl e.injective) := by
  let φ := MvPolynomial.killCompl (R := ℚ) e.injective
  have hφ : φ (window m f) = window n f := window_order_restrict e f
  have hi := (factor_count_restrict e hf hfn).2 hc
  have hm := map_normalizedFactors_compose φ.toRingHom.toMonoidWithZeroHom
    (show φ (window m f) ≠ 0 by rwa [hφ])
  change normalizedFactors (φ (window m f)) =
    ((normalizedFactors (window m f)).map (fun p => normalizedFactors (φ p))).sum at hm
  rw [hφ] at hm
  have he := Multiset.map_congr (s := normalizedFactors (window m f))
    rfl (fun p hp => normalizedFactors_irreducible (hi p hp))
  rw [hm, he]
  have hsingle := Multiset.sum_map_singleton
    ((normalizedFactors (window m f)).map (normalize ∘ MvPolynomial.killCompl e.injective))
  rw [Multiset.map_map] at hsingle
  exact hsingle

open UniqueFactorizationMonoid in
noncomputable def windowFactorSet (f : QSym) (n : ℕ) : Finset (MvPolynomial (Fin n) ℚ) := by
  classical
  exact (normalizedFactors (window n f)).toFinset

open UniqueFactorizationMonoid in
private theorem window_factor_set_image {m n d : ℕ} (e : Fin n ↪o Fin m)
    {f : QSym} (hf : f.1.IsHomogeneous d) (hfn : window n f ≠ 0)
    (hc : windowFactorCount f n = windowFactorCount f m) :
    (windowFactorSet f m).image (normalize ∘ MvPolynomial.killCompl e.injective) =
      windowFactorSet f n := by
  classical
  ext p
  simp only [windowFactorSet, Finset.mem_image, Multiset.mem_toFinset]
  rw [normalizedFactors_of_window_restrict e hf hfn hc, Multiset.mem_map]

private theorem window_factor_set_card_le (f : QSym) (n : ℕ) :
    (windowFactorSet f n).card ≤ windowFactorCount f n := by
  classical
  unfold windowFactorSet windowFactorCount
  exact Multiset.toFinset_card_le _

private theorem window_factor_set_eventually_constant {f : QSym} {d : ℕ}
    (hf : f ≠ 0) (hhom : f.1.IsHomogeneous d) :
    ∃ n : ℕ, ∀ m ≥ n, window m f ≠ 0 ∧ windowFactorCount f m = windowFactorCount f n ∧
      (windowFactorSet f m).card = (windowFactorSet f n).card := by
  classical
  obtain ⟨n₀,h₀⟩ := window_factor_count_eventually_constant hf hhom
  let P (k : ℕ) := ∃ n ≥ n₀, (windowFactorSet f n).card = k
  have H : P ((windowFactorSet f n₀).card) := ⟨n₀,le_rfl,rfl⟩
  have Hle := window_factor_set_card_le f n₀
  have hmax := Nat.findGreatest_spec (P := P) Hle H
  obtain ⟨n,hn,hvalue⟩ := hmax
  refine ⟨n, fun m hm => ⟨(h₀ m (hn.trans hm)).1, ?_, ?_⟩⟩
  · exact (h₀ m (hn.trans hm)).2.trans (h₀ n hn).2.symm
  have hsame := (h₀ n hn).2.trans (h₀ m (hn.trans hm)).2.symm
  have hlow := Finset.card_image_le (s := windowFactorSet f m)
    (f := normalize ∘ MvPolynomial.killCompl (Fin.castLEOrderEmb hm).injective)
  rw [window_factor_set_image (Fin.castLEOrderEmb hm) hhom (h₀ n hn).1 hsame] at hlow
  have hupper := (window_factor_set_card_le f m).trans_eq (h₀ m (hn.trans hm)).2
  have hk := Nat.le_findGreatest (P := P) hupper (show P ((windowFactorSet f m).card) from
    ⟨m,hn.trans hm,rfl⟩)
  omega

private theorem killCompl_comp_eq {α β γ : Type*} (e : α ↪ β) (g : β ↪ γ)
    (p : MvPolynomial γ ℚ) :
    MvPolynomial.killCompl e.injective (MvPolynomial.killCompl g.injective p) =
      MvPolynomial.killCompl (e.trans g).injective p := by
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_killCompl, MvPolynomial.coeff_killCompl,
    MvPolynomial.coeff_killCompl, ← Finsupp.mapDomain_comp]
  rfl

private theorem unit_is_constant {α : Type*} {u : MvPolynomial α ℚ} (hu : IsUnit u) :
    u = MvPolynomial.C (u.coeff 0) :=
  MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2

private theorem associated_eq_of_killCompl_eq {α β : Type*} (e : α ↪ β)
    {p q : MvPolynomial β ℚ} (ha : Associated p q)
    (hp : MvPolynomial.killCompl e.injective p ≠ 0)
    (he : MvPolynomial.killCompl e.injective p = MvPolynomial.killCompl e.injective q) :
    p = q := by
  obtain ⟨u,hu⟩ := ha
  have hconst := unit_is_constant u.isUnit
  have hc := congrArg (MvPolynomial.killCompl e.injective) hu
  rw [map_mul, hconst, MvPolynomial.killCompl_C, ← he] at hc
  have hs : MvPolynomial.C ((u : MvPolynomial β ℚ).coeff 0) =
      (1 : MvPolynomial α ℚ) := by
    apply mul_left_cancel₀ hp
    simpa only [mul_one] using hc
  have hscalar : ((u : MvPolynomial β ℚ).coeff 0) = 1 := by
    have ht := congrArg (fun h : MvPolynomial α ℚ => h.coeff 0) hs
    simpa using ht
  rw [hconst,hscalar,map_one,mul_one] at hu
  exact hu

open UniqueFactorizationMonoid in
private theorem associated_of_same_restriction {m n d : ℕ} (e : Fin n ↪o Fin m)
    {f : QSym} (hf : f.1.IsHomogeneous d)
    (hfn : window n f ≠ 0) (hfm : window m f ≠ 0)
    (hc : windowFactorCount f n = windowFactorCount f m)
    (hs : (windowFactorSet f n).card = (windowFactorSet f m).card)
    {p q : MvPolynomial (Fin m) ℚ}
    (hp : Irreducible p) (hq : Irreducible q)
    (hpd : p ∣ window m f) (hqd : q ∣ window m f)
    (ha : Associated (MvPolynomial.killCompl e.injective p)
      (MvPolynomial.killCompl e.injective q)) : Associated p q := by
  classical
  let φ := MvPolynomial.killCompl (R := ℚ) e.injective
  let ψ : MvPolynomial (Fin m) ℚ → MvPolynomial (Fin n) ℚ := normalize ∘ φ
  have hii : Set.InjOn ψ (windowFactorSet f m) := by
    apply Finset.card_image_iff.mp
    change ((windowFactorSet f m).image (normalize ∘ φ)).card = _
    rw [window_factor_set_image e hf hfn hc,hs]
  have he (a : MvPolynomial (Fin m) ℚ) (hi : Irreducible a)
      (hd : a ∣ window m f) : normalize a ∈ windowFactorSet f m := by
    apply Multiset.mem_toFinset.mpr
    exact (mem_normalizedFactors_iff' hfm).mpr
      ⟨(normalize_associated a).irreducible_iff.mpr hi, normalize_idem a,
        (normalize_associated a).dvd.trans hd⟩
  have ha' : Associated (φ (normalize p)) (φ (normalize q)) :=
    ((normalize_associated p).map φ.toRingHom.toMonoidHom).trans
      (ha.trans ((associated_normalize q).map φ.toRingHom.toMonoidHom))
  have heq := hii (he p hp hpd) (he q hq hqd)
    (normalize_eq_normalize_iff_associated.mpr ha')
  exact normalize_eq_normalize_iff_associated.mp heq

open UniqueFactorizationMonoid in
private theorem lift_irreducible_factor {m n d : ℕ} (e : Fin n ↪o Fin m)
    {f : QSym} (hf : f.1.IsHomogeneous d)
    (hfn : window n f ≠ 0) (hc : windowFactorCount f n = windowFactorCount f m)
    {p : MvPolynomial (Fin n) ℚ} (hp : Irreducible p) (hpd : p ∣ window n f) :
    ∃ q : MvPolynomial (Fin m) ℚ, Irreducible q ∧ q ∣ window m f ∧
      MvPolynomial.killCompl e.injective q = p := by
  let φ := MvPolynomial.killCompl (R := ℚ) e.injective
  have hmap := normalizedFactors_of_window_restrict e hf hfn hc
  have hmem : normalize p ∈ normalizedFactors (window n f) :=
    (mem_normalizedFactors_iff' hfn).mpr
      ⟨(normalize_associated p).irreducible_iff.mpr hp, normalize_idem p,
        (normalize_associated p).dvd.trans hpd⟩
  rw [hmap] at hmem
  obtain ⟨r,hr,he⟩ := Multiset.mem_map.mp hmem
  change normalize (φ r) = normalize p at he
  obtain ⟨u,hu⟩ := normalize_eq_normalize_iff_associated.mp he
  let c := (u : MvPolynomial (Fin n) ℚ).coeff 0
  have hc' : IsUnit c := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).1
  have hass : Associated r (r * MvPolynomial.C c) :=
    associated_mul_unit_right r _ (hc'.map MvPolynomial.C)
  refine ⟨r * MvPolynomial.C c, hass.irreducible_iff.mp
    (irreducible_of_normalized_factor r hr),
    hass.symm.dvd.trans (dvd_of_mem_normalizedFactors hr), ?_⟩
  change φ (r * MvPolynomial.C c) = p
  rw [map_mul, MvPolynomial.killCompl_C, ← unit_is_constant u.isUnit]
  exact hu

open UniqueFactorizationMonoid in
private theorem restricted_window_factor_irreducible {m n d : ℕ} (e : Fin n ↪o Fin m)
    {f : QSym} (hf : f.1.IsHomogeneous d)
    (hfn : window n f ≠ 0) (hfm : window m f ≠ 0)
    (hc : windowFactorCount f n = windowFactorCount f m)
    {p : MvPolynomial (Fin m) ℚ} (hp : Irreducible p) (hpd : p ∣ window m f) :
    Irreducible (MvPolynomial.killCompl e.injective p) := by
  have hmem : normalize p ∈ normalizedFactors (window m f) :=
    (mem_normalizedFactors_iff' hfm).mpr
      ⟨(normalize_associated p).irreducible_iff.mpr hp, normalize_idem p,
        (normalize_associated p).dvd.trans hpd⟩
  have hi := (factor_count_restrict e hf hfn).2 hc _ hmem
  exact ((normalize_associated p).map
    (MvPolynomial.killCompl (R := ℚ) e.injective).toRingHom.toMonoidHom).irreducible_iff.mp hi

private theorem lift_irreducible_factor_unique {m n d : ℕ} (e : Fin n ↪o Fin m)
    {f : QSym} (hf : f.1.IsHomogeneous d)
    (hfn : window n f ≠ 0) (hfm : window m f ≠ 0)
    (hc : windowFactorCount f n = windowFactorCount f m)
    (hs : (windowFactorSet f n).card = (windowFactorSet f m).card)
    {p q : MvPolynomial (Fin m) ℚ} (hp : Irreducible p) (hq : Irreducible q)
    (hpd : p ∣ window m f) (hqd : q ∣ window m f)
    (he : MvPolynomial.killCompl e.injective p = MvPolynomial.killCompl e.injective q) :
    p = q := by
  apply associated_eq_of_killCompl_eq e.toEmbedding _ _ he
  · exact associated_of_same_restriction e hf hfn hfm hc hs hp hq hpd hqd (he ▸ Associated.refl _)
  · exact (restricted_window_factor_irreducible e hf hfn hfm hc hp hpd).ne_zero

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Finsupp MvPowerSeries MvPolynomial

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

def FixesInitial {k n m : ℕ} (hn : k ≤ n) (hm : k ≤ m) (e : Fin n ↪o Fin m) : Prop :=
  (Fin.castLEEmb hn).trans e.toEmbedding = Fin.castLEEmb hm

private theorem coherent_factorizations {f : QSym} {k d : ℕ}
    (hhom : f.1.IsHomogeneous d)
    (hstab : ∀ n ≥ k, window n f ≠ 0 ∧
      windowFactorCount f n = windowFactorCount f k ∧
      (windowFactorSet f n).card = (windowFactorSet f k).card)
    {a : MvPolynomial (Fin k) ℚ} (ha : Irreducible a) (had : a ∣ window k f) :
    ∃ P Q : ∀ n, MvPolynomial (Fin n) ℚ,
      (∀ n (hn : k ≤ n), P n * Q n = window n f ∧ Irreducible (P n) ∧
        MvPolynomial.killCompl (Fin.castLEEmb hn).injective (P n) = a) ∧
      ∀ n m (hn : k ≤ n) (hm : k ≤ m) (e : Fin n ↪o Fin m),
        FixesInitial hn hm e →
        MvPolynomial.killCompl e.injective (P m) = P n ∧
        MvPolynomial.killCompl e.injective (Q m) = Q n := by
  classical
  have hlift (n : ℕ) (hn : k ≤ n) := lift_irreducible_factor
    (Fin.castLEOrderEmb hn) hhom (hstab k le_rfl).1 (hstab n hn).2.1.symm ha had
  let P (n : ℕ) : MvPolynomial (Fin n) ℚ :=
    if hn : k ≤ n then (hlift n hn).choose else 0
  have hP (n : ℕ) (hn : k ≤ n) :
      Irreducible (P n) ∧ P n ∣ window n f ∧
        MvPolynomial.killCompl (Fin.castLEEmb hn).injective (P n) = a := by
    have hpval : P n = (hlift n hn).choose := by simp only [P,dite_eq_left hn]
    rw [hpval]
    exact (hlift n hn).choose_spec
  let Q (n : ℕ) : MvPolynomial (Fin n) ℚ :=
    if hn : k ≤ n then (hP n hn).2.1.choose else 0
  have hQ (n : ℕ) (hn : k ≤ n) : P n * Q n = window n f := by
    simpa only [Q,dite_eq_left hn] using (hP n hn).2.1.choose_spec.symm
  refine ⟨P,Q,fun n hn => ⟨hQ n hn,(hP n hn).1,(hP n hn).2.2⟩,?_⟩
  intro n m hn hm e hfix
  let φ := MvPolynomial.killCompl (R := ℚ) e.injective
  have hfn := (hstab n hn).1
  have hfm := (hstab m hm).1
  have hcount := (hstab n hn).2.1.trans (hstab m hm).2.1.symm
  have hirr := restricted_window_factor_irreducible e hhom hfn hfm hcount
    (hP m hm).1 (hP m hm).2.1
  have hdiv : φ (P m) ∣ window n f := by
    rw [← window_order_restrict e f]
    exact map_dvd φ (hP m hm).2.1
  have hprefix :
      MvPolynomial.killCompl (Fin.castLEEmb hn).injective (φ (P m)) = a := by
    change MvPolynomial.killCompl (Fin.castLEEmb hn).injective
      (MvPolynomial.killCompl e.toEmbedding.injective (P m)) = _
    rw [killCompl_comp_eq, hfix]
    exact (hP m hm).2.2
  have hPeq : φ (P m) = P n := by
    apply lift_irreducible_factor_unique (Fin.castLEOrderEmb hn) hhom
      (hstab k le_rfl).1 hfn (hstab n hn).2.1.symm (hstab n hn).2.2.symm hirr
      (hP n hn).1 hdiv (hP n hn).2.1
    exact hprefix.trans (hP n hn).2.2.symm
  refine ⟨hPeq, ?_⟩
  apply mul_left_cancel₀ (hP n hn).1.ne_zero
  have he := congrArg φ (hQ m hm)
  rw [map_mul,hPeq,window_order_restrict e f] at he
  exact he.trans (hQ n hn).symm

def skipPrefix (k n : ℕ) : Fin n ↪o Fin (k+n) :=
  OrderEmbedding.ofStrictMono (Fin.natAdd k) (fun _ _ hab =>
    Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) k))

def prefixOrder {n m : ℕ} (k : ℕ) (e : Fin n ↪o Fin m) :
    Fin (k+n) ↪o Fin (k+m) := by
  let g (i : Fin (k+n)) : Fin (k+m) :=
    if hi : i.val < k then ⟨i.val, by omega⟩
    else Fin.natAdd k (e ⟨i.val-k,by have hit := i.isLt; omega⟩)
  refine OrderEmbedding.ofStrictMono g ?_
  intro i j hij
  have hval : i.val < j.val := Fin.lt_def.mp hij
  by_cases hj : j.val < k
  · have hi : i.val < k := hval.trans hj
    change g i < g j
    simp only [g,dite_eq_left hi,dite_eq_left hj]
    exact hval
  · by_cases hi : i.val < k
    · change g i < g j
      simp only [g,dite_eq_left hi,dite_eq_right hj,Fin.lt_def,Fin.val_natAdd]
      exact hi.trans_le (Nat.le_add_right _ _)
    · change g i < g j
      simp only [g,dite_eq_right hi,dite_eq_right hj]
      apply (skipPrefix k m).strictMono
      apply e.strictMono
      change i.val-k < j.val-k
      omega

private theorem prefixOrder_fixes {n m : ℕ} (k : ℕ) (e : Fin n ↪o Fin m) :
    FixesInitial (Nat.le_add_right k n) (Nat.le_add_right k m) (prefixOrder k e) := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  change (if h : i.val < k then (_ : Fin (k+m)) else _).val = i.val
  rw [dite_eq_left i.isLt]
  rfl

private theorem skipPrefix_prefixOrder {n m : ℕ} (k : ℕ) (e : Fin n ↪o Fin m) :
    (skipPrefix k n).toEmbedding.trans (prefixOrder k e).toEmbedding =
      e.toEmbedding.trans (skipPrefix k m).toEmbedding := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  change (if h : (k+i.val) < k then (_ : Fin (k+m)) else _).val = k + (e i).val
  rw [dite_eq_right (by omega)]
  apply congrArg (fun j : Fin n => k + (e j).val)
  apply Fin.ext
  change k + i.val - k = i.val
  omega

noncomputable def removePrefix (k : ℕ) (P : ∀ n, MvPolynomial (Fin n) ℚ)
    (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.killCompl (skipPrefix k n).injective (P (k+n))

theorem removePrefix_coherent {k : ℕ} {P : ∀ n, MvPolynomial (Fin n) ℚ}
    (h : ∀ n m (hn : k ≤ n) (hm : k ≤ m) (e : Fin n ↪o Fin m),
      FixesInitial hn hm e → MvPolynomial.killCompl e.injective (P m) = P n) :
    ∀ n m (e : Fin n ↪o Fin m),
      MvPolynomial.killCompl e.injective (removePrefix k P m) = removePrefix k P n := by
  intro n m e
  have hh := h (k+n) (k+m) (Nat.le_add_right k n) (Nat.le_add_right k m)
    (prefixOrder k e) (prefixOrder_fixes k e)
  unfold removePrefix
  rw [← hh]
  change MvPolynomial.killCompl e.toEmbedding.injective
      (MvPolynomial.killCompl (skipPrefix k m).toEmbedding.injective (P (k+m))) =
    MvPolynomial.killCompl (skipPrefix k n).toEmbedding.injective
      (MvPolynomial.killCompl (prefixOrder k e).toEmbedding.injective (P (k+m)))
  rw [killCompl_comp_eq,killCompl_comp_eq,skipPrefix_prefixOrder]

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Finsupp MvPowerSeries MvPolynomial

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

def WindowCoherent (P : ∀ n, MvPolynomial (Fin n) ℚ) : Prop :=
  ∀ n m (e : Fin n ↪o Fin m), MvPolynomial.killCompl e.injective (P m) = P n

private theorem coefficient_eq_of_window_coherent {P : ∀ n, MvPolynomial (Fin n) ℚ}
    (hc : WindowCoherent P) {n m : ℕ}
    (x : Fin n →₀ ℕ) (y : Fin m →₀ ℕ)
    (he : x.embDomain Fin.valEmbedding = y.embDomain Fin.valEmbedding) :
    (P n).coeff x = (P m).coeff y := by
  let l := max n m
  let e := Fin.castLEOrderEmb (le_max_left n m)
  let g := Fin.castLEOrderEmb (le_max_right n m)
  have hx := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff x) (hc n l e)
  have hy := congrArg (fun p : MvPolynomial (Fin m) ℚ => p.coeff y) (hc m l g)
  rw [MvPolynomial.coeff_killCompl] at hx hy
  change (P l).coeff (x.mapDomain e.toEmbedding) = _ at hx
  change (P l).coeff (y.mapDomain g.toEmbedding) = _ at hy
  rw [← embDomain_eq_mapDomain] at hx hy
  have hh : x.embDomain e.toEmbedding = y.embDomain g.toEmbedding := by
    apply Finsupp.embDomain_injective Fin.valEmbedding
    rw [← embDomain_trans_apply, ← embDomain_trans_apply]
    exact he
  rw [← hx,← hy,hh]

noncomputable def assembleSeries (P : ∀ n, MvPolynomial (Fin n) ℚ) :
    MvPowerSeries ℕ ℚ := fun d =>
  let hw := finite_support_in_window d
  (P hw.choose).coeff hw.choose_spec.choose

theorem assembleSeries_coeff {P : ∀ n, MvPolynomial (Fin n) ℚ}
    (hc : WindowCoherent P) {n : ℕ} (x : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (x.embDomain Fin.valEmbedding) (assembleSeries P) = (P n).coeff x := by
  let hw := finite_support_in_window (x.embDomain Fin.valEmbedding)
  change (P hw.choose).coeff hw.choose_spec.choose = _
  exact coefficient_eq_of_window_coherent hc _ _ hw.choose_spec.choose_spec

def restrictOrderToWindow (e : ℕ ↪o ℕ) (n : ℕ) : Fin n ↪o Fin (e n + 1) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨e i, (e.strictMono i.isLt).trans (Nat.lt_succ_self _)⟩)
    (fun _ _ h => Fin.lt_def.mpr (e.strictMono (Fin.lt_def.mp h)))

theorem assembleSeries_quasisymmetric {P : ∀ n, MvPolynomial (Fin n) ℚ}
    (hc : WindowCoherent P) : IsQuasisymmetric (assembleSeries P) := by
  intro e
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_killCompl]
  obtain ⟨n,x,hx⟩ := finite_support_in_window d
  let e' := restrictOrderToWindow e n
  have htrans : e'.toEmbedding.trans Fin.valEmbedding =
      (Fin.valEmbedding (n := n)).trans e.toEmbedding := by
    apply Function.Embedding.ext
    intro i
    rfl
  have hy : (x.embDomain e'.toEmbedding).embDomain Fin.valEmbedding =
      d.embDomain e.toEmbedding := by
    rw [← embDomain_trans_apply, htrans, embDomain_trans_apply, hx]
  have hres := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff x)
    (hc n (e n+1) e')
  rw [MvPolynomial.coeff_killCompl] at hres
  change (P (e n+1)).coeff (x.mapDomain e'.toEmbedding) = _ at hres
  rw [← embDomain_eq_mapDomain] at hres
  rw [← hy,assembleSeries_coeff hc,← hx,assembleSeries_coeff hc]
  exact hres

private theorem assembleSeries_homogeneous {P : ∀ n, MvPolynomial (Fin n) ℚ}
    (hc : WindowCoherent P) {n : ℕ} (hh : ∀ m, (P m).IsHomogeneous n) :
    (assembleSeries P).IsHomogeneous n := by
  intro d hd
  obtain ⟨m,x,hx⟩ := finite_support_in_window d
  rw [← hx, assembleSeries_coeff hc] at hd
  have he := hh m hd
  change Finsupp.weight (fun _ : Fin m => (1 : ℕ)) x = n at he
  change Finsupp.weight (fun _ : ℕ => (1 : ℕ)) d = n
  rw [← Finsupp.degree_eq_weight_one] at he
  rw [← Finsupp.degree_eq_weight_one, ← hx, embDomain_eq_mapDomain, degree_mapDomain]
  exact he

noncomputable def assemble {P : ∀ n, MvPolynomial (Fin n) ℚ}
    (hc : WindowCoherent P) {n : ℕ} (hh : ∀ m, (P m).IsHomogeneous n) : QSym :=
  ⟨assembleSeries P, assembleSeries_quasisymmetric hc,
    ⟨n, fun _ hd => MvPowerSeries.IsHomogeneous.coeff_eq_zero
      (assembleSeries_homogeneous hc hh) hd.ne'⟩⟩

private theorem assemble_window {P : ∀ n, MvPolynomial (Fin n) ℚ}
    (hc : WindowCoherent P) {n : ℕ} (hh : ∀ m, (P m).IsHomogeneous n) (m : ℕ) :
    window m (assemble hc hh) = P m := by
  apply MvPolynomial.ext
  intro d
  change (windowFun m (assemble hc hh)).coeff d = _
  rw [window_coeff]
  exact assembleSeries_coeff hc d

theorem window_ext {f g : QSym} (h : ∀ n, window n f = window n g) : f = g := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  obtain ⟨n,x,hx⟩ := finite_support_in_window d
  rw [← hx, ← window_coeff, ← window_coeff]
  exact congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff x) (h n)

private theorem tail_product {k : ℕ} {f : QSym} {P Q : ∀ n, MvPolynomial (Fin n) ℚ}
    (he : ∀ n ≥ k, P n * Q n = window n f) (n : ℕ) :
    removePrefix k P n * removePrefix k Q n = window n f := by
  unfold removePrefix
  rw [← map_mul, he _ (Nat.le_add_right k n), window_order_restrict]

private theorem assemble_tail_factors {k a b : ℕ} {f : QSym}
    {P Q : ∀ n, MvPolynomial (Fin n) ℚ}
    (he : ∀ n ≥ k, P n * Q n = window n f)
    (hP : ∀ n m (hn : k ≤ n) (hm : k ≤ m) (e : Fin n ↪o Fin m),
      FixesInitial hn hm e → MvPolynomial.killCompl e.injective (P m) = P n)
    (hQ : ∀ n m (hn : k ≤ n) (hm : k ≤ m) (e : Fin n ↪o Fin m),
      FixesInitial hn hm e → MvPolynomial.killCompl e.injective (Q m) = Q n)
    (hp : ∀ n ≥ k, (P n).IsHomogeneous a) (hq : ∀ n ≥ k, (Q n).IsHomogeneous b) :
    ∃ p q : QSym, p * q = f ∧ p.1.IsHomogeneous a ∧ q.1.IsHomogeneous b := by
  have hPt : WindowCoherent (removePrefix k P) := removePrefix_coherent hP
  have hQt : WindowCoherent (removePrefix k Q) := removePrefix_coherent hQ
  have hPh (n : ℕ) : (removePrefix k P n).IsHomogeneous a :=
    homogeneous_killCompl (e := (skipPrefix k n).toEmbedding) (hp _ (Nat.le_add_right k n))
  have hQh (n : ℕ) : (removePrefix k Q n).IsHomogeneous b :=
    homogeneous_killCompl (e := (skipPrefix k n).toEmbedding) (hq _ (Nat.le_add_right k n))
  refine ⟨assemble hPt hPh, assemble hQt hQh, ?_,
    assembleSeries_homogeneous hPt hPh, assembleSeries_homogeneous hQt hQh⟩
  apply window_ext
  intro n
  rw [map_mul,assemble_window,assemble_window]
  exact tail_product he n

private theorem window_irreducible_of_lower_irreducible {f : QSym} {d n m : ℕ}
    (hhom : f.1.IsHomogeneous d) (hnm : n ≤ m) (h : Irreducible (window n f)) :
    Irreducible (window m f) := by
  let e := Fin.castLEOrderEmb hnm
  let φ := MvPolynomial.killCompl (R := ℚ) e.injective
  have hφ : φ (window m f) = window n f := window_order_restrict e f
  have hnz : window m f ≠ 0 := fun hzero => h.ne_zero (by rw [← hφ,hzero,map_zero])
  refine ⟨fun hu => h.not_isUnit (hφ ▸ hu.map φ), ?_⟩
  intro p q hpq
  have he : window n f = φ p * φ q := by rw [← hφ,hpq,map_mul]
  have hf := window_homogeneous m hhom
  rw [hpq] at hf
  have hhom' := homogeneous_factors
    (left_ne_zero_of_mul (hpq ▸ hnz)) (right_ne_zero_of_mul (hpq ▸ hnz)) hf
  have hunit {g : MvPolynomial (Fin m) ℚ} (hg : g.IsHomogeneous g.totalDegree)
      (hg0 : g ≠ 0) (hu : IsUnit (φ g)) : IsUnit g := by
    have hdegree : (φ g).totalDegree = g.totalDegree :=
      (homogeneous_killCompl (e := e.toEmbedding) hg).totalDegree hu.ne_zero
    have hu' : (φ g).totalDegree = 0 :=
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have hd : g.totalDegree = 0 := hdegree.symm.trans hu'
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
    have hcc : g.coeff 0 ≠ 0 := fun hzero => hg0 (by rw [hC,hzero,map_zero])
    exact MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
      ⟨isUnit_iff_ne_zero.mpr hcc,hd⟩
  rcases h.isUnit_or_isUnit he with hu | hu
  · exact Or.inl (hunit hhom'.1 (left_ne_zero_of_mul (hpq ▸ hnz)) hu)
  · exact Or.inr (hunit hhom'.2 (right_ne_zero_of_mul (hpq ▸ hnz)) hu)

theorem irreducible_window_eventually {f : QSym} {d : ℕ}
    (hf : Irreducible f) (hhom : f.1.IsHomogeneous d) (hd : 0 < d) :
    ∃ k : ℕ, ∀ n ≥ k, Irreducible (window n f) := by
  classical
  obtain ⟨k,hstab⟩ := window_factor_set_eventually_constant hf.ne_zero hhom
  have hk : window k f ≠ 0 := (hstab k le_rfl).1
  refine ⟨k, fun n hn => window_irreducible_of_lower_irreducible hhom hn ?_⟩
  by_contra hbad
  have hknu : ¬IsUnit (window k f) := by
    intro hu
    have hz := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [(window_homogeneous k hhom).totalDegree hk] at hz
    omega
  obtain ⟨p,hp,hpd⟩ := WfDvdMonoid.exists_irreducible_factor hknu hk
  obtain ⟨P,Q,hfact,hcoh⟩ := coherent_factorizations hhom hstab hp hpd
  have hdegrees (n : ℕ) (hn : k ≤ n) :
      (P n).IsHomogeneous p.totalDegree ∧
        (Q n).IsHomogeneous (d - p.totalDegree) := by
    have hwin := window_homogeneous n hhom
    have he := (hfact n hn).1
    have hp0 := (hfact n hn).2.1.ne_zero
    have hq0 : Q n ≠ 0 := right_ne_zero_of_mul (he ▸ (hstab n hn).1)
    rw [← he] at hwin
    have hh := homogeneous_factors hp0 hq0 hwin
    have hpdegree :=
      (homogeneous_killCompl (e := Fin.castLEEmb hn) hh.1)
    rw [(hfact n hn).2.2] at hpdegree
    have heq : p.totalDegree = (P n).totalDegree := hpdegree.totalDegree hp.ne_zero
    have hsum := hwin.totalDegree (mul_ne_zero hp0 hq0)
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0, ← heq] at hsum
    rw [← heq] at hh
    convert hh using 2
    omega
  have hpdegree : 0 < p.totalDegree := by
    by_contra he
    have hz : p.totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
    have hnz : p.coeff 0 ≠ 0 := fun h => hp.ne_zero (by rw [hC,h,map_zero])
    exact hp.not_isUnit (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
      ⟨isUnit_iff_ne_zero.mpr hnz,hz⟩)
  have hqdegree : 0 < d - p.totalDegree := by
    by_contra h
    have hQ := (hdegrees k le_rfl).2
    have hn : d - p.totalDegree = 0 := by omega
    rw [hn] at hQ
    have hkprod := (hfact k le_rfl).1
    have hq0 : Q k ≠ 0 := right_ne_zero_of_mul (hkprod ▸ hk)
    have hz := hQ.totalDegree hq0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
    have hnz : (Q k).coeff 0 ≠ 0 := fun h => hq0 (by rw [hC,h,map_zero])
    have hu : IsUnit (Q k) := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
      ⟨isUnit_iff_ne_zero.mpr hnz,hz⟩
    have hass : Associated (P k) (window k f) :=
      hkprod ▸ associated_mul_unit_right (P k) (Q k) hu
    exact hbad (hass.irreducible_iff.mp (hfact k le_rfl).2.1)
  obtain ⟨a,b,hab,hah,hbh⟩ := assemble_tail_factors
    (fun n hn => (hfact n hn).1)
    (fun n m hn hm e he => (hcoh n m hn hm e he).1)
    (fun n m hn hm e he => (hcoh n m hn hm e he).2)
    (fun n hn => (hdegrees n hn).1) (fun n hn => (hdegrees n hn).2)
  have hprod : a*b ≠ 0 := hab ▸ hf.ne_zero
  have ha := sizeBound_of_homogeneous (left_ne_zero_of_mul hprod) hah
  have hb := sizeBound_of_homogeneous (right_ne_zero_of_mul hprod) hbh
  rcases hf.isUnit_or_isUnit hab.symm with hu | hu
  · exact not_unit_of_positive_bound (ha ▸ hpdegree) hu
  · exact not_unit_of_positive_bound (hb ▸ hqdegree) hu

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end
