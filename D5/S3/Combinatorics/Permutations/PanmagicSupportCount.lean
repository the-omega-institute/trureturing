/- GID: D5/S3/Combinatorics/Permutations/PanmagicSupportCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutations/PanmagicSupportCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counts the affine panmagic frequency support by prime power and the Chinese remainder theorem. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card

namespace D5.Combinatorics.Permutations.KoshkinLeePanmagicSpan

def Allowed {R : Type*} [CommRing R] (a : R) : Prop :=
  IsUnit a ∧ IsUnit (a - 1) ∧ IsUnit (a + 1)

def Support (R : Type*) [CommRing R] : Set (R × R) :=
  {z | ∃ a : R, Allowed a ∧ z.1 = -(a * z.2)}

private theorem allowed_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (a : R) : Allowed (e a) ↔ Allowed a := by
  unfold Allowed
  rw [← e.map_one, ← e.map_sub, ← e.map_add]
  have preserves (x : R) : IsUnit (e x) ↔ IsUnit x :=
    ⟨fun h => by simpa using h.map e.symm.toMonoidHom, fun h => h.map e.toMonoidHom⟩
  exact and_congr (preserves _) (and_congr (preserves _) (preserves _))

private theorem isUnit_pair {R S : Type*} [CommRing R] [CommRing S] (x : R × S) :
    IsUnit x ↔ IsUnit x.1 ∧ IsUnit x.2 := by
  simp only [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y, h⟩
    exact ⟨⟨y.1, congrArg Prod.fst h⟩, ⟨y.2, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    exact ⟨(r, s), Prod.ext hr hs⟩

private theorem allowed_pair {R S : Type*} [CommRing R] [CommRing S] (a : R × S) :
    Allowed a ↔ Allowed a.1 ∧ Allowed a.2 := by
  simp only [Allowed, isUnit_pair, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.fst_one, Prod.snd_one]
  tauto

/-- The local frequency witnesses assemble independently over a product ring. -/
private def supportProdEquiv (R S : Type*) [CommRing R] [CommRing S] :
    ↥(Support (R × S)) ≃ ↥(Support R) × ↥(Support S) := by
  refine ((Equiv.prodProdProdComm R S R S).subtypeEquiv
    (q := fun z => z.1 ∈ Support R ∧ z.2 ∈ Support S) ?_).trans Equiv.subtypeProdEquivProd
  intro z
  change (∃ a : R × S, Allowed a ∧ z.1 = -(a * z.2)) ↔
    ((z.1.1, z.2.1) ∈ Support R ∧ (z.1.2, z.2.2) ∈ Support S)
  constructor
  · rintro ⟨a, ha, hz⟩
    obtain ⟨hr, hs⟩ := (allowed_pair a).1 ha
    exact ⟨⟨a.1, hr, congrArg Prod.fst hz⟩, ⟨a.2, hs, congrArg Prod.snd hz⟩⟩
  · rintro ⟨⟨a, ha, hr⟩, ⟨b, hb, hs⟩⟩
    exact ⟨(a, b), (allowed_pair _).2 ⟨ha, hb⟩, Prod.ext hr hs⟩

/-- Support is preserved by ring isomorphisms. -/
private def supportCongr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    ↥(Support R) ≃ ↥(Support S) :=
  (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv (fun z => by
    change (∃ a : R, Allowed a ∧ z.1 = -(a * z.2)) ↔
      (∃ a : S, Allowed a ∧ e z.1 = -(a * e z.2))
    constructor
    · rintro ⟨a, ha, hz⟩
      exact ⟨e a, (allowed_equiv e a).2 ha, by simpa using congrArg e hz⟩
    · rintro ⟨a, ha, hz⟩
      obtain ⟨b, rfl⟩ := e.surjective a
      exact ⟨b, (allowed_equiv e b).1 ha, e.injective (by simpa using hz)⟩)

/-- Coprime moduli give multiplicative support cardinality. -/
private theorem support_card_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card ↥(Support (ZMod (m * n))) =
      Nat.card ↥(Support (ZMod m)) * Nat.card ↥(Support (ZMod n)) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    ((supportCongr (ZMod.chineseRemainder h)).trans (supportProdEquiv _ _))

open Finset

private def reduce (m p : ℕ) : ZMod (m * p) →+* ZMod p :=
  ZMod.castHom (dvd_mul_left p m) _

private def residueEquiv (m p : ℕ) [NeZero m] [NeZero p] [NeZero (m * p)] :
    ZMod (m * p) ≃ Fin m × ZMod p :=
  ((ZMod.finEquiv _).symm.toEquiv.trans finProdFinEquiv.symm).trans
    ((Equiv.refl _).prodCongr (ZMod.finEquiv _).toEquiv)

private theorem finEquiv_apply_natCast (n : ℕ) [NeZero n] (y : Fin n) :
    ZMod.finEquiv n y = (y.val : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact (ZMod.natCast_zmod_val (ZMod.finEquiv _ y)).symm

private theorem residueEquiv_snd (m p : ℕ) [NeZero m] [NeZero p] [NeZero (m * p)]
    (x : ZMod (m * p)) : (residueEquiv m p x).2 = reduce m p x := by
  obtain ⟨y, rfl⟩ := (ZMod.finEquiv (m * p)).surjective x
  have hy := (ZMod.finEquiv (m * p)).symm_apply_apply y
  change ZMod.finEquiv p ((ZMod.finEquiv (m * p)).symm
    (ZMod.finEquiv (m * p) y)).modNat = _
  rw [hy]
  rw [finEquiv_apply_natCast, finEquiv_apply_natCast, map_natCast]
  exact ZMod.natCast_mod _ _


private theorem unit_reduce_pow {p e : ℕ} (hp : p.Prime) (x : ZMod (p ^ e * p)) :
    IsUnit x ↔ reduce (p ^ e) p x ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ e * p) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [ZMod.isUnit_iff_coprime, map_natCast, Ne, ZMod.natCast_eq_zero_iff, ← pow_succ]
  rw [Nat.coprime_pow_right_iff (Nat.succ_pos e), Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd hp]

private theorem allowed_reduce_pow {p e : ℕ} (hp : p.Prime) (x : ZMod (p ^ e * p)) :
    Allowed x ↔ Allowed (reduce (p ^ e) p x) := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [Allowed, ← map_one (reduce (p ^ e) p), ← map_sub, ← map_add]
  rw [unit_reduce_pow hp, unit_reduce_pow hp, unit_reduce_pow hp]
  simp only [isUnit_iff_ne_zero]

private theorem card_preimage_reduce {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m * p)]
    (P : ZMod p → Prop) :
    Nat.card {x : ZMod (m * p) // P (reduce m p x)} = m * Nat.card {x : ZMod p // P x} := by
  let e := (residueEquiv m p).subtypeEquiv (q := fun z => P z.2)
    (fun x => by rw [residueEquiv_snd])
  let e' : {z : Fin m × ZMod p // P z.2} ≃ Fin m × {x : ZMod p // P x} :=
    { toFun := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e.trans e'), Nat.card_prod, Nat.card_fin]

private theorem card_neq_zero (p : ℕ) [NeZero p] :
    Nat.card {x : ZMod p // x ≠ 0} = p - 1 := by
  classical
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl (fun x : ZMod p => x = 0), ZMod.card]
  simp

private theorem card_allowed_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    Nat.card {x : ZMod p // Allowed x} = p - 3 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let bad : Finset (ZMod p) := {0, 1, -1}
  have h21 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hneg : (1 : ZMod p) ≠ -1 := by
    intro h
    apply h21
    calc
      (2 : ZMod p) = 1 + 1 := (one_add_one_eq_two).symm
      _ = 0 := by nth_rw 1 [h]; simp
  have hcard : bad.card = 3 := by simp [bad, hneg]
  have he (x : ZMod p) : Allowed x ↔ x ∉ bad := by
    simp [Allowed, bad, isUnit_iff_ne_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  let e := (Equiv.refl (ZMod p)).subtypeEquiv (q := fun x => x ∉ bad) he
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl (· ∈ bad), ZMod.card, Fintype.card_coe, hcard]

/-- Count pairs with an invertible second frequency by the unique slope and that frequency. -/
private noncomputable def unitFrequencyEquiv (R : Type*) [CommRing R] :
    {z : R × R // z ∈ Support R ∧ IsUnit z.2} ≃
      {a : R // Allowed a} × {s : R // IsUnit s} := by
  refine (Equiv.ofBijective (fun w : {a : R // Allowed a} × {s : R // IsUnit s} =>
    (⟨(-(w.1.val * w.2.val), w.2.val), ⟨w.1.val, w.1.property, rfl⟩, w.2.property⟩ :
      {z : R × R // z ∈ Support R ∧ IsUnit z.2})) ?_).symm
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨s, hs⟩⟩ ⟨⟨a', ha'⟩, ⟨s', hs'⟩⟩ h
    have heq := congrArg Subtype.val h
    have hss : s = s' := congrArg Prod.snd heq
    subst s'
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext rfl)
    have hr := neg_injective (congrArg Prod.fst heq)
    obtain ⟨u, rfl⟩ := hs
    exact u.mulLeft.injective (by simpa [mul_comm] using hr)
  · rintro ⟨⟨r, s⟩, ⟨a, ha, hr⟩, hs⟩
    exact ⟨(⟨a, ha⟩, ⟨s, hs⟩), Subtype.ext (Prod.ext hr.symm rfl)⟩


section Scale
variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m * p)]

private def scale (x : ZMod m) : ZMod (m * p) := (x.val * p : ℕ)

private def reduceLeft : ZMod (m * p) →+* ZMod m := ZMod.castHom (dvd_mul_right m p) _

omit [NeZero (m * p)] in
private theorem scale_val (x : ZMod m) : (scale (p := p) x).val = x.val * p :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right x.val_lt (NeZero.pos p))

omit [NeZero (m * p)] in
private theorem scale_injective : Function.Injective (scale (m := m) (p := p)) := by
  intro x y h
  apply ZMod.val_injective m
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos p)
    ((scale_val x).symm.trans ((congrArg ZMod.val h).trans (scale_val y)))

omit [NeZero m] [NeZero p] in
private theorem scale_reduceLeft (y : ZMod (m * p)) :
    scale (reduceLeft y) = (p : ZMod (m * p)) * y := by
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [map_natCast, scale, ZMod.val_natCast, ← Nat.cast_mul]
  apply ZMod.val_injective (m * p)
  simp only [ZMod.val_natCast]
  rw [Nat.mul_comm p k, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
    Nat.mod_mod]

omit [NeZero m] [NeZero p] in
private theorem scale_neg_mul (a : ZMod (m * p)) (x : ZMod m) :
    scale (p := p) (-(reduceLeft a * x)) = -(a * scale (p := p) x) := by
  obtain ⟨y, rfl⟩ := ZMod.castHom_surjective (dvd_mul_right m p) x
  change scale (-(reduceLeft a * reduceLeft y)) = -(a * scale (reduceLeft y))
  rw [← map_mul, ← map_neg, scale_reduceLeft, scale_reduceLeft]
  ring

private theorem exists_scale_iff (z : ZMod (m * p)) :
    (∃ x : ZMod m, scale x = z) ↔ reduce m p z = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [scale, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  · intro h
    have hd : p ∣ z.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      exact (ZMod.cast_eq_val z).symm.trans h
    obtain ⟨k, hk⟩ := hd
    have hkm : k < m := by
      have hz := z.val_lt
      rw [hk, Nat.mul_comm p k] at hz
      exact Nat.lt_of_mul_lt_mul_right hz
    refine ⟨(k : ZMod m), ?_⟩
    apply ZMod.val_injective (m * p)
    rw [scale_val, ZMod.val_natCast_of_lt hkm, hk, Nat.mul_comm]

end Scale

private theorem allowed_top_iff_left {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (a : ZMod (p ^ e * p)) :
    Allowed a ↔ Allowed (reduceLeft (p := p) a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [allowed_reduce_pow hp a]
  change _ ↔ Allowed (reduceLeft a : ZMod (p ^ k * p))
  rw [allowed_reduce_pow hp (reduceLeft a : ZMod (p ^ k * p))]
  have h := DFunLike.congr_fun
    (ZMod.castHom_comp (dvd_mul_left p (p ^ k)) (dvd_mul_right (p ^ (k + 1)) p)) a
  exact Iff.of_eq (congrArg Allowed h.symm)

private noncomputable def nonunitFrequencyEquiv {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    {z : ZMod (p ^ e * p) × ZMod (p ^ e * p) //
      z ∈ Support (ZMod (p ^ e * p)) ∧ ¬ IsUnit z.2} ≃ ↥(Support (ZMod (p ^ e))) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : NeZero (p ^ e * p) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero⟩
  let f (w : ↥(Support (ZMod (p ^ e)))) :
      {z : ZMod (p ^ e * p) × ZMod (p ^ e * p) //
        z ∈ Support (ZMod (p ^ e * p)) ∧ ¬ IsUnit z.2} :=
    ⟨(scale w.val.1, scale w.val.2), by
      constructor
      · obtain ⟨a, ha, hz⟩ := w.property
        obtain ⟨b, hb⟩ := ZMod.castHom_surjective (dvd_mul_right (p ^ e) p) a
        change reduceLeft b = a at hb
        refine ⟨b, (allowed_top_iff_left hp he b).2 (hb.symm ▸ ha), ?_⟩
        change scale w.val.1 = -(b * scale w.val.2)
        rw [← scale_neg_mul, hb, hz]
      · rw [unit_reduce_pow hp, not_not]
        exact (exists_scale_iff _).1 ⟨w.val.2, rfl⟩⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro x y h
    have hh := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (scale_injective (congrArg Prod.fst hh))
      (scale_injective (congrArg Prod.snd hh)))
  · rintro ⟨⟨r, s⟩, ⟨a, ha, hr⟩, hs⟩
    have hs0 : reduce (p ^ e) p s = 0 := by
      simpa only [unit_reduce_pow hp, not_not] using hs
    obtain ⟨x, hx⟩ := (exists_scale_iff s).2 hs0
    refine ⟨⟨(-(reduceLeft a * x), x), reduceLeft a,
      (allowed_top_iff_left hp he a).1 ha, rfl⟩, Subtype.ext (Prod.ext ?_ hx)⟩
    change scale (-(reduceLeft a * x)) = r
    rw [scale_neg_mul, hx]
    exact hr.symm


private theorem support_split (R : Type*) [CommRing R] [Finite R] :
    Nat.card ↥(Support R) =
      Nat.card {z : R × R // z ∈ Support R ∧ IsUnit z.2} +
      Nat.card {z : R × R // z ∈ Support R ∧ ¬ IsUnit z.2} := by
  classical
  let P (x : ↥(Support R)) := IsUnit x.val.2
  let e (Q : R × R → Prop) :
      {z : ↥(Support R) // Q z.val} ≃ {z : R × R // z ∈ Support R ∧ Q z} :=
    { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Nat.card ({z : ↥(Support R) // P z} ⊕ {z : ↥(Support R) // ¬ P z}) :=
      Nat.card_congr (Equiv.sumCompl P).symm
    _ = _ := by
      rw [Nat.card_sum, Nat.card_congr (e (fun z => IsUnit z.2)),
        Nat.card_congr (e (fun z => ¬ IsUnit z.2))]

private theorem unit_frequency_count {p e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    Nat.card {z : ZMod (p ^ e * p) × ZMod (p ^ e * p) //
      z ∈ Support (ZMod (p ^ e * p)) ∧ IsUnit z.2} =
      (p - 1) * (p - 3) * p ^ (2 * e) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ e * p) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero⟩
  rw [Nat.card_congr (unitFrequencyEquiv _), Nat.card_prod]
  have ha := Nat.card_congr ((Equiv.refl (ZMod (p ^ e * p))).subtypeEquiv
    (q := fun x => Allowed (reduce (p ^ e) p x)) (allowed_reduce_pow (e := e) hp))
  have hs := Nat.card_congr ((Equiv.refl (ZMod (p ^ e * p))).subtypeEquiv
    (q := fun x => reduce (p ^ e) p x ≠ 0) (unit_reduce_pow (e := e) hp))
  change Nat.card {x : ZMod (p ^ e * p) // Allowed x} *
    Nat.card {x : ZMod (p ^ e * p) // IsUnit x} = _
  rw [ha, hs, card_preimage_reduce Allowed, card_preimage_reduce (· ≠ 0),
    card_allowed_prime hp h5, card_neq_zero, mul_comm 2 e, pow_mul, pow_two]
  ac_rfl

private theorem support_card_one : Nat.card ↥(Support (ZMod 1)) = 1 := by
  let : Nonempty ↥(Support (ZMod 1)) :=
    ⟨⟨(1, 1), 1, ⟨isUnit_one, by rw [Subsingleton.elim (1 - 1 : ZMod 1) 1]; exact isUnit_one,
      by rw [Subsingleton.elim (1 + 1 : ZMod 1) 1]; exact isUnit_one⟩, Subsingleton.elim _ _⟩⟩
  exact Nat.card_unique

private theorem nonunit_prime_count {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    Nat.card {z : ZMod p × ZMod p // z ∈ Support (ZMod p) ∧ ¬ IsUnit z.2} = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hex : Nonempty {x : ZMod p // Allowed x} := by
    by_contra! h
    have hc := card_allowed_prime hp h5
    rw [show Nat.card {x : ZMod p // Allowed x} = 0 by simp] at hc
    omega
  obtain ⟨⟨a, ha⟩⟩ := hex
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨(0, 0), ⟨a, ha, by simp⟩, by simp⟩, ?_⟩
  rintro ⟨⟨r, s⟩, ⟨b, hb, hr⟩, hs⟩
  have hzs : s = 0 := not_not.mp (mt isUnit_iff_ne_zero.mpr hs)
  have hzr : r = 0 := by simpa [hzs] using hr
  exact Subtype.ext (Prod.ext hzr hzs)

def localFactor (p e : ℕ) : ℕ :=
  1 + (p - 1) * (p - 3) * ∑ j ∈ range e, p ^ (2 * j)

private theorem support_card_prime_power {p e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    Nat.card ↥(Support (ZMod (p ^ e))) = localFactor p e := by
  induction e with
  | zero =>
    rw [pow_zero, support_card_one]
    simp only [localFactor, range_zero, sum_empty, Nat.mul_zero, Nat.add_zero]
  | succ e ih =>
    let : NeZero (p ^ e * p) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero⟩
    change Nat.card ↥(Support (ZMod (p ^ e * p))) = _
    rw [support_split, unit_frequency_count hp h5]
    have hnon : Nat.card {z : ZMod (p ^ e * p) × ZMod (p ^ e * p) //
        z ∈ Support (ZMod (p ^ e * p)) ∧ ¬ IsUnit z.2} = localFactor p e := by
      by_cases he : e = 0
      · subst e
        simp only [localFactor, range_zero, sum_empty, Nat.mul_zero, Nat.add_zero]
        exact Eq.mp (congrArg (fun q : ℕ =>
          Nat.card {z : ZMod q × ZMod q // z ∈ Support (ZMod q) ∧ ¬ IsUnit z.2} = 1)
          (show p = p ^ 0 * p by simp)) (nonunit_prime_count hp h5)
      · exact (Nat.card_congr (nonunitFrequencyEquiv hp he)).trans ih
    rw [hnon]
    simp only [localFactor, sum_range_succ, Nat.mul_add]
    ac_rfl

theorem support_card_factorization {n : ℕ} (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    Nat.card ↥(Support (ZMod n)) =
      ∏ p ∈ n.primeFactors, localFactor p (n.factorization p) := by
  have hn : n ≠ 0 := fun hz => h2 (hz.symm ▸ dvd_zero 2)
  rw [Nat.multiplicative_factorization (fun m => Nat.card ↥(Support (ZMod m)))
    (fun _ _ h => support_card_mul h) support_card_one hn,
    Nat.prod_factorization_eq_prod_primeFactors]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hp2 : p ≠ 2 := by rintro rfl; exact h2 hd
  have hp3 : p ≠ 3 := by rintro rfl; exact h3 hd
  have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hprime
  exact support_card_prime_power hprime (by have := hprime.two_le; omega)

end D5.Combinatorics.Permutations.KoshkinLeePanmagicSpan
