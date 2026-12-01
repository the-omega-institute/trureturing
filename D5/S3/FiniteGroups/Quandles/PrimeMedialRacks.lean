/- GID: D5/S3/FiniteGroups/Quandles/PrimeMedialRacks
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/Quandles/PrimeMedialRacks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The prime-order medial rack and quandle counts of Vojtěchovský and Yang. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Quandle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-! Prime-order medial racks outside the 2-reductive classes are affine quandles. -/

namespace D5.S3.FiniteGroups.Quandles.PrimeMedialRacks

open scoped _root_.Quandles IsMulCommutative
open Rack MulAction

/-- The four-variable 2-reductive identity for a left rack. -/
def TwoReductive (R : Type*) [Rack R] : Prop :=
  ∀ x y u v : R, (x ◃ u) ◃ v = (y ◃ u) ◃ v

variable {R : Type*} [Rack R]

private theorem twoReductive_iff :
    TwoReductive R ↔ ∀ x u : R, act' (x ◃ u) = act' u := by
  constructor
  · intro h x u
    ext v
    have hu : act' (u ◃ u) = act' u := by rw [ad_conj]; simp
    exact (h x u u v).trans (congrArg (fun g : Equiv.Perm R => g v) hu)
  · intro h x y u v
    exact congrArg (fun g : Equiv.Perm R => g v) ((h x u).trans (h y u).symm)

private theorem twoReductive_iff_commute :
    TwoReductive R ↔ ∀ x u : R, Commute (act' x) (act' u) := by
  rw [twoReductive_iff]
  constructor
  · intro h x u
    have he := h x u
    rw [ad_conj, mul_inv_eq_iff_eq_mul] at he
    exact he
  · intro h x u
    rw [ad_conj, mul_inv_eq_iff_eq_mul]
    exact (h x u).eq

private theorem twoReductive_medial (h : TwoReductive R) : Rack.IsAbelian R := by
  have ht := twoReductive_iff.mp h
  intro x u v y
  change act' (x ◃ u) (act' v y) = act' (x ◃ v) (act' u y)
  rw [ht, ht]
  exact congrArg (fun g : Equiv.Perm R => g y) (twoReductive_iff_commute.mp h u v).eq

private def displacement (R : Type*) [Rack R] : Subgroup (Equiv.Perm R) :=
  Subgroup.closure {g | ∃ x y : R, g = act' x * (act' y)⁻¹}

local notation "D" => displacement R

private theorem generator_mem (x y : R) : act' x * (act' y)⁻¹ ∈ D :=
  Subgroup.subset_closure ⟨x, y, rfl⟩

private theorem displacement_eq_based (e : R) :
    D = Subgroup.closure (Set.range fun x : R => act' x * (act' e)⁻¹) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨x, y, rfl⟩
    have hx := Subgroup.subset_closure (Set.mem_range_self (f := fun x : R =>
      act' x * (act' e)⁻¹) x)
    have hy := Subgroup.subset_closure (Set.mem_range_self (f := fun x : R =>
      act' x * (act' e)⁻¹) y)
    have hm : (act' x * (act' e)⁻¹) * (act' y * (act' e)⁻¹)⁻¹ ∈
        Subgroup.closure (Set.range fun z : R => act' z * (act' e)⁻¹) :=
      Subgroup.mul_mem _ hx (Subgroup.inv_mem _ hy)
    have heq : (act' x * (act' e)⁻¹) * (act' y * (act' e)⁻¹)⁻¹ =
        act' x * (act' y)⁻¹ := by group
    rwa [heq] at hm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact generator_mem x e

private theorem displacement_commutative (h : Rack.IsAbelian R) (e : R) :
    IsMulCommutative D := by
  rw [displacement_eq_based e]
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
  have hm : act' (e ◃ x) * act' y = act' (e ◃ y) * act' x := by
    ext z
    exact h e x y z
  rw [ad_conj, ad_conj] at hm
  have step := congrArg (fun g : Equiv.Perm R => (act' e)⁻¹ * g * (act' e)⁻¹) hm
  change act' x * (act' e)⁻¹ * (act' y * (act' e)⁻¹) =
    act' y * (act' e)⁻¹ * (act' x * (act' e)⁻¹)
  convert step using 1 <;> group

private theorem displacement_equivariant (g : Equiv.Perm R) (hg : g ∈ D) :
    ∀ x : R, act' (g x) = g * act' x * g⁻¹ := by
  have mul_rule (a b : Equiv.Perm R)
      (ha : ∀ x, act' (a x) = a * act' x * a⁻¹)
      (hb : ∀ x, act' (b x) = b * act' x * b⁻¹) (x : R) :
      act' ((a * b) x) = (a * b) * act' x * (a * b)⁻¹ := by
    change act' (a (b x)) = _
    rw [ha, hb]
    group
  have inv_rule (a : Equiv.Perm R)
      (ha : ∀ x, act' (a x) = a * act' x * a⁻¹) (x : R) :
      act' (a⁻¹ x) = a⁻¹ * act' x * a := by
    have he := ha (a⁻¹ x)
    change act' (a (a.symm x)) = _ at he
    rw [a.apply_symm_apply] at he
    rw [he]
    group
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨x, y, rfl⟩ := hg
    exact mul_rule _ _ (ad_conj x) (by simpa using inv_rule (act' y) (ad_conj y))
  | one => simp
  | mul a b _ _ ha hb => exact mul_rule a b ha hb
  | inv a _ ha => simpa using inv_rule a ha

private def centralizer (e : R) : Subgroup D :=
  (Subgroup.centralizer {act' e}).comap (displacement R).subtype

private theorem mem_centralizer_iff (e : R) (g : D) :
    g ∈ centralizer e ↔ Commute (g : Equiv.Perm R) (act' e) := by
  change (g : Equiv.Perm R) ∈ Subgroup.centralizer {act' e} ↔ _
  exact Subgroup.mem_centralizer_singleton_iff

private theorem commute_left_iff [IsMulCommutative D] (e x : R) (g : D) :
    Commute (g : Equiv.Perm R) (act' x) ↔ g ∈ centralizer e := by
  rw [mem_centralizer_iff]
  let d : D := ⟨act' e * (act' x)⁻¹, generator_mem e x⟩
  have hd : Commute (g : Equiv.Perm R) (d : Equiv.Perm R) :=
    (Commute.all g d).map (displacement R).subtype
  have he : (d : Equiv.Perm R) * act' x = act' e := by
    change act' e * (act' x)⁻¹ * act' x = act' e
    simp
  rw [← he]
  constructor
  · exact hd.mul_right
  · intro h
    apply mul_left_cancel (a := (d : Equiv.Perm R))
    calc
      (d : Equiv.Perm R) * ((g : Equiv.Perm R) * act' x) =
          (g : Equiv.Perm R) * (d * act' x) := by rw [← mul_assoc, ← mul_assoc, hd.eq]
      _ = (d * act' x) * g := h.eq
      _ = (d : Equiv.Perm R) * (act' x * g) := mul_assoc _ _ _

private theorem stabilizer_le_centralizer [IsMulCommutative D] (e x : R) :
    stabilizer D x ≤ centralizer e := by
  intro g hg
  have hfix : (g : Equiv.Perm R) x = x := hg
  have he := displacement_equivariant g g.property x
  rw [hfix, eq_mul_inv_iff_mul_eq] at he
  exact (commute_left_iff e x g).mp he.symm

-- Every stabilizer lies in the same centralizer, so its index divides
-- each summand of the orbit partition.
private theorem centralizer_index_dvd_card [Finite R] [IsMulCommutative D] (e : R) :
    (centralizer e).index ∣ Nat.card R := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let := fun a : MulAction.orbitRel.Quotient D R => Fintype.ofFinite (orbit D a.out)
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (selfEquivSigmaOrbits D R), Fintype.card_sigma]
  apply Finset.dvd_sum
  intro a _
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (orbitEquivQuotientStabilizer D a.out), ← Subgroup.index_eq_card]
  exact Subgroup.index_dvd_of_le (stabilizer_le_centralizer e a.out)

private theorem reductive_of_index_one [IsMulCommutative D] (e : R)
    (h : (centralizer e).index = 1) : TwoReductive R := by
  have htop := (Subgroup.index_eq_one (H := centralizer e)).mp h
  apply twoReductive_iff_commute.mpr
  intro x y
  let d : D := ⟨act' x * (act' y)⁻¹, generator_mem x y⟩
  have hd : d ∈ centralizer e := by simp [htop]
  have hc := (commute_left_iff e y d).mpr hd
  have he : (d : Equiv.Perm R) * act' y = act' x := by
    change act' x * (act' y)⁻¹ * act' y = act' x
    simp
  rw [← he]
  exact hc.mul_left (Commute.refl _)

private theorem centralizer_index_eq_prime [Finite R] [IsMulCommutative D] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card R = p) (hn : ¬ TwoReductive R) (e : R) :
    (centralizer e).index = p := by
  have hd := centralizer_index_dvd_card e
  rw [hcard] at hd
  exact ((Nat.dvd_prime hp).mp hd).resolve_left (fun h => hn (reductive_of_index_one e h))

private theorem orbit_eq_univ [Finite R] [IsMulCommutative D] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card R = p) (hn : ¬ TwoReductive R) (e : R) :
    orbit D e = Set.univ := by
  have hi := centralizer_index_eq_prime hp hcard hn e
  have hdvd : p ∣ Nat.card (orbit D e) := by
    rw [Nat.card_congr (orbitEquivQuotientStabilizer D e), ← Subgroup.index_eq_card, ← hi]
    exact Subgroup.index_dvd_of_le (stabilizer_le_centralizer e e)
  have hn0 : 0 < Nat.card (orbit D e) := by
    let : Nonempty (orbit D e) := ⟨⟨e, mem_orbit_self e⟩⟩
    exact Nat.card_pos
  classical
  let : Fintype R := Fintype.ofFinite R
  let : Fintype (orbit D e) := Fintype.ofFinite _
  have heq : Nat.card (orbit D e) = Nat.card R := by
    have hle := Nat.card_le_card_of_injective (f := Subtype.val)
      (Subtype.val_injective : Function.Injective (Subtype.val : orbit D e → R))
    rw [hcard] at hle ⊢
    exact le_antisymm hle (Nat.le_of_dvd hn0 hdvd)
  have hs := (Fintype.bijective_iff_injective_and_card
    (f := (Subtype.val : orbit D e → R))).mpr ⟨Subtype.val_injective, by
      simpa only [Nat.card_eq_fintype_card] using heq⟩
  exact Set.eq_univ_of_forall fun x => by
    obtain ⟨y, rfl⟩ := hs.surjective x
    exact y.property


private theorem regular_at [IsMulCommutative D] (e : R) (ht : orbit D e = Set.univ) :
    Function.Bijective (fun g : D => (g : Equiv.Perm R) e) := by
  have reaches (x : R) : ∃ g : D, (g : Equiv.Perm R) e = x :=
    show x ∈ orbit D e by rw [ht]; exact Set.mem_univ _
  refine ⟨?_, reaches⟩
  intro g h heq
  apply Subtype.ext
  ext x
  obtain ⟨d, rfl⟩ := reaches x
  have hg : Commute (g : Equiv.Perm R) (d : Equiv.Perm R) :=
    (Commute.all g d).map (displacement R).subtype
  have hh : Commute (h : Equiv.Perm R) (d : Equiv.Perm R) :=
    (Commute.all h d).map (displacement R).subtype
  change ((g : Equiv.Perm R) * d) e = ((h : Equiv.Perm R) * d) e
  rw [hg.eq, hh.eq]
  exact congrArg (d : Equiv.Perm R) heq

private theorem idempotent_of_regular [IsMulCommutative D] (e : R)
    (hK : centralizer e = ⊥) (ht : ∀ x : R, orbit D x = Set.univ) :
    ∀ x : R, x ◃ x = x := by
  have hi : Function.Injective (act' : R → Equiv.Perm R) := by
    intro x y heq
    obtain ⟨d, hd⟩ := (regular_at x (ht x)).surjective y
    change (d : Equiv.Perm R) x = y at hd
    have hc := displacement_equivariant d d.property x
    rw [hd, ← heq, eq_mul_inv_iff_mul_eq] at hc
    have hm := (commute_left_iff e x d).mp hc.symm
    have h1 : d = 1 := by simpa [hK] using hm
    simpa [h1] using hd
  intro x
  apply hi
  rw [ad_conj]
  simp

private theorem conjugates_displacement (e : R) (d : D) :
    MulAut.conj (act' e) (d : Equiv.Perm R) ∈ D := by
  have hm : D ≤ (displacement R).comap (MulAut.conj (act' e)).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, y, rfl⟩
    change MulAut.conj (act' e) (act' x * (act' y)⁻¹) ∈ D
    rw [map_mul, map_inv, MulAut.conj_apply, MulAut.conj_apply, ← ad_conj, ← ad_conj]
    exact generator_mem (e ◃ x) (e ◃ y)
  exact hm d.property

private def conjugation (e : R) : D →* D where
  toFun d := ⟨MulAut.conj (act' e) (d : Equiv.Perm R), conjugates_displacement e d⟩
  map_one' := Subtype.ext (map_one (MulAut.conj (act' e)))
  map_mul' d g := Subtype.ext (map_mul (MulAut.conj (act' e)) d.val g.val)

private theorem additive_scalar {p : ℕ} [NeZero p] (f : ZMod p →+ ZMod p) (x : ZMod p) :
    f x = f 1 * x := by
  have he : f (x.val : ZMod p) = f 1 * (x.val : ZMod p) := by
    simpa [nsmul_eq_mul, mul_comm] using f.map_nsmul x.val (1 : ZMod p)
  simpa only [ZMod.natCast_zmod_val] using he

/-- The affine operation with multiplier `a` over the prime field. -/
def affine {p : ℕ} (a x y : ZMod p) : ZMod p := (1 - a) * x + a * y

private theorem affine_coordinates {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card R = p) (hm : Rack.IsAbelian R) (hn : ¬ TwoReductive R) :
    ∃ (a : ZMod p) (_ : a ≠ 0) (_ : a ≠ 1) (f : R ≃ ZMod p),
      ∀ x y, f (x ◃ y) = affine a (f x) (f y) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < Nat.card R := hcard ▸ hp.pos
  obtain ⟨hne, hfin⟩ := Nat.card_pos_iff.mp hpos
  let := hfin
  let e := Classical.choice hne
  let := displacement_commutative hm e
  have ht (x : R) := orbit_eq_univ hp hcard hn x
  let ev : D ≃ R := Equiv.ofBijective _ (regular_at e (ht e))
  have hd : Nat.card D = p := (Nat.card_congr ev).trans hcard
  have hK : centralizer e = ⊥ := by
    have hi := centralizer_index_eq_prime hp hcard hn e
    have hc := (centralizer e).card_mul_index
    rw [hi, hd] at hc
    exact Subgroup.card_eq_one.mp <|
      Nat.eq_of_mul_eq_mul_right hp.pos (by simpa using hc : Nat.card (centralizer e) * p = 1 * p)
  have hid := idempotent_of_regular e hK ht
  let theta : Multiplicative (ZMod p) ≃* D := by
    exact hd ▸ zmodCyclicMulEquiv (isCyclic_of_prime_card hd)
  let c : Multiplicative (ZMod p) →* Multiplicative (ZMod p) :=
    theta.symm.toMonoidHom.comp ((conjugation e).comp theta.toMonoidHom)
  let cAdd : ZMod p →+ ZMod p := AddMonoidHom.toMultiplicative.symm c
  let a := cAdd 1
  have hscalar (t : ZMod p) :
      conjugation e (theta (Multiplicative.ofAdd t)) = theta (Multiplicative.ofAdd (a * t)) := by
    apply theta.symm.injective
    rw [theta.symm_apply_apply]
    exact additive_scalar cAdd t
  have h0 : a ≠ 0 := by
    intro ha
    have hi : Function.Injective cAdd := by
      intro x y h
      apply theta.injective
      apply Subtype.ext
      apply (MulAut.conj (act' e)).injective
      change theta.symm (conjugation e (theta (Multiplicative.ofAdd x))) =
        theta.symm (conjugation e (theta (Multiplicative.ofAdd y))) at h
      exact congrArg Subtype.val (theta.symm.injective h)
    exact one_ne_zero (hi (ha.trans (map_zero cAdd).symm))
  have h1 : a ≠ 1 := by
    intro ha
    let d : D := theta (Multiplicative.ofAdd (1 : ZMod p))
    have hc : conjugation e d = d := by simpa [d, ha] using hscalar 1
    have hconj := congrArg Subtype.val hc
    change act' e * (d : Equiv.Perm R) * (act' e)⁻¹ = d.val at hconj
    have hcomm : Commute d.val (act' e) :=
      (mul_inv_eq_iff_eq_mul.mp hconj).symm
    have hmem := (mem_centralizer_iff e d).mpr hcomm
    have heq : d = 1 := by simpa [hK] using hmem
    have hz := theta.injective (heq.trans theta.map_one.symm)
    exact one_ne_zero (show (1 : ZMod p) = 0 from hz)
  let g : ZMod p ≃ R := theta.toEquiv.trans ev
  have hg (z : ZMod p) : g z = (theta (Multiplicative.ofAdd z) : Equiv.Perm R) e := rfl
  have shift (z t : ZMod p) :
      (theta (Multiplicative.ofAdd z) : Equiv.Perm R) (g t) = g (z + t) := by
    have he := theta.map_mul (Multiplicative.ofAdd z) (Multiplicative.ofAdd t)
    change theta (Multiplicative.ofAdd (z + t)) = _ at he
    simp only [hg]
    exact (congrArg (fun d : D => (d : Equiv.Perm R) e) he).symm
  have scale (t : ZMod p) : act' e (g t) = g (a * t) := by
    rw [hg, hg, ← hscalar]
    change ((act' e) * (theta (Multiplicative.ofAdd t) : Equiv.Perm R)) e =
      ((act' e) * (theta (Multiplicative.ofAdd t) : Equiv.Perm R) * (act' e)⁻¹) e
    have hf : (act' e)⁻¹ e = e :=
      (act' e).symm_apply_eq.mpr (hid e).symm
    exact (congrArg (fun x => act' e ((theta (Multiplicative.ofAdd t) : Equiv.Perm R) x)) hf).symm
  refine ⟨a, h0, h1, g.symm, ?_⟩
  intro x y
  obtain ⟨s, rfl⟩ := g.surjective x
  obtain ⟨t, rfl⟩ := g.surjective y
  simp only [Equiv.symm_apply_apply]
  apply g.symm_apply_eq.mpr
  change act' (g s) (g t) = g (affine a s t)
  have hs := displacement_equivariant (theta (Multiplicative.ofAdd s)).val
    (theta (Multiplicative.ofAdd s)).property e
  change act' (g s) = _ at hs
  rw [hs]
  have hinv : (theta (Multiplicative.ofAdd s) : Equiv.Perm R)⁻¹ (g t) = g (-s + t) := by
    apply (theta (Multiplicative.ofAdd s) : Equiv.Perm R).symm_apply_eq.mpr
    rw [shift]
    simp
  change (theta (Multiplicative.ofAdd s) : Equiv.Perm R)
    (act' e ((theta (Multiplicative.ofAdd s) : Equiv.Perm R)⁻¹ (g t))) = _
  rw [hinv, scale, shift]
  congr 1
  unfold affine
  ring


-- The inverse operations are uniquely determined by the bijective rows.
private abbrev RackTable (A : Type*) :=
  { op : A → A → A // (∀ x, Function.Bijective (op x)) ∧
      (∀ x y z, op x (op y z) = op (op x y) (op x z)) }

@[instance_reducible]
private noncomputable def RackTable.toRack {A : Type*} (T : RackTable A) : Rack A where
  act := T.val
  self_distrib := fun {x y z} => T.property.2 x y z
  invAct x := (Equiv.ofBijective _ (T.property.1 x)).symm
  left_inv x := (Equiv.ofBijective _ (T.property.1 x)).left_inv
  right_inv x := (Equiv.ofBijective _ (T.property.1 x)).right_inv

private def iso {A B : Type*} (f : A ≃ B) (op : A → A → A) (op' : B → B → B) : Prop :=
  ∀ x y, f (op x y) = op' (f x) (f y)

private theorem iso_symm {A B : Type*} {f : A ≃ B} {op : A → A → A} {op' : B → B → B}
    (h : iso f op op') : iso f.symm op' op := by
  intro x y
  apply f.injective
  rw [f.apply_symm_apply, h, f.apply_symm_apply, f.apply_symm_apply]

private theorem iso_trans {A B C : Type*} {f : A ≃ B} {g : B ≃ C}
    {op : A → A → A} {op' : B → B → B} {op'' : C → C → C}
    (h : iso f op op') (h' : iso g op' op'') : iso (f.trans g) op op'' := by
  intro x y
  change g (f (op x y)) = op'' (g (f x)) (g (f y))
  rw [h, h']

private def tableSetoid (A : Type*) : Setoid (RackTable A) where
  r T U := ∃ f : A ≃ A, iso f T.val U.val
  iseqv := ⟨fun _ => ⟨Equiv.refl _, fun _ _ => rfl⟩,
    fun ⟨f, h⟩ => ⟨f.symm, iso_symm h⟩,
    fun ⟨f, h⟩ ⟨g, k⟩ => ⟨f.trans g, iso_trans h k⟩⟩

/-- Rack operation tables on `Fin n` modulo isomorphisms of the actual operations. -/
def RackClass (n : ℕ) := Quotient (tableSetoid (Fin n))

private instance (n : ℕ) : Finite (RackClass n) :=
  Finite.of_surjective (Quotient.mk (tableSetoid (Fin n))) Quotient.mk_surjective

private def medialLaw {A : Type*} (op : A → A → A) : Prop :=
  ∀ x u v y, op (op x u) (op v y) = op (op x v) (op u y)

private def reductiveLaw {A : Type*} (op : A → A → A) : Prop :=
  ∀ x y u v, op (op x u) v = op (op y u) v

private def idempotentLaw {A : Type*} (op : A → A → A) : Prop :=
  ∀ x, op x x = x

private theorem medial_of_iso {A B : Type*} {f : A ≃ B}
    {op : A → A → A} {op' : B → B → B} (h : iso f op op') (hm : medialLaw op) :
    medialLaw op' := by
  intro x u v y
  obtain ⟨x, rfl⟩ := f.surjective x
  obtain ⟨u, rfl⟩ := f.surjective u
  obtain ⟨v, rfl⟩ := f.surjective v
  obtain ⟨y, rfl⟩ := f.surjective y
  have hf : ∀ x y, f (op x y) = op' (f x) (f y) := h
  simpa only [hf] using congrArg f (hm x u v y)

private theorem reductive_of_iso {A B : Type*} {f : A ≃ B}
    {op : A → A → A} {op' : B → B → B} (h : iso f op op') (hr : reductiveLaw op) :
    reductiveLaw op' := by
  intro x y u v
  obtain ⟨x, rfl⟩ := f.surjective x
  obtain ⟨y, rfl⟩ := f.surjective y
  obtain ⟨u, rfl⟩ := f.surjective u
  obtain ⟨v, rfl⟩ := f.surjective v
  have hf : ∀ x y, f (op x y) = op' (f x) (f y) := h
  simpa only [hf] using congrArg f (hr x y u v)

private theorem idempotent_of_iso {A B : Type*} {f : A ≃ B}
    {op : A → A → A} {op' : B → B → B} (h : iso f op op') (hi : idempotentLaw op) :
    idempotentLaw op' := by
  intro x
  obtain ⟨x, rfl⟩ := f.surjective x
  have hf : ∀ x y, f (op x y) = op' (f x) (f y) := h
  simpa only [hf] using congrArg f (hi x)

private def medialClass {n : ℕ} (c : RackClass n) : Prop :=
  Quotient.lift (s := tableSetoid (Fin n)) (fun T : RackTable (Fin n) => medialLaw T.val)
    (fun _ _ he => by
      obtain ⟨_, h⟩ := he
      exact propext ⟨medial_of_iso h, medial_of_iso (iso_symm h)⟩) c

private def reductiveClass {n : ℕ} (c : RackClass n) : Prop :=
  Quotient.lift (s := tableSetoid (Fin n)) (fun T : RackTable (Fin n) => reductiveLaw T.val)
    (fun _ _ he => by
      obtain ⟨_, h⟩ := he
      exact propext ⟨reductive_of_iso h, reductive_of_iso (iso_symm h)⟩) c

private def quandleClass {n : ℕ} (c : RackClass n) : Prop :=
  Quotient.lift (s := tableSetoid (Fin n)) (fun T : RackTable (Fin n) => idempotentLaw T.val)
    (fun _ _ he => by
      obtain ⟨_, h⟩ := he
      exact propext ⟨idempotent_of_iso h, idempotent_of_iso (iso_symm h)⟩) c

/-- Number of isomorphism classes of medial racks of order `n`. -/
noncomputable def medialRackCount (n : ℕ) : ℕ := Nat.card { c : RackClass n // medialClass c }

/-- Number of isomorphism classes of 2-reductive racks of order `n`. -/
noncomputable def reductiveRackCount (n : ℕ) : ℕ :=
  Nat.card { c : RackClass n // reductiveClass c }

/-- Number of isomorphism classes of medial quandles of order `n`. -/
noncomputable def medialQuandleCount (n : ℕ) : ℕ :=
  Nat.card { c : RackClass n // medialClass c ∧ quandleClass c }

/-- Number of isomorphism classes of 2-reductive quandles of order `n`. -/
noncomputable def reductiveQuandleCount (n : ℕ) : ℕ :=
  Nat.card { c : RackClass n // reductiveClass c ∧ quandleClass c }

private theorem reductiveClass_medial {n : ℕ} (c : RackClass n) :
    reductiveClass c → medialClass c := by
  induction c using Quotient.inductionOn with
  | _ T =>
    let := T.toRack
    exact twoReductive_medial (R := Fin n)

private abbrev Parameters (p : ℕ) := { a : ZMod p // a ≠ 0 ∧ a ≠ 1 }

private theorem affine_idem {p : ℕ} (a : ZMod p) : idempotentLaw (affine a) := by
  intro x
  unfold affine
  ring

private theorem affine_medial {p : ℕ} (a : ZMod p) : medialLaw (affine a) := by
  intro x u v y
  unfold affine
  ring

private theorem affine_not_reductive {p : ℕ} [Fact p.Prime] (a : Parameters p) :
    ¬ reductiveLaw (affine a.val) := by
  intro hr
  have h : (1 - a.val) * (1 - a.val) = 0 := by
    simpa [affine] using hr 1 0 0 0
  exact a.property.2 (sub_eq_zero.mp ((mul_eq_zero.mp h).elim id id)).symm

private def affineTable {p : ℕ} [Fact p.Prime] (a : Parameters p) : RackTable (ZMod p) := by
  refine ⟨affine a.val, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_⟩
    · intro y z h
      exact mul_left_cancel₀ a.property.1 (add_left_cancel h)
    · intro y
      refine ⟨(y - (1 - a.val) * x) / a.val, ?_⟩
      change (1 - a.val) * x + a.val * ((y - (1 - a.val) * x) / a.val) = y
      rw [mul_comm a.val, div_mul_cancel₀ _ a.property.1]
      ring
  · intro x y z
    unfold affine
    ring

private def transportTable {A B : Type*} (f : A ≃ B) (T : RackTable A) : RackTable B where
  val x y := f (T.val (f.symm x) (f.symm y))
  property := by
    constructor
    · intro x
      exact f.bijective.comp ((T.property.1 (f.symm x)).comp f.symm.bijective)
    · intro x y z
      simp only [Equiv.symm_apply_apply]
      exact congrArg f (T.property.2 _ _ _)

private theorem transport_iso {A B : Type*} (f : A ≃ B) (T : RackTable A) :
    iso f T.val (transportTable f T).val := by
  intro x y
  simp [transportTable]

private theorem affine_unique {p : ℕ} [Fact p.Prime] {a b : Parameters p}
    {f : ZMod p ≃ ZMod p} (h : iso f (affine a.val) (affine b.val)) : a = b := by
  have ha : 1 - a.val ≠ 0 := sub_ne_zero.mpr a.property.2.symm
  -- Comparing the left translations at s and 0 gives every field translation.
  have hshift (s y : ZMod p) :
      f ((1 - a.val) * s + y) = (1 - b.val) * (f s - f 0) + f y := by
    have hmul : a.val * (y / a.val) = y := by
      rw [mul_comm, div_mul_cancel₀ _ a.property.1]
    have hs := h s (y / a.val)
    have hz := h 0 (y / a.val)
    unfold affine at hs hz
    rw [hmul] at hs
    rw [mul_zero, zero_add, hmul] at hz
    rw [hs, hz]
    ring
  have htranslate (s t : ZMod p) : f (s + t) = f s - f 0 + f t := by
    have hmul : (1 - a.val) * (s / (1 - a.val)) = s := by
      rw [mul_comm, div_mul_cancel₀ _ ha]
    have hs := hshift (s / (1 - a.val)) t
    have hz := hshift (s / (1 - a.val)) 0
    rw [hmul] at hs hz
    rw [add_zero] at hz
    rw [hs, hz]
    ring
  let g : ZMod p →+ ZMod p :=
    { toFun := fun x => f x - f 0
      map_zero' := sub_self _
      map_add' := fun x y => by rw [htranslate]; ring }
  have hnonzero : g 1 ≠ 0 := by
    intro hz
    exact one_ne_zero (f.injective (sub_eq_zero.mp hz))
  have hab := h 0 1
  change f (affine a.val 0 1) = affine b.val (f 0) (f 1) at hab
  simp only [affine, mul_zero, mul_one, zero_add] at hab
  have hk : g 1 * a.val = g 1 * b.val := by
    rw [← additive_scalar g a.val]
    change f a.val - f 0 = (f 1 - f 0) * b.val
    rw [hab]
    ring
  exact Subtype.ext (mul_left_cancel₀ hnonzero hk)

private noncomputable def standardCarrier (p : ℕ) [Fact p.Prime] : ZMod p ≃ Fin p :=
  Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_fin])

private def ExceptionalClass (p : ℕ) :=
  { c : RackClass p // medialClass c ∧ ¬ reductiveClass c }

private noncomputable def affineClass {p : ℕ} [Fact p.Prime] (a : Parameters p) :
    ExceptionalClass p := by
  let T := transportTable (standardCarrier p) (affineTable a)
  have h := transport_iso (standardCarrier p) (affineTable a)
  refine ⟨Quotient.mk (tableSetoid _) T, medial_of_iso h (affine_medial a.val), ?_⟩
  exact fun hr => affine_not_reductive a (reductive_of_iso (iso_symm h) hr)

private theorem affineClass_bijective {p : ℕ} (hp : p.Prime) :
    let : Fact p.Prime := ⟨hp⟩
    Function.Bijective (affineClass (p := p)) := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · intro a b heq
    obtain ⟨f, hf⟩ := Quotient.exact (congrArg Subtype.val heq)
    exact affine_unique (iso_trans (iso_trans (transport_iso _ (affineTable a)) hf)
      (iso_symm (transport_iso _ (affineTable b))))
  · rintro ⟨c, hm, hn⟩
    induction c using Quotient.inductionOn with
    | _ T =>
      let := T.toRack
      obtain ⟨a, ha, ha', g, hg⟩ :=
        affine_coordinates (R := Fin p) hp (by simp) hm hn
      let a' : Parameters p := ⟨a, ha, ha'⟩
      refine ⟨a', Subtype.ext (Quotient.sound ?_)⟩
      exact ⟨_, iso_trans (iso_symm (transport_iso _ (affineTable a'))) (iso_symm hg)⟩

private theorem idempotent_of_prime_medial {p : ℕ} (hp : p.Prime) (hcard : Nat.card R = p)
    (hm : Rack.IsAbelian R) (hn : ¬ TwoReductive R) : ∀ x : R, x ◃ x = x := by
  obtain ⟨a, _, _, f, hf⟩ := affine_coordinates hp hcard hm hn
  intro x
  exact f.injective ((hf x x).trans (affine_idem a (f x)))

private theorem exceptionalClass_quandle {p : ℕ} (hp : p.Prime) (c : ExceptionalClass p) :
    quandleClass c.val := by
  obtain ⟨c, hm, hn⟩ := c
  induction c using Quotient.inductionOn with
  | _ T =>
    let := T.toRack
    exact idempotent_of_prime_medial (R := Fin p) hp (by simp) hm hn

private theorem parameters_card {p : ℕ} (hp : p.Prime) : Nat.card (Parameters p) = p - 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (Parameters p) := Fintype.ofFinite _
  let : Fintype {x : ZMod p // x ∈ ({0, 1} : Finset (ZMod p))} := Fintype.ofFinite _
  let e : Parameters p ≃ {x : ZMod p // ¬ x ∈ ({0, 1} : Finset (ZMod p))} :=
    Equiv.subtypeEquivRight (fun x => by simp)
  let : Fintype {x : ZMod p // ¬ x ∈ ({0, 1} : Finset (ZMod p))} := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card]
  congr 1
  have h := Fintype.card_coe ({0, 1} : Finset (ZMod p))
  simpa [Finset.card_pair (zero_ne_one : (0 : ZMod p) ≠ 1)] using h

private theorem class_card_difference {A : Type*} [Finite A] {P Q : A → Prop}
    (h : ∀ a, Q a → P a) :
    Nat.card {a // P a} - Nat.card {a // Q a} =
      Nat.card {a // P a ∧ ¬ Q a} := by
  classical
  let e : {a // Q a} ≃ {a : {a // P a} // Q a.val} :=
    { toFun := fun a => ⟨⟨a.val, h a.val a.property⟩, a.property⟩
      invFun := fun a => ⟨a.val.val, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : {a // P a ∧ ¬ Q a} ≃ {a : {a // P a} // ¬ Q a.val} :=
    { toFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
      invFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
      left_inv := fun a => by cases a; rfl
      right_inv := fun _ => rfl }
  let : Fintype {a // P a} := Fintype.ofFinite _
  let : Fintype {a : {a // P a} // Q a.val} := Fintype.ofFinite _
  let : Fintype {a : {a // P a} // ¬ Q a.val} := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_congr f]
  simpa only [Nat.card_eq_fintype_card] using
    (Fintype.card_subtype_compl (fun a : {a // P a} => Q a.val)).symm

private def quandle_exceptional_equiv {p : ℕ} (hp : p.Prime) :
    {c : RackClass p // (medialClass c ∧ quandleClass c) ∧
      ¬ (reductiveClass c ∧ quandleClass c)} ≃ ExceptionalClass p :=
  Equiv.subtypeEquivRight fun c => ⟨
    fun ⟨⟨hm, hq⟩, hn⟩ => ⟨hm, fun hr => hn ⟨hr, hq⟩⟩,
    fun ⟨hm, hn⟩ => ⟨⟨hm, exceptionalClass_quandle hp ⟨c, hm, hn⟩⟩, fun hr => hn hr.1⟩⟩

/-- Vojtěchovský–Yang Conjecture 6.5. -/
theorem result (p : ℕ) (hp : p.Prime) :
    medialRackCount p - reductiveRackCount p = p - 2 ∧
    medialQuandleCount p - reductiveQuandleCount p = p - 2 ∧
    ∀ (R : Type*) [Rack R], Nat.card R = p → Rack.IsAbelian R →
      ¬ TwoReductive R → ∀ x : R, x ◃ x = x := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : Nat.card (ExceptionalClass p) = p - 2 :=
    (Nat.card_congr (Equiv.ofBijective _ (affineClass_bijective hp)).symm).trans
      (parameters_card hp)
  refine ⟨?_, ?_, fun _ _ hcard hm hn => idempotent_of_prime_medial hp hcard hm hn⟩
  · exact (class_card_difference reductiveClass_medial).trans hc
  · exact (class_card_difference fun c h => ⟨reductiveClass_medial c h.1, h.2⟩).trans
      ((Nat.card_congr (quandle_exceptional_equiv hp)).trans hc)

end D5.S3.FiniteGroups.Quandles.PrimeMedialRacks
