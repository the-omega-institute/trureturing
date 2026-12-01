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

open scoped Quandles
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
    exact h x (u ◃⁻¹ u) u v |>.trans (by simp)
  · intro h x y u v
    exact DFunLike.congr_fun (Equiv.toEmbedding_injective.eq_iff.mpr
      ((h x u).trans (h y u).symm)) v

private theorem twoReductive_iff_commute :
    TwoReductive R ↔ ∀ x u : R, Commute (act' x) (act' u) := by
  rw [twoReductive_iff]
  simp only [ad_conj, eq_mul_inv_iff_mul_eq, Commute, SemiconjBy]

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
  · apply Subgroup.closure_le.mpr
    rintro g ⟨x, y, rfl⟩
    have hx := Subgroup.subset_closure (Set.mem_range_self (f := fun x : R =>
      act' x * (act' e)⁻¹) x)
    have hy := Subgroup.subset_closure (Set.mem_range_self (f := fun x : R =>
      act' x * (act' e)⁻¹) y)
    convert Subgroup.mul_mem _ hx (Subgroup.inv_mem _ hy) using 1 <;> group
  · apply Subgroup.closure_le.mpr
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
    rw [Equiv.Perm.apply_inv_self] at he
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
  (Subgroup.centralizer {act' e}).comap D.subtype

private theorem mem_centralizer_iff (e : R) (g : D) :
    g ∈ centralizer e ↔ Commute (g : Equiv.Perm R) (act' e) := by
  change (g : Equiv.Perm R) ∈ Subgroup.centralizer {act' e} ↔ _
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact eq_comm

private theorem commute_left_iff [IsMulCommutative D] (e x : R) (g : D) :
    Commute (g : Equiv.Perm R) (act' x) ↔ g ∈ centralizer e := by
  rw [mem_centralizer_iff]
  let d : D := ⟨act' e * (act' x)⁻¹, generator_mem e x⟩
  have hd : Commute (g : Equiv.Perm R) (d : Equiv.Perm R) :=
    (Commute.all g d).map D.subtype
  have he : (d : Equiv.Perm R) * act' x = act' e := by
    change act' e * (act' x)⁻¹ * act' x = act' e
    simp
  rw [← he]
  exact (hd.mul_right_cancel_left).symm

private theorem stabilizer_le_centralizer [IsMulCommutative D] (e x : R) :
    stabilizer D x ≤ centralizer e := by
  intro g hg
  have hfix : (g : Equiv.Perm R) x = x := hg
  have he := displacement_equivariant g g.property x
  rw [hfix, eq_mul_inv_iff_mul_eq] at he
  exact (commute_left_iff e x g).mp he.symm

private theorem centralizer_index_dvd_card [Finite R] [IsMulCommutative D] (e : R) :
    (centralizer e).index ∣ Nat.card R := by
  classical
  letI : Fintype R := Fintype.ofFinite R
  letI := fun a : MulAction.orbitRel.Quotient D R => Fintype.ofFinite (orbit D a.out)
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

private theorem orbit_eq_univ [Finite R] [IsMulCommutative D] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card R = p) (hn : ¬ TwoReductive R) (e : R) :
    orbit D e = Set.univ := by
  have hi : (centralizer e).index = p := by
    have hd := centralizer_index_dvd_card e
    rw [hcard] at hd
    exact ((Nat.dvd_prime hp).mp hd).resolve_left (fun h => hn (reductive_of_index_one e h))
  have hdvd : p ∣ Nat.card (orbit D e) := by
    rw [Nat.card_congr (orbitEquivQuotientStabilizer D e), ← Subgroup.index_eq_card, ← hi]
    exact Subgroup.index_dvd_of_le (stabilizer_le_centralizer e e)
  have hn0 : 0 < Nat.card (orbit D e) := by
    letI : Nonempty (orbit D e) := ⟨⟨e, mem_orbit_self e⟩⟩
    exact Nat.card_pos
  classical
  letI : Fintype R := Fintype.ofFinite R
  letI : Fintype (orbit D e) := Fintype.ofFinite _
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

end D5.S3.FiniteGroups.Quandles.PrimeMedialRacks
