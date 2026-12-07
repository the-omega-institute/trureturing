/- GID: D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/Quandles/MilitaruQuestionTwo
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.claim; result=D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.result; claim=D5/S3/FiniteGroups/Quandles/MilitaruQuestionTwo.claim
   digest: A centerless group of order 1280 refutes both realization assertions in Militaru's Question 2. -/

import Mathlib.Algebra.Quandle
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.ULift

/-! ## An orbit obstruction for full rack automorphism groups -/

namespace Militaru

/-- Full automorphism group. Militaru's operation is `x ◁ y := Shelf.act y x`. -/
def rackAut (X : Type*) [Shelf X] : Subgroup (Equiv.Perm X) where
  carrier := { f | ∀ x y, f (Shelf.act x y) = Shelf.act (f x) (f y) }
  one_mem' := fun _ _ => rfl
  mul_mem' {f g} hf hg := fun x y => by
    change f (g (Shelf.act x y)) = Shelf.act (f (g x)) (f (g y))
    rw [show g (Shelf.act x y) = Shelf.act (g x) (g y) from hg x y,
      show f (Shelf.act (g x) (g y)) = _ from hf (g x) (g y)]
  inv_mem' {f} hf := fun x y => f.injective <| by
    change f (f.symm (Shelf.act x y)) = f (Shelf.act (f.symm x) (f.symm y))
    rw [hf, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply]

section
variable {G X : Type*} [Group G] [Rack X] (e : G ≃* rackAut X)

def translation (x : X) : G :=
  e.symm ⟨Rack.act' x, fun _ _ => Shelf.self_distrib⟩

variable [MulAction G X] (he : ∀ (g : G) (x : X), g • x = (e g).val x)

include he in
private theorem translation_smul (g : G) (x : X) :
    translation e x = g * translation e (g⁻¹ • x) * g⁻¹ := by
  apply e.injective
  simp only [translation, map_mul, map_inv, MulEquiv.apply_symm_apply]
  apply Subtype.ext
  ext y
  change Shelf.act x y = (e g).val (Shelf.act (g⁻¹ • x) ((e g).val.symm y))
  rw [he, map_inv]
  have hp := (e g).property ((e g).val.symm x) ((e g).val.symm y)
  change (e g).val (Shelf.act ((e g).val.symm x) ((e g).val.symm y)) = _ at hp
  change _ = (e g).val (Shelf.act ((e g).val.symm x) ((e g).val.symm y))
  rw [hp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include he in
private theorem translation_equivariant (g : G) (x : X) :
    translation e (g • x) = MulAut.conj g (translation e x) := by
  simpa only [inv_smul_smul, MulAut.conj_apply] using translation_smul e he g (g • x)

omit [Rack X] in
private theorem eq_smul_iff (a : X) (g h : G) :
    g • a = h • a ↔ h⁻¹ * g ∈ MulAction.stabilizer G a := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

/-- A matching stabilizer makes the twisted orbit map a permutation. -/
private noncomputable def orbitPerm (a : X) (α : G ≃* G) (t : G)
    (hs : (MulAction.stabilizer G a).map α.toMonoidHom =
      MulAction.stabilizer G (t • a)) :
    Equiv.Perm (MulAction.orbit G a) := by
  classical
  let rep (x : MulAction.orbit G a) : G := (MulAction.mem_orbit_iff.mp x.2).choose
  have hr (x : MulAction.orbit G a) : rep x • a = x :=
    (MulAction.mem_orbit_iff.mp x.2).choose_spec
  have preserved (g h : G) :
      α g • (t • a) = α h • (t • a) ↔ g • a = h • a := by
    rw [eq_smul_iff, eq_smul_iff, ← hs, ← map_inv, ← map_mul, Subgroup.mem_map_equiv,
      MulEquiv.symm_apply_apply]
  refine Equiv.ofBijective
    (fun x => ⟨α (rep x) • (t • a), ⟨α (rep x) * t, mul_smul _ _ _⟩⟩) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (by simpa only [hr] using (preserved _ _).mp (congr_arg Subtype.val h))
  · intro y
    let g := α.symm (rep y * t⁻¹)
    let x : MulAction.orbit G a := ⟨g • a, ⟨g, rfl⟩⟩
    refine ⟨x, Subtype.ext ?_⟩
    change α (rep x) • (t • a) = _
    rw [(preserved _ g).mpr (hr x)]
    simp only [g, MulEquiv.apply_symm_apply, ← mul_smul, inv_mul_cancel_right, hr]

omit [Rack X] in
private theorem orbitPerm_apply (a : X) (α : G ≃* G) (t : G) (hs) (g : G) :
    (orbitPerm a α t hs ⟨g • a, ⟨g, rfl⟩⟩ : X) = α g • (t • a) := by
  let w := MulAction.mem_orbit_iff.mp (MulAction.mem_orbit a g)
  change α w.choose • (t • a) = α g • (t • a)
  rw [eq_smul_iff, ← hs, ← map_inv, ← map_mul, Subgroup.mem_map_equiv,
    MulEquiv.symm_apply_apply, ← eq_smul_iff]
  exact w.choose_spec

omit [Rack X] in
private theorem orbitPerm_twists (a : X) (α : G ≃* G) (t : G) (hs) (g : G)
    (x : MulAction.orbit G a) :
    (orbitPerm a α t hs ⟨g • (x : X), by
      obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp x.2
      exact ⟨g * h, (mul_smul _ _ _).trans (congr_arg (g • ·) hh)⟩⟩ : X) =
      α g • (orbitPerm a α t hs x : X) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨h, rfl⟩ := MulAction.mem_orbit_iff.mp hx
  let y : MulAction.orbit G a := ⟨(g * h) • a, MulAction.mem_orbit a (g * h)⟩
  have hy : (y : X) = g • (h • a) := mul_smul _ _ _
  rw [show (⟨g • (↑(⟨h • a, hx⟩ : MulAction.orbit G a) : X), _⟩ :
    MulAction.orbit G a) = y from Subtype.ext hy.symm]
  change (orbitPerm a α t hs ⟨(g * h) • a, _⟩ : X) =
    α g • (orbitPerm a α t hs ⟨h • a, hx⟩ : X)
  rw [orbitPerm_apply, orbitPerm_apply, map_mul, mul_smul]

include he in
private theorem orbitPerm_marks (a : X) (α : G ≃* G) (t : G) (hs)
    (hc : α (translation e a) = MulAut.conj t (translation e a))
    (x : MulAction.orbit G a) :
    translation e (orbitPerm a α t hs x : X) = α (translation e x) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hx
  change translation e (orbitPerm a α t hs ⟨g • a, hx⟩ : X) = α (translation e (g • a))
  rw [orbitPerm_apply, translation_equivariant e he, translation_equivariant e he,
    translation_equivariant e he, ← hc]
  simp only [MulAut.conj_apply, map_mul, map_inv]

private def liftAut (α : G ≃* G) (f : Equiv.Perm X)
    (hf : ∀ (g : G) x, f (g • x) = α g • f x)
    (hc : ∀ x, translation e (f x) = α (translation e x)) : rackAut X :=
  ⟨f, fun x y => by
    have tr (a b : X) : translation e a • b = Shelf.act a b :=
      (he _ _).trans (congr_arg (fun v : rackAut X => v.val b) (e.apply_symm_apply _))
    rw [← tr, hf, ← hc, tr]⟩

private theorem liftAut_conj (α : G ≃* G) (f : Equiv.Perm X) (hf) (hc) :
    MulAut.conj (e.symm (liftAut e he α f hf hc)) = α := by
  ext g
  apply e.injective
  simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]
  apply Subtype.ext
  ext x
  change f ((e g).val (f.symm x)) = (e (α g)).val x
  rw [← he, ← he, hf, f.apply_symm_apply]

/-- Self-normalizing in the centralizer, stated as the elementwise normalizer condition. -/
def Admissible (H : Subgroup G) (c : G) : Prop :=
  H ≤ Subgroup.centralizer {c} ∧
    ∀ m ∈ Subgroup.normalizer (H : Set G), m ∈ Subgroup.centralizer {c} → m ∈ H

include he in
private theorem stabilizer_admissible (hz : Subgroup.center G = ⊥) (a : X) :
    Admissible (MulAction.stabilizer G a) (translation e a) := by
  classical
  constructor
  · intro g hg
    have h := translation_equivariant e he g a
    rw [MulAction.mem_stabilizer_iff.mp hg, MulAut.conj_apply] at h
    exact Subgroup.mem_centralizer_singleton_iff.mpr ((eq_mul_inv_iff_mul_eq.mp h).symm)
  · intro m hm hc
    let α : G ≃* G := MulEquiv.refl G
    have hs : (MulAction.stabilizer G a).map α.toMonoidHom =
        MulAction.stabilizer G (m • a) := by
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      exact (Subgroup.map_id _).trans (Subgroup.mem_normalizer_iff_map_conj_eq.mp hm).symm
    have hmark : α (translation e a) = MulAut.conj m (translation e a) := by
      exact eq_mul_inv_iff_mul_eq.mpr (Subgroup.mem_centralizer_singleton_iff.mp hc).symm
    let p := orbitPerm a α m hs
    let f : Equiv.Perm X := Equiv.Perm.ofSubtype p
    have hf (g : G) (x : X) : f (g • x) = α g • f x := by
      by_cases hx : x ∈ MulAction.orbit G a
      · have hg : g • x ∈ MulAction.orbit G a := by
          obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.mp hx
          exact ⟨g * k, mul_smul _ _ _⟩
        rw [Equiv.Perm.ofSubtype_apply_of_mem p hx, Equiv.Perm.ofSubtype_apply_of_mem p hg]
        exact orbitPerm_twists a α m hs g ⟨x, hx⟩
      · have hg : g • x ∉ MulAction.orbit G a := by
          intro hy
          obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp hy
          apply hx
          refine MulAction.mem_orbit_iff.mpr ⟨g⁻¹ * k, ?_⟩
          rw [mul_smul, hk, inv_smul_smul]
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem p hx,
          Equiv.Perm.ofSubtype_apply_of_not_mem p hg]
        rfl
    have hmarks (x : X) : translation e (f x) = α (translation e x) := by
      by_cases hx : x ∈ MulAction.orbit G a
      · rw [Equiv.Perm.ofSubtype_apply_of_mem p hx]
        exact orbitPerm_marks e he a α m hs hmark ⟨x, hx⟩
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem p hx]
        rfl
    let k := e.symm (liftAut e he α f hf hmarks)
    have hk : MulAut.conj k = α := liftAut_conj e he α f hf hmarks
    have hk₀ : k ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g => by
      have hh := DFunLike.congr_fun hk g
      exact eq_mul_inv_iff_mul_eq.mp hh.symm
    rw [hz, Subgroup.mem_bot] at hk₀
    have hz' : f a = a := by
      have h := congr_arg (fun g : G => (e g).val a) hk₀
      simpa [k, liftAut] using h
    rw [Equiv.Perm.ofSubtype_apply_of_mem p (MulAction.mem_orbit_self a)] at hz'
    have ha : (p ⟨a, MulAction.mem_orbit_self a⟩ : X) = m • a := by
      have h := orbitPerm_apply a α m hs 1
      simpa only [one_smul, map_one] using h
    exact MulAction.mem_stabilizer_iff.mpr (ha.symm.trans hz')

include e he

/-- An outer automorphism preserving the simultaneous conjugacy classes of all
admissible marked stabilizers obstructs realization by a rack. -/
private theorem rack_obstruction_of_action (hz : Subgroup.center G = ⊥) (α : G ≃* G)
    (hout : ∀ t : G, MulAut.conj t ≠ α)
    (hpairs : ∀ (H : Subgroup G) (c : G), Admissible H c →
      ∃ t : G, H.map α.toMonoidHom = H.map (MulAut.conj t).toMonoidHom ∧
        α c = MulAut.conj t c) : False := by
  classical
  let Q : Type _ := MulAction.orbitRel.Quotient G X
  let q (x : X) : Q := Quotient.mk'' x
  let a (i : Q) : X := Quotient.out i
  have ha (i : Q) : q (a i) = i := Quotient.out_eq i
  have fiber (i : Q) (x : X) : q x = i ↔ x ∈ MulAction.orbit G (a i) := by
    rw [← MulAction.orbitRel_apply, ← Quotient.eq'']
    change q x = i ↔ q x = q (a i)
    rw [ha]
  let E (i : Q) : {x // q x = i} ≃ MulAction.orbit G (a i) :=
    Equiv.subtypeEquivRight (fiber i)
  choose t ht htmark using fun i : Q =>
    hpairs (MulAction.stabilizer G (a i)) (translation e (a i))
      (stabilizer_admissible e he hz (a i))
  have ht' (i : Q) := (ht i).trans (MulAction.stabilizer_smul_eq_stabilizer_map_conj
    (t i) (a i)).symm
  let p (i : Q) := orbitPerm (a i) α (t i) (ht' i)
  let F := Equiv.sigmaFiberEquiv q
  let f : Equiv.Perm X := F.symm.trans
    ((Equiv.sigmaCongrRight fun i => (E i).trans ((p i).trans (E i).symm)).trans F)
  have hfiber (i : Q) (x : X) (hx : q x = i) :
      f x = (p i ⟨x, (fiber i x).mp hx⟩ : X) := by
    subst i
    rfl
  have hf (g : G) (x : X) : f (g • x) = α g • f x := by
    have hg : q (g • x) = q x := Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
    rw [hfiber (q x) (g • x) hg, hfiber (q x) x rfl]
    exact orbitPerm_twists (a (q x)) α (t (q x)) (ht' (q x)) g
      ⟨x, (fiber (q x) x).mp rfl⟩
  have hc (x : X) : translation e (f x) = α (translation e x) := by
    rw [hfiber (q x) x rfl]
    exact orbitPerm_marks e he (a (q x)) α (t (q x)) (ht' (q x)) (htmark (q x))
      ⟨x, (fiber (q x) x).mp rfl⟩
  exact hout (e.symm (liftAut e he α f hf hc)) (liftAut_conj e he α f hf hc)

end

private theorem rack_obstruction {G X : Type*} [Group G] [Rack X]
    (e : G ≃* rackAut X) (hz : Subgroup.center G = ⊥) (α : G ≃* G)
    (hout : ∀ t : G, MulAut.conj t ≠ α)
    (hpairs : ∀ (H : Subgroup G) (c : G), Admissible H c →
      ∃ t : G, H.map α.toMonoidHom = H.map (MulAut.conj t).toMonoidHom ∧
        α c = MulAut.conj t c) : False :=
  letI : MulAction G X := MulAction.compHom X ((rackAut X).subtype.comp e.toMonoidHom)
  rack_obstruction_of_action e (fun _ _ => rfl) hz α hout hpairs
end Militaru

/-! ## Arithmetic in the field of sixteen elements -/

namespace Militaru

/-- Binary polynomials of degree at most three, with multiplication modulo X⁴ + X + 1. -/
structure F16 where
  bits : Fin 16
  deriving DecidableEq

namespace F16

def equivFin : F16 ≃ Fin 16 := ⟨bits, mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩
instance : Fintype F16 := Fintype.ofEquiv (Fin 16) equivFin.symm

instance : Zero F16 := ⟨⟨0⟩⟩
instance : One F16 := ⟨⟨1⟩⟩
instance : Neg F16 := ⟨id⟩
instance : Add F16 := ⟨fun a b => ⟨Fin.ofNat 16 (a.bits.val ^^^ b.bits.val)⟩⟩

private def xtime (a : Nat) : Nat :=
  ((a <<< 1) &&& 15) ^^^ (if a.testBit 3 then 3 else 0)

private def mulBits (a b : Nat) : Nat :=
  (if b.testBit 0 then a else 0) ^^^
  (if b.testBit 1 then xtime a else 0) ^^^
  (if b.testBit 2 then xtime (xtime a) else 0) ^^^
  (if b.testBit 3 then xtime (xtime (xtime a)) else 0)

instance : Mul F16 := ⟨fun a b => ⟨Fin.ofNat 16 (mulBits a.bits.val b.bits.val)⟩⟩

private def product (a : F16) : Nat → F16
  | 0 => 1
  | n + 1 => product a n * a

instance : Inv F16 := ⟨fun a => product a 14⟩

set_option maxHeartbeats 0 in
-- The kernel reduces the finite field-law and inverse checks.
set_option maxRecDepth 100000 in
instance : Field F16 :=
  Field.ofMinimalAxioms F16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ⟨0, 1, by decide⟩

private theorem add_self_zero (x : F16) : x + x = 0 := by
  exact (by decide : ∀ a : F16, a + a = 0) x
private theorem neg_eq_self (x : F16) : -x = x := rfl

private theorem add_sq (x y : F16) : (x + y)^2 = x^2 + y^2 := by
  calc
    (x + y)^2 = x^2 + (x * y + x * y) + y^2 := by ring
    _ = _ := by rw [add_self_zero, add_zero]

private theorem add_pow_eight (x y : F16) : (x + y)^8 = x^8 + y^8 := by
  have h (a : F16) : a^8 = ((a^2)^2)^2 := by ring
  rw [h, add_sq, add_sq, add_sq, h x, h y]

def lambda : F16 := ⟨8⟩

set_option maxRecDepth 100000 in
private theorem artin_schreier (v : F16) : ∃ u : F16, u^2 + u = v^5 := by
  exact (by decide : ∀ v : F16, ∃ u : F16, u^2 + u = v^5) v

/-- Binary linear combinations of the first four powers. -/
def linearCombination (l : F16) (a b c d : Bool) : F16 :=
  (if a then 1 else 0) + (if b then l else 0) +
    (if c then l^2 else 0) + (if d then l^3 else 0)

set_option maxRecDepth 100000 in
private theorem span_powers (u : F16) : ∃ a b c d, linearCombination lambda a b c d = u :=
  (by decide : ∀ u : F16, ∃ a b c d, linearCombination lambda a b c d = u) u

set_option maxRecDepth 100000 in
private theorem span_cube_powers (u : F16) : ∃ a b c d, linearCombination (lambda^3) a b c d = u :=
  (by decide : ∀ u : F16, ∃ a b c d, linearCombination (lambda^3) a b c d = u) u
end F16
end Militaru

/-! ## The semidirect product and its automorphism -/

namespace Militaru
open F16

/-- The group on two field coordinates with cocycle `v * w^2`. -/
@[ext]
structure P where
  v : F16
  z : F16

def P.equivProd : P ≃ F16 × F16 :=
  ⟨fun p => (p.v, p.z), fun (v, z) => ⟨v, z⟩, fun ⟨_, _⟩ => rfl,
    fun ⟨_, _⟩ => rfl⟩

instance : Finite P := Finite.of_equiv _ P.equivProd.symm
instance : One P := ⟨⟨0, 0⟩⟩
instance : Mul P := ⟨fun p q => ⟨p.v + q.v, p.z + q.z + p.v * q.v^2⟩⟩
instance : Inv P := ⟨fun p => ⟨p.v, p.z + p.v^3⟩⟩
@[simp] private theorem P.one_v : (1 : P).v = 0 := rfl
@[simp] private theorem P.one_z : (1 : P).z = 0 := rfl
@[simp] private theorem P.mul_v (p q : P) : (p * q).v = p.v + q.v := rfl
@[simp] private theorem P.mul_z (p q : P) : (p * q).z = p.z + q.z + p.v * q.v^2 := rfl
@[simp] private theorem P.inv_v (p : P) : p⁻¹.v = p.v := rfl
@[simp] private theorem P.inv_z (p : P) : p⁻¹.z = p.z + p.v^3 := rfl

instance : Group P := Group.ofLeftAxioms
  (fun p q r => by
    ext
    · simp [add_assoc]
    · simp only [P.mul_z, P.mul_v, add_sq]
      ring)
  (fun p => by ext <;> simp)
  (fun p => by
    ext
    · simp [add_self_zero]
    · simp only [P.mul_z, P.inv_z, P.inv_v, P.one_z]
      have h : p.z + p.v^3 + p.z + p.v * p.v^2 =
          (p.z + p.z) + (p.v^3 + p.v^3) := by ring
      rw [h, add_self_zero, add_self_zero, add_zero])

private theorem cardP : Nat.card P = 256 := by
  have h : Nat.card F16 = 16 := (Nat.card_congr F16.equivFin).trans (Nat.card_fin 16)
  rw [Nat.card_congr P.equivProd, Nat.card_prod, h]

abbrev C := Multiplicative (ZMod 5)

def generator : C := Multiplicative.ofAdd 1

def scale (j : C) : F16 := lambda ^ j.toAdd.val
private theorem scale_one : scale 1 = 1 := rfl
private theorem scale_generator : scale generator = lambda := by decide

private theorem scale_mul (j k : C) : scale (j * k) = scale j * scale k :=
  (by decide : ∀ j k : C, scale (j * k) = scale j * scale k) j k

private theorem scale_eight (j : C) : scale j ^ 8 = scale j ^ 3 :=
  (by decide : ∀ j : C, scale j ^ 8 = scale j ^ 3) j

private theorem scale_nontrivial (j : C) (hj : j ≠ 1) :
    scale j ≠ 1 ∧ scale j^3 ≠ 1 :=
  (by decide : ∀ j : C, j ≠ 1 → scale j ≠ 1 ∧ scale j^3 ≠ 1) j hj

private theorem can_generate (j : C) (hj : j ≠ 1) (k : C) : ∃ n : Fin 5, j ^ n.val = k :=
  (by decide : ∀ j : C, j ≠ 1 → ∀ k : C, ∃ n : Fin 5, j ^ n.val = k) j hj k

private def twist (j : C) (p : P) : P := ⟨scale j * p.v, scale j^3 * p.z⟩

private theorem twist_mul (j k : C) (p : P) : twist j (twist k p) = twist (j * k) p := by
  ext <;> simp only [twist, scale_mul] <;> ring

def action (j : C) : MulAut P where
  toFun := twist j
  invFun := twist j⁻¹
  left_inv p := by rw [twist_mul, inv_mul_cancel]; ext <;> simp [twist, scale_one]
  right_inv p := by rw [twist_mul, mul_inv_cancel]; ext <;> simp [twist, scale_one]
  map_mul' p q := by ext <;> simp only [twist, P.mul_v, P.mul_z] <;> ring

def actionHom : C →* MulAut P where
  toFun := action
  map_one' := by ext p <;> simp [action, twist, scale_one]
  map_mul' j k := by
    ext p : 1
    exact (twist_mul j k p).symm

abbrev G := P ⋊[actionHom] C
abbrev left : P →* G := SemidirectProduct.inl
abbrev right : C →* G := SemidirectProduct.inr
abbrev proj : G →* C := SemidirectProduct.rightHom

def s : G := right generator
def kernelP : Subgroup G := proj.ker

instance : Finite G := Finite.of_equiv _ (SemidirectProduct.equivProd (φ := actionHom)).symm

private theorem cardG : Nat.card G = 1280 := by
  rw [SemidirectProduct.card, cardP]
  change 256 * Nat.card (ZMod 5) = 1280
  rw [Nat.card_eq_fintype_card, ZMod.card]

private theorem cardKernelP : Nat.card kernelP = 256 := by
  have h := Nat.card_congr
    (Subgroup.equivMapOfInjective (⊤ : Subgroup P) left SemidirectProduct.inl_injective).toEquiv
  rw [Subgroup.map_top, SemidirectProduct.range_inl_eq_ker_rightHom,
    Nat.card_congr Subgroup.topEquiv.toEquiv, cardP] at h
  exact h.symm

private theorem coordinates (g : G) : left g.left * right (proj g) = g :=
  SemidirectProduct.inl_left_mul_inr_right g

private theorem conj_right_left (j : C) (p : P) :
    MulAut.conj (right j) (left p) = left (action j p) :=
  by
    rw [MulAut.conj_apply, ← map_inv]
    exact (SemidirectProduct.inl_aut (φ := actionHom) j p).symm

def alphaP : MulAut P where
  toFun p := ⟨p.v, p.z + p.v^8⟩
  invFun p := ⟨p.v, p.z + p.v^8⟩
  left_inv p := by
    ext
    · rfl
    · change p.z + p.v^8 + p.v^8 = p.z
      rw [add_assoc, add_self_zero, add_zero]
  right_inv p := by
    ext
    · rfl
    · change p.z + p.v^8 + p.v^8 = p.z
      rw [add_assoc, add_self_zero, add_zero]
  map_mul' p q := by
    ext
    · rfl
    · change p.z + q.z + p.v * q.v^2 + (p.v + q.v)^8 =
        p.z + p.v^8 + (q.z + q.v^8) + p.v * q.v^2
      rw [add_pow_eight]
      ring

def alpha : MulAut G :=
  SemidirectProduct.congr alphaP (MulEquiv.refl C) fun j => by
    ext p : 1
    ext
    · rfl
    · change scale j^3 * p.z + (scale j * p.v)^8 = scale j^3 * (p.z + p.v^8)
      rw [mul_pow, scale_eight, mul_add]
@[simp] private theorem alpha_left (p : P) : alpha (left p) = left (alphaP p) := rfl
@[simp] private theorem alpha_right (j : C) : alpha (right j) = right j := by
  apply SemidirectProduct.ext
  · exact alphaP.map_one
  · rfl
@[simp] private theorem proj_alpha (g : G) : proj (alpha g) = proj g := rfl
end Militaru

/-! ## Conjugacy and centralizers in the semidirect product -/

namespace Militaru
open F16

private theorem fixed_action (j : C) (hj : j ≠ 1) (p : P)
    (h : action j p = p) : p = 1 := by
  have hv : scale j * p.v = p.v := congr_arg P.v h
  have hz : scale j^3 * p.z = p.z := congr_arg P.z h
  have hv₀ : p.v = 0 := by
    by_contra hn
    exact (scale_nontrivial j hj).1 (mul_right_cancel₀ hn (hv.trans (one_mul _).symm))
  have hz₀ : p.z = 0 := by
    by_contra hn
    exact (scale_nontrivial j hj).2 (mul_right_cancel₀ hn (hz.trans (one_mul _).symm))
  exact P.ext hv₀ hz₀

private theorem centralizer_right (j : C) (hj : j ≠ 1) :
    Subgroup.centralizer ({right j} : Set G) = right.range := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have hl : g.left = action j g.left := by
      have hl := congr_arg SemidirectProduct.left h
      change g.left * actionHom (proj g) 1 = 1 * actionHom j g.left at hl
      simp only [map_one, mul_one, one_mul] at hl
      exact hl
    have h₀ := fixed_action j hj _ hl.symm
    exact ⟨proj g, by simpa only [h₀, map_one, one_mul] using coordinates g⟩
  · rintro ⟨k, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]

private theorem centralizer_left_le_kernel (p : P) (hp : p ≠ 1) :
    Subgroup.centralizer ({left p} : Set G) ≤ kernelP := by
  intro g hg
  change proj g = 1
  by_contra hj
  have h := Subgroup.mem_centralizer_singleton_iff.mp hg
  have hp' : g.left * actionHom (proj g) p = p * actionHom 1 g.left :=
    congr_arg SemidirectProduct.left h
  rw [map_one, MulAut.one_apply] at hp'
  have hv : g.left.v + scale (proj g) * p.v = p.v + g.left.v :=
    congr_arg P.v hp'
  have hv₀ : p.v = 0 := by
    have h' : scale (proj g) * p.v = p.v := add_left_cancel (hv.trans (add_comm _ _))
    by_contra hn
    exact (scale_nontrivial _ hj).1 (mul_right_cancel₀ hn (h'.trans (one_mul _).symm))
  have hz := congr_arg P.z hp'
  change g.left.z + scale (proj g)^3 * p.z + g.left.v * (scale (proj g) * p.v)^2 =
    p.z + g.left.z + p.v * g.left.v^2 at hz
  simp only [hv₀, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hz
  have h' : scale (proj g)^3 * p.z = p.z := add_left_cancel (hz.trans (add_comm _ _))
  apply hp
  refine P.ext hv₀ ?_
  by_contra hn
  exact (scale_nontrivial _ hj).2 (mul_right_cancel₀ hn (h'.trans (one_mul _).symm))
private theorem generator_ne_one : generator ≠ 1 := by decide

private theorem commutes_s_eq_right {g : G} (h : g * s = s * g) :
    ∃ j : C, right j = g := by
  simpa only [s, centralizer_right _ generator_ne_one, MonoidHom.mem_range] using
    (Subgroup.mem_centralizer_singleton_iff.mpr h :
      g ∈ Subgroup.centralizer ({s} : Set G))

private theorem center_eq_bot : Subgroup.center G = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro g hg
  have h := Subgroup.mem_center_iff.mp hg
  obtain ⟨j, rfl⟩ := commutes_s_eq_right (h s).symm
  let p : P := ⟨1, 0⟩
  have hv := congr_arg (fun a : G => a.left.v) (h (left p))
  change 1 + scale (1 : C) * 0 = 0 + scale j * 1 at hv
  simp only [mul_zero, add_zero, zero_add, mul_one] at hv
  have hj : j = 1 := by
    by_contra hn
    exact (scale_nontrivial _ hn).1 hv.symm
  simp [hj]

private theorem alpha_outer (t : G) : MulAut.conj t ≠ alpha := by
  intro h
  have hs := DFunLike.congr_fun h s
  change t * s * t⁻¹ = alpha (right generator) at hs
  rw [alpha_right] at hs
  obtain ⟨j, rfl⟩ := commutes_s_eq_right (mul_inv_eq_iff_eq_mul.mp hs)
  let p : P := ⟨1, 0⟩
  have hp := DFunLike.congr_fun h (left p)
  rw [conj_right_left, alpha_left, SemidirectProduct.inl_inj] at hp
  have hv := congr_arg P.v hp
  change scale j * 1 = 1 at hv
  rw [mul_one] at hv
  have hj : j = 1 := by
    by_contra hn
    exact (scale_nontrivial _ hn).1 hv
  subst j
  have hz := congr_arg P.z hp
  change scale (1 : C)^3 * 0 = 0 + (1 : F16)^8 at hz
  exact zero_ne_one (by simpa only [mul_zero, one_pow, zero_add] using hz)

/-- Every nontrivial coset of the kernel is one conjugacy class. -/
private theorem outside_conjugate (g : G) (hg : proj g ≠ 1) :
    ∃ q : P, MulAut.conj (left q) (right (proj g)) = g := by
  let a := scale (proj g)
  let b := scale (proj g)^3
  have ha : 1 - a ≠ 0 := sub_ne_zero.mpr (scale_nontrivial _ hg).1.symm
  have hb : 1 - b ≠ 0 := sub_ne_zero.mpr (scale_nontrivial _ hg).2.symm
  let x := g.left.v / (1 - a)
  let y := (g.left.z + g.left.v * (a * x)^2) / (1 - b)
  have hx : x * (1 - a) = g.left.v := div_mul_cancel₀ _ ha
  have hy : y * (1 - b) = g.left.z + g.left.v * (a * x)^2 := div_mul_cancel₀ _ hb
  refine ⟨⟨x, y⟩, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply SemidirectProduct.ext
  · ext
    · change x + scale (1 : C) * 0 = g.left.v + a * x
      rw [mul_zero, add_zero, mul_sub, mul_one] at *
      exact (sub_eq_iff_eq_add.mp hx).trans (by rw [mul_comm x a])
    · change y + (scale (1 : C))^3 * 0 + x * (scale (1 : C) * 0)^2 =
        g.left.z + b * y + g.left.v * (a * x)^2
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      rw [mul_sub, mul_one] at hy
      calc
        y = (g.left.z + g.left.v * (a * x)^2) + y * b := sub_eq_iff_eq_add.mp hy
        _ = _ := by ring
  · change 1 * proj g = proj g * 1
    rw [one_mul, mul_one]

private theorem alphaP_conjugate (p : P) :
    ∃ q : P, alphaP p = MulAut.conj q p := by
  obtain ⟨u, hu⟩ := artin_schreier p.v
  let q : P := ⟨p.v * u, 0⟩
  refine ⟨q, eq_mul_inv_iff_mul_eq.mpr ?_⟩
  ext
  · change p.v + p.v * u = p.v * u + p.v
    ring
  · change p.z + p.v^8 + 0 + p.v * (p.v * u)^2 =
      0 + p.z + p.v * u * p.v^2
    have h : p.v^8 = p.v^3 * (u^2 + u) := by rw [hu]; ring
    rw [h]
    calc
      _ = p.z + p.v * u * p.v^2 + (p.v^3 * u^2 + p.v^3 * u^2) := by ring
      _ = _ := by rw [add_self_zero, add_zero, zero_add]

private theorem alpha_class_preserving (g : G) : ∃ t : G, alpha g = MulAut.conj t g := by
  by_cases hg : proj g = 1
  · have he : g = left g.left := by simpa only [hg, map_one, mul_one] using (coordinates g).symm
    obtain ⟨q, hq⟩ := alphaP_conjugate g.left
    refine ⟨left q, ?_⟩
    calc
      alpha g = alpha (left g.left) := congr_arg alpha he
      _ = left (MulAut.conj q g.left) := by rw [alpha_left, hq]
      _ = MulAut.conj (left q) (left g.left) := by simp only [MulAut.conj_apply, map_mul, map_inv]
      _ = MulAut.conj (left q) g := congr_arg (MulAut.conj (left q)) he.symm
  · obtain ⟨q, hq⟩ := outside_conjugate g hg
    obtain ⟨p, hp⟩ := outside_conjugate (alpha g) (by simpa only [proj_alpha])
    refine ⟨left p * (left q)⁻¹, ?_⟩
    rw [proj_alpha] at hp
    calc
      alpha g = MulAut.conj (left p) (right (proj g)) := hp.symm
      _ = MulAut.conj (left p * (left q)⁻¹) (MulAut.conj (left q) (right (proj g))) := by
        simp only [MulAut.conj_apply]
        group
      _ = _ := congr_arg _ hq
end Militaru

/-! ## Preservation of stabilizer and translation pairs -/

namespace Militaru

open F16

private theorem kernel_isPGroup : IsPGroup 2 kernelP :=
  IsPGroup.of_card (n := 8) cardKernelP

private theorem self_normalizing_eq {H K : Subgroup G} (hle : H ≤ K)
    (hn : ∀ g ∈ Subgroup.normalizer (H : Set G), g ∈ K → g ∈ H)
    (p : ℕ) [Fact p.Prime] (hp : IsPGroup p K) :
    H = K := by
  have := hp.isNilpotent
  have hs : Subgroup.normalizer (H.subgroupOf K : Set K) = H.subgroupOf K := by
    apply le_antisymm ?_ Subgroup.le_normalizer
    intro g hg
    rw [← Subgroup.subgroupOf_normalizer_eq hle] at hg
    exact hn g hg g.2
  exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp <|
    normalizerCondition_iff_only_full_group_self_normalizing.mp
      Group.normalizerCondition_of_isNilpotent _ hs)

private theorem map_centralizer (β : MulAut G) (c : G) :
    (Subgroup.centralizer ({c} : Set G)).map β.toMonoidHom = Subgroup.centralizer {β c} := by
  ext g
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, ← β.injective.eq_iff]
  simp only [map_mul, MulEquiv.apply_symm_apply]

private theorem nonidentity_centralizer (c : G) (hc : c ≠ 1) :
    IsPGroup 2 (Subgroup.centralizer ({c} : Set G)) ∨
      IsPGroup 5 (Subgroup.centralizer ({c} : Set G)) := by
  by_cases h : proj c = 1
  · have he : left c.left = c := by simpa only [h, map_one, mul_one] using coordinates c
    have hn : c.left ≠ 1 := fun hh => hc <| by rw [← he, hh, map_one]
    exact Or.inl (kernel_isPGroup.to_le (he ▸ centralizer_left_le_kernel _ hn))
  · obtain ⟨q, hq⟩ := outside_conjugate c h
    have hC : Nat.card C = 5 := by
      change Nat.card (ZMod 5) = 5
      rw [Nat.card_eq_fintype_card, ZMod.card]
    have hP : IsPGroup 5 C := IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hC)
    have hr : IsPGroup 5 (Subgroup.centralizer ({right (proj c)} : Set G)) := by
      rw [centralizer_right _ h]
      rw [← Subgroup.map_top]
      exact (hP.to_subgroup ⊤).map right
    exact Or.inr (by
      rw [← hq, ← map_centralizer]
      exact hr.map (MulAut.conj (left q)).toMonoidHom)

private theorem right_range_le_of_mem {H : Subgroup G} {j : C} (hj : j ≠ 1) (h : right j ∈ H) :
    right.range ≤ H := by
  rintro _ ⟨k, rfl⟩
  obtain ⟨n, rfl⟩ := can_generate j hj k
  rw [map_pow]
  exact H.pow_mem h _

private theorem conjugate_closed {H : Subgroup G} (h : right.range ≤ H)
    (j : C) {p : P} (hp : left p ∈ H) : left (action j p) ∈ H := by
  rw [← conj_right_left, MulAut.conj_apply]
  have hj : right j ∈ H := h ⟨j, rfl⟩
  exact H.mul_mem (H.mul_mem hj hp) (H.inv_mem hj)

private def centralLine (H : Subgroup G) : AddSubgroup F16 where
  carrier := {z | left ⟨0, z⟩ ∈ H}
  zero_mem' := by
    change left 1 ∈ H
    rw [map_one]
    exact H.one_mem
  add_mem' {x y} hx hy := by
    change left ⟨0, x + y⟩ ∈ H
    rw [← show left ⟨0, x⟩ * left ⟨0, y⟩ = left ⟨0, x + y⟩ by
      rw [← map_mul, SemidirectProduct.inl_inj]; ext <;> simp]
    exact H.mul_mem hx hy
  neg_mem' {x} hx := show left ⟨0, -x⟩ ∈ H from neg_eq_self x ▸ hx

private def firstImage (H : Subgroup G) : AddSubgroup F16 where
  carrier := {v | ∃ z, left ⟨v, z⟩ ∈ H}
  zero_mem' := ⟨0, left.map_one.symm ▸ H.one_mem⟩
  add_mem' {x y} := by
    rintro ⟨z, hx⟩ ⟨w, hy⟩
    exact ⟨z + w + x * y^2, map_mul left ⟨x, z⟩ ⟨y, w⟩ ▸ H.mul_mem hx hy⟩
  neg_mem' {x} hx := neg_eq_self x ▸ hx

/-- A nonzero invariant additive subgroup is full if four scalar powers span the field. -/
private theorem full_of_stable (A : AddSubgroup F16) (l : F16)
    (span : ∀ u, ∃ a b c d, linearCombination l a b c d = u)
    (stable : ∀ x ∈ A, l * x ∈ A)
    {x : F16} (hx : x ∈ A) (hne : x ≠ 0) (y : F16) : y ∈ A := by
  have hp (n : ℕ) : l^n * x ∈ A := by
    induction n with
    | zero => simpa only [pow_zero, one_mul] using hx
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact stable _ ih
  have term (a : Bool) (z : F16) (hz : z * x ∈ A) : (if a then z else 0) * x ∈ A := by
    cases a
    · simpa only [Bool.false_eq_true, ite_false, zero_mul] using A.zero_mem
    · exact hz
  obtain ⟨a, b, c, d, hu⟩ := span (y / x)
  rw [← div_mul_cancel₀ y hne, ← hu, linearCombination, add_mul, add_mul, add_mul]
  exact A.add_mem (A.add_mem (A.add_mem (term a 1 (by simpa only [one_mul] using hx))
    (term b l (by simpa only [pow_one] using hp 1))) (term c _ (hp 2))) (term d _ (hp 3))

private theorem centralLine_full_of_nonzero {H : Subgroup G} (hr : right.range ≤ H)
    {z : F16} (hz : z ∈ centralLine H) (hne : z ≠ 0) (y : F16) :
    y ∈ centralLine H := by
  apply full_of_stable (centralLine H) (lambda^3) span_cube_powers ?_ hz hne
  intro w hw
  have h := conjugate_closed hr generator hw
  change left ⟨scale generator * 0, scale generator^3 * w⟩ ∈ H at h
  change left ⟨0, lambda^3 * w⟩ ∈ H
  simpa only [scale_generator, mul_zero] using h

private theorem centralLine_full_of_first {H : Subgroup G} (hr : right.range ≤ H)
    {p : P} (hp : left p ∈ H) (hv : p.v ≠ 0) (y : F16) :
    y ∈ centralLine H := by
  let q := action generator p
  have hq : left q ∈ H := conjugate_closed hr generator hp
  let d := p.v * q.v^2 + q.v * p.v^2
  have hd : d = p.v^3 * (lambda^2 + lambda) := by
    change p.v * (scale generator * p.v)^2 + (scale generator * p.v) * p.v^2 = _
    rw [scale_generator]
    ring
  have hne : d ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (pow_ne_zero _ hv) (by decide)
  have hcomm : left ⟨0, d⟩ * (left q * left p) = left p * left q := by
    simp only [← map_mul, SemidirectProduct.inl_inj]
    ext
    · simp only [P.mul_v, zero_add]; exact add_comm _ _
    · simp only [P.mul_z, zero_mul, add_zero]
      change (p.v * q.v^2 + q.v * p.v^2) + (q.z + p.z + q.v * p.v^2) =
        p.z + q.z + p.v * q.v^2
      calc
        _ = (p.z + q.z + p.v * q.v^2) + (q.v * p.v^2 + q.v * p.v^2) := by ring
        _ = _ := by rw [add_self_zero, add_zero]
  have hmem : d ∈ centralLine H := by
    change left ⟨0, d⟩ ∈ H
    rw [(eq_mul_inv_iff_mul_eq.mpr hcomm : left ⟨0, d⟩ =
      (left p * left q) * (left q * left p)⁻¹)]
    exact H.mul_mem (H.mul_mem hp hq) (H.inv_mem (H.mul_mem hq hp))
  exact centralLine_full_of_nonzero hr hmem hne y

private theorem all_left_of_first {H : Subgroup G} (hr : right.range ≤ H)
    {p : P} (hp : left p ∈ H) (hv : p.v ≠ 0) (q : P) :
    left q ∈ H := by
  have hfirst : q.v ∈ firstImage H := by
    apply full_of_stable (firstImage H) lambda span_powers ?_
      (show p.v ∈ firstImage H from ⟨p.z, hp⟩) hv
    rintro w ⟨z, hz⟩
    refine ⟨lambda^3 * z, ?_⟩
    have h := conjugate_closed hr generator hz
    change left ⟨scale generator * w, scale generator^3 * z⟩ ∈ H at h
    simpa only [scale_generator] using h
  obtain ⟨z, hz⟩ := hfirst
  have hcentral := centralLine_full_of_first hr hp hv (q.z - z)
  change left ⟨0, q.z - z⟩ ∈ H at hcentral
  have he : left ⟨0, q.z - z⟩ * left ⟨q.v, z⟩ = left q := by
    rw [← map_mul, SemidirectProduct.inl_inj]
    ext <;> simp
  exact he ▸ H.mul_mem hcentral hz

private theorem left_mem_of_mem {H : Subgroup G} (hr : right.range ≤ H)
    {g : G} (hg : g ∈ H) : left g.left ∈ H := by
  rw [eq_mul_inv_iff_mul_eq.mpr (coordinates g)]
  exact H.mul_mem hg (H.inv_mem (hr ⟨proj g, rfl⟩))

/-- The subgroups containing the five-element complement are that complement,
the group with zero first coordinate, and the full group. -/
private theorem normalized_subgroup_cases {H : Subgroup G} (hr : right.range ≤ H) :
    H = right.range ∨ (∀ g : G, g ∈ H ↔ g.left.v = 0) ∨ H = ⊤ := by
  by_cases hfirst : ∃ g ∈ H, g.left.v ≠ 0
  · obtain ⟨g, hg, hv⟩ := hfirst
    right; right
    rw [Subgroup.eq_top_iff']
    intro q
    rw [← coordinates q]
    exact H.mul_mem (all_left_of_first hr (left_mem_of_mem hr hg) hv q.left)
      (hr ⟨proj q, rfl⟩)
  push Not at hfirst
  by_cases hcentral : ∃ z ∈ centralLine H, z ≠ 0
  · obtain ⟨z, hz, hne⟩ := hcentral
    right; left
    intro g
    refine ⟨hfirst g, fun hv => ?_⟩
    have hl : left g.left ∈ H := by
      have he : g.left = ⟨0, g.left.z⟩ := P.ext hv rfl
      rw [he]
      exact centralLine_full_of_nonzero hr hz hne _
    rw [← coordinates g]
    exact H.mul_mem hl (hr ⟨proj g, rfl⟩)
  push Not at hcentral
  left
  apply le_antisymm ?_ hr
  intro g hg
  have hv := hfirst g hg
  have hz : g.left.z ∈ centralLine H := by
    change left ⟨0, g.left.z⟩ ∈ H
    rw [← (P.ext hv rfl : g.left = ⟨0, g.left.z⟩)]
    exact left_mem_of_mem hr hg
  have he : g.left = 1 := P.ext hv (hcentral _ hz)
  exact ⟨proj g, by simpa only [he, map_one, one_mul] using coordinates g⟩

private theorem alpha_fixes_zero_first (g : G) (h : g.left.v = 0) : alpha g = g := by
  apply SemidirectProduct.ext
  · apply P.ext
    · rfl
    · change g.left.z + g.left.v^8 = g.left.z
      rw [h, zero_pow (by decide : 8 ≠ 0), add_zero]
  · rfl

private theorem normalized_subgroup_fixed {H : Subgroup G} (hr : right.range ≤ H) :
    H.map alpha.toMonoidHom = H := by
  have fixed (h : ∀ g ∈ H, alpha g = g) : H.map alpha.toMonoidHom = H := by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩
      change alpha g ∈ H
      rw [h g hg]
      exact hg
    · intro g hg
      exact ⟨g, hg, h g hg⟩
  rcases normalized_subgroup_cases hr with h | h | h
  · apply fixed
    intro g hg
    rw [h] at hg
    obtain ⟨j, rfl⟩ := hg
    exact alpha_right j
  · exact fixed fun g hg => alpha_fixes_zero_first g ((h g).mp hg)
  · rw [h, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr alpha.surjective

private theorem conjugate_normalized_map {H : Subgroup G}
    (hs : ∃ g ∈ H, proj g ≠ 1) :
    ∃ t : G, H.map alpha.toMonoidHom = H.map (MulAut.conj t).toMonoidHom := by
  obtain ⟨g, hg, hn⟩ := hs
  obtain ⟨q, hq⟩ := outside_conjugate g hn
  let k := left q
  let β := MulAut.conj k
  let K := H.map β.symm.toMonoidHom
  have hr : right.range ≤ K := right_range_le_of_mem hn
    (Subgroup.mem_map_equiv.mpr (show β (right (proj g)) ∈ H by
      change MulAut.conj (left q) (right (proj g)) ∈ H
      rwa [hq]))
  have hk : K.map β.toMonoidHom = H := by
    ext x
    change x ∈ (H.map β.symm.toMonoidHom).map β.toMonoidHom ↔ x ∈ H
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulEquiv.symm_symm,
      MulEquiv.apply_symm_apply]
  refine ⟨alpha k * k⁻¹, ?_⟩
  let γ := MulAut.conj (alpha k * k⁻¹)
  have he : (β.trans alpha).toMonoidHom =
      (alpha.trans (β.trans γ)).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change alpha (MulAut.conj k x) = MulAut.conj (alpha k * k⁻¹) (MulAut.conj k (alpha x))
    simp only [MulAut.conj_apply]
    simp only [map_mul, map_inv]
    group
  calc
    H.map alpha.toMonoidHom = (K.map β.toMonoidHom).map alpha.toMonoidHom :=
      congr_arg _ hk.symm
    _ = K.map (β.trans alpha).toMonoidHom := Subgroup.map_map _ _ _
    _ = (K.map alpha.toMonoidHom).map (β.trans γ).toMonoidHom := by
      rw [he]
      exact (Subgroup.map_map K (β.trans γ).toMonoidHom alpha.toMonoidHom).symm
    _ = K.map (β.trans γ).toMonoidHom := congr_arg _ (normalized_subgroup_fixed hr)
    _ = (K.map β.toMonoidHom).map γ.toMonoidHom :=
      (Subgroup.map_map K γ.toMonoidHom β.toMonoidHom).symm
    _ = H.map γ.toMonoidHom := congr_arg _ hk

private theorem admissible_pairs_preserved (H : Subgroup G) (c : G) (h : Admissible H c) :
    ∃ t : G, H.map alpha.toMonoidHom = H.map (MulAut.conj t).toMonoidHom ∧
      alpha c = MulAut.conj t c := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases hc : c = 1
  · subst c
    have hn : ∀ g ∈ Subgroup.normalizer (H : Set G), g ∈ H :=
      fun g hg => h.2 g hg (Subgroup.mem_centralizer_singleton_iff.mpr (by simp))
    have hs : ∃ g ∈ H, proj g ≠ 1 := by
      by_contra! he
      have hle : H ≤ kernelP := he
      have hEq := self_normalizing_eq hle (fun g hg _ => hn g hg) 2 kernel_isPGroup
      have hnorm : H.Normal := hEq.symm ▸ inferInstanceAs proj.ker.Normal
      have hmem : s ∈ H := hn s (by
        rw [Subgroup.normalizer_eq_top_iff.mpr hnorm]
        exact Subgroup.mem_top s)
      exact (by decide : generator ≠ 1) (he s hmem)
    obtain ⟨t, ht⟩ := conjugate_normalized_map hs
    exact ⟨t, ht, by simp⟩
  · obtain ⟨t, ht⟩ := alpha_class_preserving c
    have hEq : H = Subgroup.centralizer {c} := by
      rcases nonidentity_centralizer c hc with hp | hp
      · exact self_normalizing_eq h.1 h.2 2 hp
      · exact self_normalizing_eq h.1 h.2 5 hp
    refine ⟨t, ?_, ht⟩
    rw [hEq, map_centralizer, map_centralizer, ht]

/-- The 1280-element group is excluded for every rack, including infinite racks. -/
private theorem no_rack (X : Type*) [Rack X] : ¬ Nonempty (G ≃* rackAut X) :=
  fun ⟨e⟩ => rack_obstruction e center_eq_bot alpha alpha_outer admissible_pairs_preserved

private theorem no_quandle (X : Type*) [Quandle X] : ¬ Nonempty (G ≃* rackAut X) :=
  no_rack X

universe u

/-- A single counterexample answers both branches of Militaru's Question 2. -/
private theorem question_two :
    Nat.card G = 1280 ∧ Subgroup.center G = ⊥ ∧
      (∀ (X : Type u) [Finite X] [Rack X], ¬ Nonempty (G ≃* rackAut X)) ∧
      (∀ (X : Type u) [Finite X] [Quandle X], ¬ Nonempty (G ≃* rackAut X)) :=
  ⟨cardG, center_eq_bot, fun X _ _ => no_rack X, fun X _ _ => no_quandle X⟩
end Militaru

namespace Militaru

/-- In Militaru's convention, `x ◁ y = Shelf.act y x`. The existential binders
range over every finite carrier and every rack or quandle structure on it. -/
def claim : Prop :=
  ∀ (K : Type) [Group K] [Finite K], Subgroup.center K = ⊥ →
    (∃ (X : Type) (r : Rack X), Finite X ∧ Nonempty (K ≃* @rackAut X r.toShelf)) ∨
    (∃ (X : Type) (q : Quandle X), Finite X ∧
      Nonempty (K ≃* @rackAut X q.toRack.toShelf))

/-- A centerless group of order 1280 has neither a finite rack nor a finite
quandle realization as a full automorphism group. -/
theorem result : ¬ claim := by
  obtain ⟨_, hcenter, hrack, hquandle⟩ := question_two
  intro h
  rcases h G hcenter with ⟨X, r, hfinite, e⟩ | ⟨X, q, hfinite, e⟩
  · exact @hrack X hfinite r e
  · exact @hquandle X hfinite q e
end Militaru
