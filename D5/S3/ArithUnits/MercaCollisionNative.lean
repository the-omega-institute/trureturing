/- GID: D5/S3/ArithUnits/MercaCollisionNative
   generality: G
   mirror-B: D5/B/S3/ArithUnits/MercaCollisionNative
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native CRT equivalence restricts a prime-extension comap subgroup to the product of its local subgroup and the new-prime unit group. -/

import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.RingTheory.ZMod.UnitsCyclic
import D5.S3.ArithUnits.MercaCosetFiberLift

set_option autoImplicit false

namespace D5.S3.ArithUnits.MercaCollisionNative

open scoped Pointwise

noncomputable section

def crtUnits {r ell : ℕ} (hcop : Nat.Coprime r ell) :
    (ZMod (r * ell))ˣ ≃* (ZMod r)ˣ × (ZMod ell)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans .prodUnits

theorem crtUnits_fst_reduceUnits {r ell : ℕ} (hcop : Nat.Coprime r ell)
    (x : (ZMod (r * ell))ˣ) :
    (crtUnits hcop x).1 =
      D5.S3.ArithUnits.MercaCosetFiberLift.reduceUnits r ell x := by
  apply Units.ext
  change ((ZMod.chineseRemainder hcop (x : ZMod (r * ell))).1) =
    ((x : ZMod (r * ell)).cast : ZMod r)
  simp [ZMod.chineseRemainder, ZMod.castHom_apply]

theorem crt_comap_map_prod {r ell : ℕ} (hcop : Nat.Coprime r ell)
    (K : Subgroup (ZMod r)ˣ) :
    let f := D5.S3.ArithUnits.MercaCosetFiberLift.reduceUnits r ell
    let H := K.comap f
    H.map (crtUnits hcop : (ZMod (r * ell))ˣ →* (ZMod r)ˣ × (ZMod ell)ˣ) =
      K.prod (⊤ : Subgroup (ZMod ell)ˣ) := by
  dsimp
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_prod]
    constructor
    · change (crtUnits hcop x).1 ∈ K
      rw [crtUnits_fst_reduceUnits hcop x]
      exact hx
    · exact Subgroup.mem_top _
  · intro hy
    rw [Subgroup.mem_prod] at hy
    refine ⟨(crtUnits hcop).symm y, ?_, ?_⟩
    · change D5.S3.ArithUnits.MercaCosetFiberLift.reduceUnits r ell
          ((crtUnits hcop).symm y) ∈ K
      rw [← crtUnits_fst_reduceUnits hcop ((crtUnits hcop).symm y)]
      simpa using hy.1
    · simp

def crt_comap_equiv_prod {r ell : ℕ} (hcop : Nat.Coprime r ell)
    (K : Subgroup (ZMod r)ˣ) :
    K.comap (D5.S3.ArithUnits.MercaCosetFiberLift.reduceUnits r ell) ≃*
        K × (ZMod ell)ˣ := by
  let e := crtUnits hcop
  let H := K.comap
    (D5.S3.ArithUnits.MercaCosetFiberLift.reduceUnits r ell)
  let hm : H ≃* H.map (e : (ZMod (r * ell))ˣ →* (ZMod r)ˣ × (ZMod ell)ˣ) :=
    e.subgroupMap H
  let hc : H.map (e : (ZMod (r * ell))ˣ →* (ZMod r)ˣ × (ZMod ell)ˣ) ≃*
      K.prod (⊤ : Subgroup (ZMod ell)ˣ) :=
    MulEquiv.subgroupCongr (crt_comap_map_prod hcop K)
  let hp : K.prod (⊤ : Subgroup (ZMod ell)ˣ) ≃* K × (⊤ : Subgroup (ZMod ell)ˣ) :=
    Subgroup.prodEquiv K ⊤
  let ht : (⊤ : Subgroup (ZMod ell)ˣ) ≃* (ZMod ell)ˣ :=
    Subgroup.topEquiv
  exact hm.trans (hc.trans (hp.trans (MulEquiv.prodCongr (MulEquiv.refl K) ht)))

theorem crt_comap_card {r ell : ℕ} (hell : Nat.Prime ell)
    (hcop : Nat.Coprime r ell) (K : Subgroup (ZMod r)ˣ) :
    Nat.card (K.comap
      (D5.S3.ArithUnits.MercaCosetFiberLift.reduceUnits r ell)) =
      Nat.card K * (ell - 1) := by
  letI : Fintype K := Fintype.ofFinite K
  letI : NeZero ell := ⟨hell.ne_zero⟩
  have hcardunits : Nat.card (ZMod ell)ˣ = ell - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact (Nat.totient_eq_iff_prime hell.pos).2 hell
  rw [Nat.card_congr (crt_comap_equiv_prod hcop K).toEquiv]
  rw [Nat.card_prod, hcardunits]

end
end D5.S3.ArithUnits.MercaCollisionNative
