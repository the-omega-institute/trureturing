/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLPrimePower
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/ShapeLPrimePower
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.GroupTheory.Sylow]
   utility: none
   digest: Sharp connectivity six in shape (L) at degree three times an odd prime power plus one. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeLEvenDegree
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# Vertex connectivity in shape (L) at odd prime-power parameters

See [Bašić and Potočnik, §6](https://arxiv.org/html/2612.18646v1#S6.p2.1).
-/

set_option autoImplicit false

universe u

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph Equiv MulAction
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

private theorem sylow_pretransitive
    {H X : Type*} [Group H] [Finite H] [Finite X] [MulAction H X]
    [IsPretransitive H X] {p e : ℕ} [hp : Fact p.Prime]
    (P : Sylow p H) (hcard : Nat.card X = p ^ e) (x : X) :
    IsPretransitive P.toSubgroup X := by
  have hle : (stabilizer P.toSubgroup x).map P.toSubgroup.subtype ≤ stabilizer H x := by
    rintro _ ⟨g, hg, rfl⟩
    exact hg
  have hdvd := Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_map_subtype, index_stabilizer_of_transitive, hcard] at hdvd
  have hcop := hp.out.coprime_pow_of_not_dvd (m := e) P.not_dvd_index
  have horbit := hcop.symm.dvd_of_dvd_mul_right hdvd
  rw [index_stabilizer] at horbit
  have hpos : 0 < (orbit P.toSubgroup x).ncard :=
    (show (orbit P.toSubgroup x).Nonempty from ⟨x, mem_orbit_self x⟩).ncard_pos
  apply (isPretransitive_iff_orbit_eq_univ x).mpr
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
  rw [Set.ncard_univ, hcard]
  exact Nat.le_of_dvd hpos horbit

private theorem fixed_point_residue
    {H A : Type*} [Group H] [Finite H] [Finite A] [MulAction H A]
    {p q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (P : Sylow p H)
    (hq : p ∣ q) (ht : 2 * Nat.card A = 3 * q + 1) :
    Nat.card (fixedPoints P.toSubgroup A) % p = (p + 1) / 2 ∧
    2 ≤ Nat.card (fixedPoints P.toSubgroup A) := by
  have hodd := hp.out.odd_of_ne_two (by omega)
  have hres : 2 * ((p + 1) / 2) = p + 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hq0 : q ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hq
  have ht1 : 2 * Nat.card A ≡ 1 [MOD p] := by
    rw [ht]
    simpa using (hq0.mul_left 3).add_right 1
  have hres1 : 2 * ((p + 1) / 2) ≡ 1 [MOD p] := by
    rw [hres]
    exact Nat.modulus_add_modEq_iff.mpr (Nat.ModEq.refl 1)
  have hcop : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr (by
    intro hdvd
    have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega)
  have htre : Nat.card A ≡ (p + 1) / 2 [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hcop (ht1.trans hres1.symm)
  have hfix := (P.isPGroup'.card_modEq_card_fixedPoints A).symm.trans htre
  have hrlt : (p + 1) / 2 < p := by omega
  have hmod : Nat.card (fixedPoints P.toSubgroup A) % p = (p + 1) / 2 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hrlt] using hfix
  have hle := Nat.mod_le (Nat.card (fixedPoints P.toSubgroup A)) p
  exact ⟨hmod, by omega⟩

/-- A Sylow subgroup of a left vertex stabilizer forces a pair of left vertices
with the same right neighborhood. Coprimality of the part size and the degree forbids this. -/
private theorem prime_power_two_fiber_obstruction {A B : Type*} [Fintype A] [Fintype B]
    {p e t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 2 ≤ e)
    (ht : 2 * t = 3 * p ^ e + 1) (hA : Fintype.card A = t) (hB : Fintype.card B = t)
    (R : A → B → Prop) [DecidableRel R]
    (hleft : ∀ a, (univ.filter (R a)).card = p ^ e)
    (hright : ∀ b, (univ.filter fun a => R a b).card = p ^ e)
    (H : Subgroup (Perm A × Perm B))
    (hpres : ∀ (g : H) a b, R (g.val.1 a) (g.val.2 b) ↔ R a b)
    (htrans : ∀ a a', ∃ g : H, g.val.1 a = a')
    (hlocal : ∀ a b b', R a b → R a b' →
      ∃ g : H, g.val.1 a = a ∧ g.val.2 b = b') : False := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hqpos : 0 < p ^ e := pow_pos hp.pos _
  have hqlo : 9 ≤ p ^ e := calc
    9 = 3 ^ (2 : ℕ) := rfl
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 _
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hpdvd : p ∣ p ^ e := dvd_pow_self _ (by omega)
  have hndvd : ¬ p ∣ t := by
    intro hdvd
    have hone : p ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpdvd 3)).mp
      (ht ▸ dvd_mul_of_dvd_right hdvd 2)
    exact hp.ne_one (Nat.dvd_one.mp hone)
  have hinj := left_neighborhood_injective R hqpos
    (hA ▸ hp.coprime_pow_of_not_dvd hndvd) hleft hright H hpres htrans
  have hApos : 0 < Fintype.card A := by omega
  let a : A := Classical.choice (Fintype.card_pos_iff.mp hApos)
  let N : Finset B := univ.filter (R a)
  have hN : N.card = p ^ e := hleft a
  have hmem (b : B) : b ∈ N ↔ R a b := by simp [N]
  obtain ⟨b, hb⟩ := card_pos.mp (hN.symm ▸ hqpos)
  let leftHom : H →* Perm A := (MonoidHom.fst _ _).comp H.subtype
  let _ : MulAction H A := MulAction.compHom A leftHom
  let K := stabilizer H a
  have hfix (g : K) : g.val.val.1 a = a := g.property
  let _ : MulAction K N := {
    smul g z := ⟨g.val.val.2 z.val, (hmem _).mpr
      ((hfix g ▸ hpres g.val a z.val).mpr ((hmem _).mp z.property))⟩
    one_smul _ := Subtype.ext rfl
    mul_smul _ _ _ := Subtype.ext rfl
  }
  let _ : IsPretransitive K N := ⟨fun y y' => by
    obtain ⟨g, hg, hgy⟩ := hlocal a y.val y'.val
      ((hmem _).mp y.property) ((hmem _).mp y'.property)
    exact ⟨⟨g, hg⟩, Subtype.ext hgy⟩⟩
  let P : Sylow p K := Classical.choice inferInstance
  let _ : MulAction P.toSubgroup A := MulAction.compHom A (leftHom.comp (K.subtype.comp P.toSubgroup.subtype))
  let _ : IsPretransitive P.toSubgroup N :=
    sylow_pretransitive P (by simpa using hN) ⟨b, hb⟩
  have hfixCount :=
    (fixed_point_residue hp3 P hpdvd (A := A) (by simpa [Nat.card_eq_fintype_card, hA] using ht)).2
  have hfixed (x : A) (hx : x ∈ fixedPoints P.toSubgroup A) : univ.filter (R x) = N := by
    have hmeet : ∃ y ∈ N, R x y := by
      by_contra! hc
      have hsub : univ.filter (R x) ⊆ univ \ N := by
        intro y hy
        exact mem_sdiff.mpr ⟨mem_univ y, fun hn => hc y hn (mem_filter.mp hy).2⟩
      have hle := card_le_card hsub
      rw [hleft x, card_univ_sdiff, hB, hN] at hle
      omega
    obtain ⟨y, hy, hxy⟩ := hmeet
    have hsub : N ⊆ univ.filter (R x) := by
      intro w hw
      obtain ⟨g, hg⟩ := exists_smul_eq P.toSubgroup (⟨y, hy⟩ : N) ⟨w, hw⟩
      have hgw : g.val.val.val.2 y = w := congrArg Subtype.val hg
      have hgx : g.val.val.val.1 x = x := mem_fixedPoints.mp hx g
      exact mem_filter.mpr ⟨mem_univ _, by
        have h := (hpres g.val.val x y).mpr hxy
        rwa [hgx, hgw] at h⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hleft x, hN])).symm
  let _ := Fintype.ofFinite (fixedPoints P.toSubgroup A)
  have hcard : 1 < (univ : Finset (fixedPoints P.toSubgroup A)).card := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact hfixCount
  let aFix : fixedPoints P.toSubgroup A := ⟨a, mem_fixedPoints.mpr fun g => hfix g.val⟩
  obtain ⟨x, _, hne⟩ := exists_mem_ne hcard aFix
  exact hne (Subtype.ext (hinj ((hfixed x.val x.property).trans (hfixed a aFix.property).symm)))

end D5.S3.Combinatorics.Graph.VertexConnectivity
