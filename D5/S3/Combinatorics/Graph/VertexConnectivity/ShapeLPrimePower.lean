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
    have hsum : p ∣ 3 * p ^ e + 1 := ht ▸ dvd_mul_of_dvd_right hdvd 2
    have hone : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpdvd 3)).mpr hsum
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
  let _ : MulAction P.toSubgroup A :=
    MulAction.compHom A (leftHom.comp (K.subtype.comp P.toSubgroup.subtype))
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

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {U A : Finset V} [DecidableRel G.Adj]

/-- A singly labeled atom of internal degree `3 * p ^ e` cannot have boundary size at most five. -/
private theorem prime_power_atom_small_boundary_obstruction (hL : ShapeL G U) (hA : IsAtom G A)
    (hsub : A ⊆ U) (hboundary : ∀ z ∈ boundary G A, z ∉ U)
    {p e t k : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (he : 2 ≤ e)
    (hk : 2 ≤ k) (hkt : 3 * p ^ e + 1 = k * t) (hsmall : (boundary G A).card ≤ 5)
    (ht : ∀ z ∈ boundary G A, (A.bipartiteBelow G.Adj z).card = t)
    (hr : ∀ x ∈ A, ((univ \ U).bipartiteAbove G.Adj x).card = 1)
    (hdegree : ∀ x ∈ A, (A.bipartiteAbove G.Adj x).card = 3 * p ^ e) : False := by
  classical
  let q := p ^ e
  have hqlo : 9 ≤ q := calc
    9 = 3 ^ (2 : ℕ) := rfl
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 _
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hqOdd : Odd q := (hp.odd_of_ne_two (by omega)).pow
  change 3 * q + 1 = k * t at hkt
  change (∀ x ∈ A, (A.bipartiteAbove G.Adj x).card = 3 * q) at hdegree
  let B := boundary G A
  let label := atomSingleLabel hr
  have hlabelB {x : V} (hx : x ∈ A) : label x ∈ B :=
    atomSingleLabel_mem_boundary hr hsub hx
  have hlabelMap (f : G ≃g G) {x : V} (hx : x ∈ A) (hfx : f x ∈ A) :
      label (f x) = f (label x) := atomSingleLabel_map hL hr f hx hfx
  let F := fun z => A.filter (fun x => label x = z)
  let N := A.bipartiteAbove G.Adj
  let L := fun x => (N x).image label
  have hF (z : V) (hz : z ∈ B) : (F z).card = t := by
    rw [← ht z hz]
    congr 1
    ext x
    simp only [F, mem_filter, mem_bipartiteBelow]
    exact and_congr_right fun hx => by rw [show (label x = z) ↔ _ from eq_comm.trans (atomSingleLabel_spec hr hx z),
        and_iff_right (hboundary z hz)]
  have hNmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) (x y : V) :
      f y ∈ N (f x) ↔ y ∈ N x := by
    simp only [N, mem_bipartiteAbove, hf, f.map_adj_iff]
  have hFmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) (z x : V) :
      f x ∈ F (f z) ↔ x ∈ F z := by
    simp only [F, mem_filter, hf]
    exact and_congr_right fun hx => by
      rw [hlabelMap f hx ((hf x).mpr hx), f.injective.eq_iff]
  have hn := (by decide : Odd (3 : ℕ)).mul hqOdd
  have hArc := @atom_internal_arc_trans_preserving_atom _ _ _ _ _ _ _ _ hn hL hA hsub hdegree
  have htLe : 2 * t ≤ 3 * q + 1 := hkt ▸ Nat.mul_le_mul_right t hk
  have hFibers (x : V) (hx : x ∈ A) :
      (L x).Nonempty ∧ L x ⊆ B.erase (label x) ∧
        ∀ z ∈ L x, 3 * q = (L x).card * ((N x).filter fun v => label v = z).card ∧
          ((N x).filter fun v => label v = z).card ≤ t :=
    atom_single_label_neighbor_fibers hn (by omega) hL hA hsub ht hr hdegree hx
  have hLsubset (x : V) (hx : x ∈ A) : L x ⊆ B.erase (label x) := (hFibers x hx).2.1
  have hParts (x : V) (hx : x ∈ A) (z : V) (hz : z ∈ L x) :
      (L x).card = 3 ∧ ((N x).filter fun v => label v = z).card = q := by
    obtain ⟨hLnonempty, hsub, hfibers⟩ := hFibers x hx
    obtain ⟨hsum, hbound⟩ := hfibers z hz
    have hpos := card_pos.mpr hLnonempty
    have hle := card_le_card hsub
    rw [card_erase_of_mem (hlabelB hx)] at hle
    generalize (L x).card = m at hpos hle hsum ⊢
    have hm : m ≤ 4 := by
      change B.card ≤ 5 at hsmall
      omega
    obtain ⟨j, hj⟩ := hqOdd
    interval_cases m <;> omega
  have hLcard (x : V) (hx : x ∈ A) : (L x).card = 3 := by
    obtain ⟨z, hz⟩ := (hFibers x hx).1
    exact (hParts x hx z hz).1
  obtain ⟨x, hx⟩ := hA.1.1
  have htLow : q ≤ t := by
    obtain ⟨z, hz⟩ := (hFibers x hx).1
    have hle := ((hFibers x hx).2.2 z hz).2
    rwa [(hParts x hx z hz).2] at hle
  have hkTwo : k = 2 := by
    by_contra hne
    have hk3 := Nat.mul_le_mul_right t (show 3 ≤ k by omega)
    have htEq : t = q := by omega
    rw [htEq] at hkt
    have hdiv : q ∣ 3 * q + 1 := ⟨k, hkt.trans (Nat.mul_comm k q)⟩
    have hone : q ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_left q 3)).mpr hdiv
    have := Nat.dvd_one.mp hone
    omega
  have htEq : 2 * t = 3 * q + 1 := by rw [hkTwo] at hkt; exact hkt.symm
  have hFive : B.card = 5 → False := by
    intro hBcard
    have hLmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) (v c : V) :
        f c ∈ L (f v) ↔ c ∈ L v := by
      simp only [L, mem_image]
      constructor
      · rintro ⟨w, hw, he⟩
        obtain ⟨z, rfl⟩ := f.surjective w
        have hz := (hNmap f hf v z).mp hw
        have hzA := ((mem_bipartiteAbove G.Adj).mp hz).1
        exact ⟨z, hz, f.injective ((hlabelMap f hzA ((hf z).mpr hzA)).symm.trans he)⟩
      · rintro ⟨w, hw, rfl⟩
        have hwA := ((mem_bipartiteAbove G.Adj).mp hw).1
        exact ⟨f w, (hNmap f hf v w).mpr hw, hlabelMap f hwA ((hf w).mpr hwA)⟩
    have hSurj (b : V) (hb : b ∈ B) : (F b).Nonempty :=
      card_pos.mp ((hF b hb).symm ▸ (show 0 < t by omega))
    have hBmap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) {b : V} (hb : b ∈ B) :
        f b ∈ B := by
      obtain ⟨v, hv⟩ := hSurj b hb
      have ⟨hvA, hvb⟩ := mem_filter.mp hv
      rw [← hvb, ← hlabelMap f hvA ((hf v).mpr hvA)]
      exact hlabelB ((hf v).mpr hvA)
    let M := fun v => B.erase (label v) \ L v
    have hMcard (v : V) (hv : v ∈ A) : (M v).card = 1 := by
      change ((B.erase (label v)) \ L v).card = 1
      rw [card_sdiff_of_subset (hLsubset v hv), hLcard v hv,
        card_erase_of_mem (hlabelB hv), hBcard]
    let missing (v : V) := if hv : v ∈ A then (card_eq_one.mp (hMcard v hv)).choose else v
    have hM (v : V) (hv : v ∈ A) : M v = {missing v} := by
      simpa only [missing, dite_eq_left hv] using (card_eq_one.mp (hMcard v hv)).choose_spec
    have hmissing (v : V) (hv : v ∈ A) :
        missing v ∈ B.erase (label v) ∧ missing v ∉ L v := by
      exact mem_sdiff.mp (show missing v ∈ M v by rw [hM v hv]; exact mem_singleton_self _)
    have hMissingMap (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) {v : V} (hv : v ∈ A) :
        missing (f v) = f (missing v) := by
      obtain ⟨hvB, hvL⟩ := hmissing v hv
      obtain ⟨hne, hb⟩ := mem_erase.mp hvB
      have hfv := (hf v).mpr hv
      have hmem : f (missing v) ∈ M (f v) := mem_sdiff.mpr ⟨
        mem_erase.mpr ⟨by rw [hlabelMap f hv hfv]; exact fun he => hne (f.injective he),
          hBmap f hf hb⟩,
        fun h => hvL ((hLmap f hf v _).mp h)⟩
      rw [hM (f v) hfv] at hmem
      exact (mem_singleton.mp hmem).symm
    let Q : SimpleGraph B := {
      Adj b c := ∃ v ∈ F b.val, ∃ w ∈ F c.val, G.Adj v w
      symm := ⟨by
        rintro b c ⟨v, hv, w, hw, hadj⟩
        exact ⟨w, hw, v, hv, hadj.symm⟩⟩
      loopless := ⟨by
        rintro b ⟨v, hv, w, hw, hadj⟩
        obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
        obtain ⟨hwA, hwb⟩ := mem_filter.mp hw
        have hcL : label w ∈ L v :=
          mem_image_of_mem label ((mem_bipartiteAbove G.Adj).mpr ⟨hwA, hadj⟩)
        exact (mem_erase.mp (hLsubset v hvA hcL)).1 (hwb.trans hvb.symm)⟩
    }
    have hBiff (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) (b : V) :
        f b ∈ B ↔ b ∈ B := by
      refine ⟨fun hb => ?_, hBmap f hf⟩
      have hinv (v : V) : f.symm v ∈ A ↔ v ∈ A := by
        simpa only [RelIso.apply_symm_apply] using (hf (f.symm v)).symm
      simpa only [RelIso.symm_apply_apply] using hBmap f.symm hinv hb
    let quotientIso (f : G ≃g G) (hf : ∀ v, f v ∈ A ↔ v ∈ A) : Q ≃g Q := {
      toEquiv := Perm.subtypePerm f.toEquiv (hBiff f hf)
      map_rel_iff' := by
        intro b c
        change (∃ v ∈ F (f b.val), ∃ w ∈ F (f c.val), G.Adj v w) ↔
          ∃ v ∈ F b.val, ∃ w ∈ F c.val, G.Adj v w
        constructor
        · rintro ⟨v, hv, w, hw, hvw⟩
          obtain ⟨v', rfl⟩ := f.surjective v
          obtain ⟨w', rfl⟩ := f.surjective w
          exact ⟨v', (hFmap f hf _ _).mp hv, w', (hFmap f hf _ _).mp hw,
            f.map_adj_iff.mp hvw⟩
        · rintro ⟨v, hv, w, hw, hvw⟩
          exact ⟨f v, (hFmap f hf _ _).mpr hv, f w, (hFmap f hf _ _).mpr hw,
            f.map_adj_iff.mpr hvw⟩
    }
    have hArcOnLabels (b c b' c' : B) (hbc : Q.Adj b c) (hbc' : Q.Adj b' c') :
        ∃ f : G ≃g G, f b.val = b'.val ∧ f c.val = c'.val ∧ ∀ v, f v ∈ A ↔ v ∈ A := by
      obtain ⟨v, hv, w, hw, hvw⟩ := hbc
      obtain ⟨v', hv', w', hw', hvw'⟩ := hbc'
      obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
      obtain ⟨hwA, hwc⟩ := mem_filter.mp hw
      obtain ⟨hv'A, hv'b⟩ := mem_filter.mp hv'
      obtain ⟨hw'A, hw'c⟩ := mem_filter.mp hw'
      obtain ⟨f, hfv, hfw, hf⟩ := hArc hvA hwA hv'A hw'A hvw hvw'
      refine ⟨f, ?_, ?_, hf⟩
      · rw [← hvb, ← hlabelMap f hvA ((hf v).mpr hvA), hfv, hv'b]
      · rw [← hwc, ← hlabelMap f hwA ((hf w).mpr hwA), hfw, hw'c]
    have hMinDegree (b : B) : 3 ≤ Q.degree b := by
      obtain ⟨v, hv⟩ := hSurj b.val b.property
      have hvA := (mem_filter.mp hv).1
      rw [← hLcard v hvA, ← card_neighborFinset_eq_degree,
        ← card_map (Function.Embedding.subtype (· ∈ B))]
      apply card_le_card
      intro c hc
      have hcB := (mem_erase.mp (hLsubset v hvA hc)).2
      obtain ⟨w, hw, hwc⟩ := mem_image.mp hc
      obtain ⟨hwA, hvw⟩ := (mem_bipartiteAbove G.Adj).mp hw
      exact mem_map.mpr ⟨⟨c, hcB⟩, (Q.mem_neighborFinset b ⟨c, hcB⟩).mpr
        ⟨v, hv, w, mem_filter.mpr ⟨hwA, hwc⟩, hvw⟩, rfl⟩
    have hNeighbor (b : B) : ∃ c : B, Q.Adj b c := by
      have hpos : 0 < (Q.neighborFinset b).card := by
        rw [card_neighborFinset_eq_degree]
        exact lt_of_lt_of_le (by decide) (hMinDegree b)
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      exact ⟨c, (Q.mem_neighborFinset b c).mp hc⟩
    let b₀ : B := ⟨label x, hlabelB hx⟩
    have hRegular (b : B) : Q.degree b = Q.degree b₀ := by
      obtain ⟨c, hc⟩ := hNeighbor b
      obtain ⟨c₀, hc₀⟩ := hNeighbor b₀
      obtain ⟨f, hfb, _, hf⟩ := hArcOnLabels b c b₀ c₀ hc hc₀
      have hfQ : quotientIso f hf b = b₀ := Subtype.ext hfb
      calc
        Q.degree b = Q.degree (quotientIso f hf b) := ((quotientIso f hf).degree_eq b).symm
        _ = Q.degree b₀ := congrArg (fun v : B => Q.degree v) hfQ
    have hTypeCard : Fintype.card B = 5 := (Fintype.card_coe B).trans hBcard
    have hQdegree (b : B) : Q.degree b = 4 := by
      have hsum := Q.sum_degrees_eq_twice_card_edges
      rw [sum_const_nat (fun b _ => hRegular b), card_univ, hTypeCard] at hsum
      have hlo := hMinDegree b₀
      have hhi := Q.degree_lt_card_verts b₀
      rw [hTypeCard] at hhi
      rw [hRegular b]
      omega
    have hQcomplete (b c : B) (hcb : c ≠ b) : Q.Adj b c := by
      have hUniversal := (Q.degree_eq_card_sub_one b).mp (by rw [hTypeCard, hQdegree])
      exact hUniversal hcb.symm
    have hLabelStab (b : V) (hb : b ∈ B) (c d : V)
        (hc : c ∈ B.erase b) (hd : d ∈ B.erase b) :
        ∃ f : G ≃g G, f b = b ∧ f c = d ∧ ∀ v, f v ∈ A ↔ v ∈ A := by
      obtain ⟨hcb, hcB⟩ := mem_erase.mp hc
      obtain ⟨hdb, hdB⟩ := mem_erase.mp hd
      exact hArcOnLabels ⟨b, hb⟩ ⟨c, hcB⟩ ⟨b, hb⟩ ⟨d, hdB⟩
        (hQcomplete _ _ (fun he => hcb (congrArg Subtype.val he)))
        (hQcomplete _ _ (fun he => hdb (congrArg Subtype.val he)))
    have hFmem (b : V) {v : V} (hv : v ∈ F b) : missing v ∈ B.erase b := by
      obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
      simpa only [hvb] using (hmissing v hvA).1
    have hImage (b : V) (hb : b ∈ B) : (F b).image missing = B.erase b := by
      apply Subset.antisymm
      · intro c hc
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
        exact hFmem b hv
      · intro c hc
        obtain ⟨v, hv⟩ := hSurj b hb
        obtain ⟨f, hfb, hfc, hf⟩ := hLabelStab b hb (missing v) c (hFmem b hv) hc
        refine mem_image.mpr ⟨f v, ?_, ?_⟩
        · rw [← hfb]
          exact (hFmap f hf _ _).mpr hv
        · rw [hMissingMap f hf (mem_filter.mp hv).1, hfc]
    have hClass (b : V) (hb : b ∈ B) (c : V) (hc : c ∈ B.erase b) :
        ((F b).filter fun w => missing w = c).card = t / 4 := by
      have hcImg : c ∈ (F b).image missing := by rwa [hImage b hb]
      obtain ⟨v, hv, hvc⟩ := mem_image.mp hcImg
      have hcount := card_eq_card_image_mul_of_trans (F b) missing hv (by
        intro w hw
        obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
        obtain ⟨hwA, hwb⟩ := mem_filter.mp hw
        obtain ⟨v', hv'⟩ := card_pos.mp ((hdegree v hvA).symm ▸ (show 0 < 3 * q by omega))
        obtain ⟨w', hw'⟩ := card_pos.mp ((hdegree w hwA).symm ▸ (show 0 < 3 * q by omega))
        obtain ⟨hv'A, hvv'⟩ := (mem_bipartiteAbove G.Adj).mp hv'
        obtain ⟨hw'A, hww'⟩ := (mem_bipartiteAbove G.Adj).mp hw'
        obtain ⟨f, hfv, _, hf⟩ := hArc hvA hv'A hwA hw'A hvv' hww'
        have hfb := hlabelMap f hvA ((hf v).mpr hvA)
        rw [hfv, hwb, hvb] at hfb
        refine ⟨f.toEquiv, hfv, ?_, fun z hz => hMissingMap f hf (mem_filter.mp hz).1⟩
        intro z
        change f z ∈ F b ↔ z ∈ F b
        simpa only [← hfb] using hFmap f hf b z)
      rw [hF b hb, hImage b hb, card_erase_of_mem hb, hBcard, hvc] at hcount
      omega
    obtain ⟨b, hbL⟩ := (hFibers x hx).1
    let a := label x
    let c := missing x
    obtain ⟨hba, hbB⟩ := mem_erase.mp (hLsubset x hx hbL)
    have haB : a ∈ B := hlabelB hx
    have hca : c ≠ a := (mem_erase.mp (hmissing x hx).1).1
    have hcB : c ∈ B := (mem_erase.mp (hmissing x hx).1).2
    have hcb : c ≠ b := by
      intro he
      exact (hmissing x hx).2 (show c ∈ L x by rwa [he])
    let S := (N x).filter fun y => label y = b
    have hS : S.card = q := (hParts x hx b hbL).2
    have hProps {y : V} (hy : y ∈ S) :
        y ∈ F b ∧ G.Adj x y ∧ missing y ∈ (B.erase b).erase a := by
      obtain ⟨hyN, hyb⟩ := mem_filter.mp hy
      obtain ⟨hyA, hxy⟩ := (mem_bipartiteAbove G.Adj).mp hyN
      have hyF : y ∈ F b := mem_filter.mpr ⟨hyA, hyb⟩
      refine ⟨hyF, hxy, mem_erase.mpr ⟨?_, hFmem b hyF⟩⟩
      intro he
      exact (hmissing y hyA).2 (mem_image.mpr
        ⟨x, (mem_bipartiteAbove G.Adj).mpr ⟨hx, hxy.symm⟩, he.symm⟩)
    have hUnequal : ∃ y ∈ S, missing y ≠ c := by
      by_contra! he
      have hle := card_le_card (show S ⊆ (F b).filter (fun y => missing y = c) from
        fun y hy => mem_filter.mpr ⟨(hProps hy).1, he y hy⟩)
      rw [hS, hClass b hbB c (mem_erase.mpr ⟨hcb, hcB⟩)] at hle
      omega
    have hEqual : ∃ y ∈ S, missing y = c := by
      by_contra! he
      have himg : S.image missing ⊆ ((B.erase b).erase a).erase c := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact mem_erase.mpr ⟨he y hy, (hProps hy).2.2⟩
      have hImgLe := card_le_card himg
      rw [card_erase_of_mem (mem_erase.mpr ⟨hca, mem_erase.mpr ⟨hcb, hcB⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨hba.symm, haB⟩), card_erase_of_mem hbB, hBcard] at hImgLe
      have hbound (z : V) (hz : z ∈ S.image missing) :
          (S.filter fun y => missing y = z).card ≤ t / 4 := by
        rw [← hClass b hbB z (mem_erase.mp (mem_erase.mp (himg hz)).2).2]
        exact card_le_card fun y hy => mem_filter.mpr
          ⟨(hProps (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩
      have hle := sum_le_sum hbound
      rw [← card_eq_sum_card_image missing S, sum_const_nat (fun _ _ => rfl), hS] at hle
      have hle' := hle.trans (Nat.mul_le_mul_right (t / 4) (show (S.image missing).card ≤ 2 by
        simpa using hImgLe))
      omega
    obtain ⟨y, hy, hye⟩ := hEqual
    obtain ⟨z, hz, hze⟩ := hUnequal
    have hyA := (mem_filter.mp (hProps hy).1).1
    have hzA := (mem_filter.mp (hProps hz).1).1
    obtain ⟨f, hfx, hfy, hf⟩ := hArc hx hyA hx hzA (hProps hy).2.1 (hProps hz).2.1
    have hxmap := hMissingMap f hf hx
    have hymap := hMissingMap f hf hyA
    rw [hfx] at hxmap
    rw [hfy, hye] at hymap
    exact hze (hymap.trans hxmap.symm)
  have hBcard : B.card = 4 := by
    have := card_le_card (hLsubset x hx)
    rw [hLcard x hx, card_erase_of_mem (hlabelB hx)] at this
    change B.card ≤ 5 at hsmall
    by_contra hne
    exact hFive (by omega)
  have hcomplete (v : V) (hv : v ∈ A) : L v = B.erase (label v) :=
    eq_of_subset_of_card_le (hLsubset v hv) (by
      rw [hLcard v hv, card_erase_of_mem (hlabelB hv), hBcard])
  have hdeg (b c : V) (hc : c ∈ B) (hcb : c ≠ b) (v : V) (hv : v ∈ F b) :
      ((F c).bipartiteAbove G.Adj v).card = q := by
    obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
    have hcL : c ∈ L v := hcomplete v hvA ▸ mem_erase.mpr ⟨hvb ▸ hcb, hc⟩
    have he : (F c).bipartiteAbove G.Adj v = (N v).filter (fun z => label z = c) := by
      ext z
      simp only [F, N, mem_bipartiteAbove, mem_filter]
      exact ⟨fun ⟨⟨ha, hl⟩, hz⟩ => ⟨⟨ha, hz⟩, hl⟩, fun ⟨⟨ha, hz⟩, hl⟩ => ⟨⟨ha, hl⟩, hz⟩⟩
    rw [he, (hParts v hvA c hcL).2]
  obtain ⟨c, hc⟩ := card_pos.mp ((hLcard x hx).symm ▸ (by decide : 0 < 3))
  let b := label x
  have hbB := hlabelB hx
  obtain ⟨hcb, hcB⟩ := mem_erase.mp (hLsubset x hx hc)
  refine (fun hdata => ?_) (relation_of_fiber_arc_trans (G := G) (show 0 < q by omega)
    (F b) (F c) (hdeg b c hcB hcb) ?_ ?_)
  · obtain ⟨hl, hr, H, hpres, htrans, hlocal⟩ := hdata
    exact prime_power_two_fiber_obstruction hp hp3 he htEq (by simpa using hF b hbB)
      (by simpa using hF c hcB) (fun (v : F b) (w : F c) => G.Adj v.val w.val)
      hl hr H hpres htrans hlocal
  · intro y hy
    rw [show (F b).bipartiteBelow G.Adj y = (F b).bipartiteAbove G.Adj y by
      ext v
      simp only [mem_bipartiteBelow, mem_bipartiteAbove, adj_comm]]
    exact hdeg c b hbB hcb.symm y hy
  · intro v hv w hw v' hv' w' hw' hadj hadj'
    obtain ⟨hvA, hvb⟩ := mem_filter.mp hv
    obtain ⟨hwA, hwc⟩ := mem_filter.mp hw
    obtain ⟨hv'A, hv'b⟩ := mem_filter.mp hv'
    obtain ⟨hw'A, hw'c⟩ := mem_filter.mp hw'
    obtain ⟨f, hfv, hfw, hf⟩ := hArc hvA hwA hv'A hw'A hadj hadj'
    have hfb := hlabelMap f hvA ((hf v).mpr hvA)
    have hfc := hlabelMap f hwA ((hf w).mpr hwA)
    rw [hfv, hv'b, hvb] at hfb
    rw [hfw, hw'c, hwc] at hfc
    exact ⟨f, hfv, hfw, fun z => by simpa only [← hfb] using hFmap f hf b z,
      fun z => by simpa only [← hfc] using hFmap f hf c z⟩

/-- At degree `3 * p ^ e + 1` for a prime `p ≥ 3` and `e ≥ 2`, every finite
connected shape (L) graph has vertex connectivity at least six. -/
theorem six_le_vertexConnectivity_of_three_mul_prime_power_add_one {p e : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (he : 2 ≤ e)
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3 * p ^ e + 1) (hL : ShapeL G U) :
    6 ≤ vertexConnectivity G := by
  have hqlo : 9 ≤ p ^ e := calc
    9 = 3 ^ (2 : ℕ) := rfl
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 _
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  exact six_le_vertexConnectivity_of_single_label_obstruction (by omega) hconn hreg hL
    (fun _ hA hsub hb => prime_power_atom_small_boundary_obstruction hL hA hsub hb hp hp3 he)

/-- For each odd prime `p` and `e ≥ 2`, a finite connected graph of shape (L)
of degree `3 * p ^ e + 1` attains vertex connectivity six. -/
theorem exists_three_mul_prime_power_add_one_shapeL {p e : ℕ}
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (he : 2 ≤ e) :
    ∃ (G : SimpleGraph ((ULift.{u} (Fin 2) × Fin 3 × Fin ((3 * p ^ e + 1) / 2)) ⊕ (Fin 3 × Fin 2)))
      (U : Finset ((ULift.{u} (Fin 2) × Fin 3 × Fin ((3 * p ^ e + 1) / 2)) ⊕ (Fin 3 × Fin 2)))
      (adj : DecidableRel G.Adj),
      letI := adj
      ShapeL G U ∧ G.Connected ∧ (∀ v, G.degree v = 3 * p ^ e + 1) ∧ vertexConnectivity G = 6 := by
  have hqlo : 9 ≤ p ^ e := calc
    9 = 3 ^ (2 : ℕ) := rfl
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 _
    _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  obtain ⟨q, hq⟩ : Odd (p ^ e) := (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨G, U, adj, hshape, hconn, hregular, hcut⟩ :=
    exists_product_shapeL.{u} (s := (3 * p ^ e + 1) / 2) (by omega)
  let _ := adj
  have hd : 2 * ((3 * p ^ e + 1) / 2) = 3 * p ^ e + 1 := by omega
  have hreg : ∀ v, G.degree v = 3 * p ^ e + 1 := fun v => (hregular v).trans hd
  exact ⟨G, U, adj, hshape, hconn, hreg,
    le_antisymm hcut
      (six_le_vertexConnectivity_of_three_mul_prime_power_add_one hp hp3 he hconn hreg hshape)⟩

end D5.S3.Combinatorics.Graph.VertexConnectivity
