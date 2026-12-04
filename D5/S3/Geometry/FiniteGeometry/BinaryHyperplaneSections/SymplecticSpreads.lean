/- GID: D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SymplecticSpreads
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Totally isotropic spreads of a binary symplectic four-space meet. -/

import D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections.FocalForms

/-!
# Totally isotropic spreads of a binary symplectic four-space meet
-/

section
open LinearMap (BilinForm)
open Submodule

namespace Kurz42

private abbrev VectorFour := (Binary × Binary) × (Binary × Binary)

private def pairingFour (x y : VectorFour) : Binary :=
  x.1.1 * y.1.2 + x.1.2 * y.1.1 + (x.2.1 * y.2.2 + x.2.2 * y.2.1)

private def quadraticFour (x : VectorFour) : Binary := x.1.1 * x.1.2 + x.2.1 * x.2.2

private theorem quadraticFour_add (x y : VectorFour) :
    quadraticFour (x + y) = quadraticFour x + quadraticFour y + pairingFour x y := by
  rcases x with ⟨⟨a,b⟩,c,d⟩
  rcases y with ⟨⟨e,f⟩,g,h⟩
  change (a + e) * (b + f) + (c + g) * (d + h) = _
  unfold quadraticFour pairingFour
  ring

private theorem exists_symplectic_coordinates_four {W : Type u} [AddCommGroup W] [Module Binary W]
    [FiniteDimensional Binary W] (hW : Module.finrank Binary W = 4)
    (b : BilinForm Binary W) (ha : b.IsAlt) (hnd : b.Nondegenerate) :
    ∃ e : W ≃ₗ[Binary] VectorFour, ∀ x y, b x y = pairingFour (e x) (e y) := by
  classical
  have hex {U : Type u} [AddCommGroup U] [Module Binary U] [FiniteDimensional Binary U]
      (hU : Module.finrank Binary U ≠ 0) (c : BilinForm Binary U) (h : c.Nondegenerate) :
      ∃ x y, c x y ≠ 0 := by
    by_contra! hh
    have : Subsingleton U := ⟨fun x y => (h.1 x (hh x)).trans (h.1 y (hh y)).symm⟩
    exact hU Module.finrank_zero_of_subsingleton
  obtain ⟨x, y, hxy⟩ := hex (U := W) (by omega) b hnd
  let P := span Binary ({x, y} : Set W)
  let S := b.orthogonal P
  obtain ⟨hpDim, hpn⟩ := two_plane_of_pairing ha hxy
  have hp : IsCompl P S := b.isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl hpn
  have hsDim : dim S = 2 := by
    have hh := Submodule.finrank_add_eq_of_isCompl hp
    change dim P + dim S = Module.finrank Binary W at hh
    change dim P = 2 at hpDim
    omega
  have hsn := nondegenerate_restrict_orthogonal_of_isCompl b ha hnd hp
  obtain ⟨u, v, huv⟩ := hex (U := S) (show dim S ≠ 0 by omega) (b.restrict S) hsn
  obtain ⟨hqDim, _⟩ := two_plane_of_pairing (b := b.restrict S) (fun x => ha x) huv
  have hq : span Binary ({u, v} : Set S) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hqDim.trans hsDim.symm)
  have hspan (w : W) : ∃ α β γ δ : Binary,
      w = α • x + β • y + (γ • (u : W) + δ • (v : W)) := by
    have hw : w ∈ P ⊔ S := hp.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨p, hpm, q, hqm, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨α, β, rfl⟩ := mem_span_pair.mp hpm
    have hqs : (⟨q, hqm⟩ : S) ∈ span Binary ({u, v} : Set S) :=
      hq.symm ▸ Submodule.mem_top
    obtain ⟨γ, δ, he⟩ := mem_span_pair.mp hqs
    exact ⟨α, β, γ, δ, congrArg (fun t : S => α • x + β • y + (t : W)) he.symm⟩
  have hxP : x ∈ P := subset_span (by simp)
  have hyP : y ∈ P := subset_span (by simp)
  have hXY := (bin_zero_or_one _).resolve_left hxy
  have hYX := (alt_flip_eq b ha y x).trans hXY
  have hUV : b u v = 1 := (bin_zero_or_one _).resolve_left huv
  have hVU : b v u = 1 := (alt_flip_eq b ha v u).trans hUV
  have hXU : b x u = 0 := u.property x hxP
  have hYU : b y u = 0 := u.property y hyP
  have hXV : b x v = 0 := v.property x hxP
  have hYV : b y v = 0 := v.property y hyP
  have hUX : b u x = 0 := ha.eq_iff.mp hXU
  have hUY : b u y = 0 := ha.eq_iff.mp hYU
  have hVX : b v x = 0 := ha.eq_iff.mp hXV
  have hVY : b v y = 0 := ha.eq_iff.mp hYV
  let f : W →ₗ[Binary] VectorFour := ((b y).prod (b x)).prod ((b v).prod (b u))
  have hf (α β γ δ : Binary) :
      f (α • x + β • y + (γ • (u : W) + δ • (v : W))) = ((α, β), (γ, δ)) := by
    simp [f, LinearMap.prod_apply, map_add, map_smul, ha.self_eq_zero,
      hXY, hYX, hUV, hVU, hXU, hYU, hXV, hYV, hUX, hUY, hVX, hVY]
  have hfi : Function.Injective f := by
    intro a d he
    obtain ⟨α, β, γ, δ, rfl⟩ := hspan a
    obtain ⟨α', β', γ', δ', rfl⟩ := hspan d
    rw [hf, hf] at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
    rfl
  have hfs : Function.Surjective f := by
    rintro ⟨⟨α,β⟩,γ,δ⟩
    exact ⟨_, hf α β γ δ⟩
  let e := LinearEquiv.ofBijective f ⟨hfi, hfs⟩
  refine ⟨e, ?_⟩
  intro w z
  obtain ⟨α, β, γ, δ, rfl⟩ := hspan z
  change _ = pairingFour (f w) (f _)
  rw [hf]
  simp [pairingFour, f, LinearMap.prod_apply, map_add, map_smul, smul_eq_mul,
    ← alt_flip_eq b ha x w, ← alt_flip_eq b ha y w,
    ← alt_flip_eq b ha (u : W) w, ← alt_flip_eq b ha (v : W) w]
  ring

end Kurz42
end

section
open scoped BigOperators
open LinearMap (BilinForm)

namespace Kurz42

variable {W : Type*} [AddCommGroup W] [DecidableEq W]

/-- A spread partitions all nonzero vectors into binary lines. -/
def BinarySpread (S : Finset (Finset W)) : Prop :=
  (∀ l ∈ S, IsLine l) ∧
  (S : Set (Finset W)).PairwiseDisjoint id ∧
  ∀ x : W, x ∈ S.biUnion id ↔ x ≠ 0

/-- Isotropy tests the vanishing of the given pairing on every pair of points. -/
def IsotropicLine (pairing : W → W → Binary) (l : Finset W) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, pairing x y = 0

end Kurz42

namespace Kurz42

private abbrev Axis := Binary × Binary
private def axisPoints : Finset Axis := Finset.univ.erase 0

private theorem axis_card : axisPoints.card = 3 := by
  simp [axisPoints, Fintype.card_prod, ZMod.card]

private theorem axis_mem (x : Axis) : x ∈ axisPoints ↔ x ≠ 0 := by
  simp [axisPoints]

private theorem axis_third {x y : Axis} (hne : x ≠ y) : ∃ z ∈ axisPoints, z ≠ x ∧ z ≠ y := by
  by_contra! h
  have hs : axisPoints ⊆ {x, y} := by
    intro z hz
    by_cases he : z = x
    · simp [he]
    · simp [h z hz he]
  have hc := Finset.card_le_card hs
  rw [axis_card] at hc
  simp [Finset.card_insert_of_notMem, hne] at hc

private def axisPair (a b : Axis) : Binary := a.1 * b.2 + a.2 * b.1

private theorem axis_pair_zero {a b : Axis} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : axisPair a b = 0) : a = b := by
  rcases a with ⟨a, c⟩
  rcases b with ⟨b, d⟩
  rcases bin_zero_or_one a with rfl | rfl <;>
  rcases bin_zero_or_one b with rfl | rfl <;>
  simp only [axisPair, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at h
  · have hc := (bin_zero_or_one c).resolve_left (fun hc => ha (by simp [hc]))
    have hd := (bin_zero_or_one d).resolve_left (fun hd => hb (by simp [hd]))
    rw [hc, hd]
  · exact (ha (by simp [h])).elim
  · exact (hb (by simp [h])).elim
  · have hc : d = c := by
      calc
        d = (d + c) + c := by rw [add_assoc, binary_add_self, add_zero]
        _ = c := by rw [h, zero_add]
    rw [hc]

private theorem spread_line (S : Finset (Finset VectorFour)) (hS : BinarySpread S)
    (x : VectorFour) (hx : x ≠ 0) : ∃ L ∈ S, x ∈ L :=
  Finset.mem_biUnion.mp ((hS.2.2 x).mpr hx)

private theorem spread_line_eq {S : Finset (Finset VectorFour)} (hS : BinarySpread S)
    {L M : Finset VectorFour} (hL : L ∈ S) (hM : M ∈ S) {p : VectorFour}
    (hpL : p ∈ L) (hpM : p ∈ M) : L = M := by
  by_contra h
  exact Finset.disjoint_left.mp (hS.2.1 hL hM h) hpL hpM

private def grid (x y : Axis) : Finset VectorFour := {(x, 0), (0, y), (x, y)}

private theorem grid_left {L : Finset VectorFour} (hL : IsLine L)
    (hi : IsotropicLine pairingFour L) {x : Axis} (hx : x ≠ 0) (hm : (x, 0) ∈ L) :
    ∃ y ≠ 0, L = grid x y := by
  obtain ⟨⟨u,v⟩, huv, hne⟩ := hL.exists_ne (x, 0)
  have hp : axisPair x u = 0 := by
    simpa [axisPair, pairingFour] using hi _ hm _ huv
  by_cases hu : u = 0
  · subst u
    have hv : v ≠ 0 := fun h => hL.zero_not_mem (by change ((0, 0) : VectorFour) ∈ L; simpa [h] using huv)
    refine ⟨v, hv, ?_⟩
    simpa [grid] using hL.eq_triple hm huv hne.symm
  · have he := axis_pair_zero hx hu hp
    subst u
    have hv : v ≠ 0 := fun h => hne (by simp [h])
    have hvL : (0, v) ∈ L := by
      simpa [binary_add_self] using hL.add_mem hm huv hne.symm
    refine ⟨v, hv, ?_⟩
    simpa [grid] using hL.eq_triple hm hvL (fun h => hx (congrArg Prod.fst h))

private theorem grid_right {L : Finset VectorFour} (hL : IsLine L)
    (hi : IsotropicLine pairingFour L) {y : Axis} (hy : y ≠ 0) (hm : (0, y) ∈ L) :
    ∃ x ≠ 0, L = grid x y := by
  obtain ⟨⟨u,v⟩, huv, hne⟩ := hL.exists_ne (0, y)
  have hp : axisPair y v = 0 := by
    simpa [axisPair, pairingFour] using hi _ hm _ huv
  by_cases hv : v = 0
  · subst v
    have hu : u ≠ 0 := fun h => hL.zero_not_mem (by change ((0, 0) : VectorFour) ∈ L; simpa [h] using huv)
    refine ⟨u, hu, ?_⟩
    simpa [grid] using hL.eq_triple huv hm hne
  · have he := axis_pair_zero hy hv hp
    subst v
    have hu : u ≠ 0 := fun h => hne (by simp [h])
    have huL : (u, 0) ∈ L := by
      simpa [binary_add_self] using hL.add_mem hm huv hne.symm
    refine ⟨u, hu, ?_⟩
    simpa [grid] using hL.eq_triple huL hm (fun h => hu (congrArg Prod.fst h))

private theorem grid_mem_iff {x y u v : Axis} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x, y) ∈ grid u v ↔ x = u ∧ y = v := by
  simp [grid, hx, hy]

private theorem spread_grid (S : Finset (Finset VectorFour)) (hS : BinarySpread S)
    (hi : ∀ L ∈ S, IsotropicLine pairingFour L) :
    ∃ f : (↥axisPoints) ≃ (↥axisPoints), ∀ x, grid x.val (f x).val ∈ S := by
  classical
  have hf (x : axisPoints) : ∃ y : axisPoints, grid x.val y.val ∈ S := by
    have hx := (axis_mem _).mp x.property
    obtain ⟨L, hL, hxL⟩ := spread_line S hS (x.val, 0) (fun h => hx (congrArg Prod.fst h))
    obtain ⟨y, hy, rfl⟩ := grid_left (hS.1 L hL) (hi L hL) hx hxL
    exact ⟨⟨y, (axis_mem _).mpr hy⟩, hL⟩
  choose f hf using hf
  have hinj : Function.Injective f := by
    intro x z he
    have h := spread_line_eq hS (hf x) (hf z) (p := (0, (f x).val))
      (by simp [grid]) (by simp [grid, he])
    have hxz : (x.val, (f x).val) ∈ grid z.val (f z).val := h ▸ (by simp [grid])
    exact Subtype.ext ((grid_mem_iff ((axis_mem _).mp x.property)
      ((axis_mem _).mp (f x).property)).mp hxz).1
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩, hf⟩

private theorem mixed_diagonal {S : Finset (Finset VectorFour)}
    (hS : BinarySpread S) (hi : ∀ L ∈ S, IsotropicLine pairingFour L)
    {f : (↥axisPoints) ≃ (↥axisPoints)} (hf : ∀ x, grid x.val (f x).val ∈ S)
    {L : Finset VectorFour} (hL : L ∈ S) {x y : axisPoints}
    (hm : (x.val, y.val) ∈ L) (hne : y ≠ f x) :
    ∀ p ∈ L, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  have hx := (axis_mem _).mp x.property
  have hy := (axis_mem _).mp y.property
  have hnfg {u v : Axis} (hfg : L = grid u v) (hu : u ≠ 0) (hv : v ≠ 0) : False := by
    obtain ⟨rfl, rfl⟩ := (grid_mem_iff hx hy).mp (hfg ▸ hm)
    apply hne
    have he := spread_line_eq hS (hfg ▸ hL) (hf x) (p := (x.val, 0))
      (by simp [grid]) (by simp [grid])
    have hxy : (x.val, y.val) ∈ grid x.val (f x).val := by rw [← he]; simp [grid]
    exact Subtype.ext ((grid_mem_iff hu hv).mp hxy).2
  rintro ⟨u, v⟩ hp
  constructor
  · intro hu
    change u = 0 at hu
    subst u
    have hv : v ≠ 0 := fun h => (hS.1 L hL).zero_not_mem (by
      change ((0, 0) : VectorFour) ∈ L
      simpa [h] using hp)
    obtain ⟨w, hw, he⟩ := grid_right (hS.1 L hL) (hi L hL) hv hp
    exact hnfg he hw hv
  · intro hv
    change v = 0 at hv
    subst v
    have hu : u ≠ 0 := fun h => (hS.1 L hL).zero_not_mem (by
      change ((0, 0) : VectorFour) ∈ L
      simpa [h] using hp)
    obtain ⟨w, hw, he⟩ := grid_left (hS.1 L hL) (hi L hL) hu hp
    exact hnfg he hu hw

private theorem diagonal_graph {L : Finset VectorFour}
    (hL : IsLine L) (hd : ∀ p ∈ L, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∃ f : (↥axisPoints) ≃ (↥axisPoints), ∀ x, (x.val, (f x).val) ∈ L := by
  classical
  have hinj1 : Set.InjOn Prod.fst (L : Set VectorFour) := by
    intro a ha b hb he
    by_contra hn
    have hh := (hd _ (hL.add_mem ha hb hn)).1
    exact hh (by change a.1 + b.1 = 0; rw [he, binary_add_self])
  have hinj2 : Set.InjOn Prod.snd (L : Set VectorFour) := by
    intro a ha b hb he
    by_contra hn
    have hh := (hd _ (hL.add_mem ha hb hn)).2
    exact hh (by change a.2 + b.2 = 0; rw [he, binary_add_self])
  have hproj : L.image Prod.fst = axisPoints := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (axis_mem _).mpr (hd p hp).1
    · rw [Finset.card_image_of_injOn hinj1, hL.card, axis_card]
  have hf (x : axisPoints) : ∃ y : axisPoints, (x.val, y.val) ∈ L := by
    have hx : x.val ∈ L.image Prod.fst := hproj.symm ▸ x.property
    obtain ⟨⟨u,v⟩, hp, he⟩ := Finset.mem_image.mp hx
    refine ⟨⟨v, (axis_mem _).mpr (hd _ hp).2⟩, ?_⟩
    exact he ▸ hp
  choose f hf using hf
  have hi : Function.Injective f := by
    intro x z he
    exact Subtype.ext (congrArg Prod.fst
      (hinj2 (hf x) (hf z) (congrArg Subtype.val he)))
  exact ⟨Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, hf⟩

private theorem derangement_unique {A : Type*} [Fintype A] (hcard : Fintype.card A = 3)
    (f g : Equiv.Perm A) (hf : ∀ x, f x ≠ x) (hg : ∀ x, g x ≠ x)
    {x : A} (he : f x = g x) : f = g := by
  classical
  let y := f x
  let z := f y
  have hyx : y ≠ x := hf x
  have hzy : z ≠ y := hf y
  have hzx : z ≠ x := by
    intro hz
    have h : (Finset.univ : Finset A) ⊆ {x, y} := by
      by_contra h
      obtain ⟨w, _, hw⟩ := Finset.not_subset.mp h
      have hwx : w ≠ x := fun he' => hw (by simp [he'])
      have hwy : w ≠ y := fun he' => hw (by simp [he'])
      have hthree : (Finset.univ : Finset A) = {x, y, w} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ, hcard]
        simp [Finset.card_insert_of_notMem, hyx.symm, hwx.symm, hwy.symm]
      have hwf : f w ∈ ({x, y, w} : Finset A) := hthree ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
      rcases hwf with hwf | hwf | hwf
      · exact hwy (f.injective (hwf.trans hz.symm))
      · exact hwx (f.injective hwf)
      · exact hf w hwf
    have hc := Finset.card_le_card h
    rw [Finset.card_univ, hcard] at hc
    simp [Finset.card_insert_of_notMem, hyx.symm] at hc
  have hthree : (Finset.univ : Finset A) = {x, y, z} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard]
    simp [Finset.card_insert_of_notMem, hyx.symm, hzx.symm, hzy.symm]
  have hgy : g y = z := by
    have hm : g y ∈ ({x, y, z} : Finset A) := hthree ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hh | hh | hh
    · have hgz : g z ∈ ({x, y, z} : Finset A) := hthree ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgz
      rcases hgz with hgz | hgz | hgz
      · exact (hzy (g.injective (hgz.trans hh.symm))).elim
      · exact (hzx (g.injective (hgz.trans he))).elim
      · exact (hg z hgz).elim
    · exact (hg y hh).elim
    · exact hh
  ext w
  have hm : w ∈ ({x, y, z} : Finset A) := hthree ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact he
  · exact hgy.symm
  · have hh (k : Equiv.Perm A) (hkx : k x = y) (hky : k y = z) : k z = x := by
      have hm : k z ∈ ({x, y, z} : Finset A) := hthree ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_right (fun h => h.elim (fun h => hzx (k.injective (h.trans hkx.symm)))
        (fun h => hzy (k.injective (h.trans hky.symm))))
    exact (hh f rfl rfl).trans (hh g he.symm hgy).symm

private theorem matching_unique
    (f g h : (↥axisPoints) ≃ (↥axisPoints))
    (hg : ∀ x, g x ≠ f x) (hh : ∀ x, h x ≠ f x) {x : axisPoints}
    (he : g x = h x) : g = h := by
  have hc : Fintype.card (↥axisPoints) = 3 := by rw [Fintype.card_coe, axis_card]
  have heq := derangement_unique hc (g.trans f.symm) (h.trans f.symm)
    (fun z hz => hg z (f.symm_apply_eq.mp hz)) (fun z hz => hh z (f.symm_apply_eq.mp hz))
    (congrArg f.symm he)
  apply Equiv.ext
  intro z
  apply f.symm.injective
  exact congrArg (fun k : Equiv.Perm (↥axisPoints) => k z) heq

private theorem graph_avoids_grid {S : Finset (Finset VectorFour)} (hS : BinarySpread S)
    {f g : (↥axisPoints) ≃ (↥axisPoints)} (hf : ∀ x, grid x.val (f x).val ∈ S)
    {L : Finset VectorFour} (hL : L ∈ S) (hd : ∀ p ∈ L, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hg : ∀ x, (x.val, (g x).val) ∈ L) : ∀ x, g x ≠ f x := by
  intro x he
  have hm : (x.val, (g x).val) ∈ grid x.val (f x).val := by simp [grid, he]
  have heq := spread_line_eq hS hL (hf x) (hg x) hm
  exact (hd (x.val, 0) (heq.symm ▸ (by simp [grid]))).2 rfl

private theorem structural_coordinate_spreads_meet
    {S T : Finset (Finset VectorFour)} (hS : BinarySpread S) (hT : BinarySpread T)
    (hiS : ∀ L ∈ S, IsotropicLine pairingFour L) (hiT : ∀ L ∈ T, IsotropicLine pairingFour L) :
    ¬ Disjoint S T := by
  classical
  intro hdis
  obtain ⟨f, hf⟩ := spread_grid S hS hiS
  obtain ⟨g, hg⟩ := spread_grid T hT hiT
  have hfg (x : axisPoints) : f x ≠ g x := by
    intro he
    exact Finset.disjoint_left.mp hdis (hf x) (he ▸ hg x)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < axisPoints.card by rw [axis_card]; decide)
  let x : axisPoints := ⟨a, ha⟩
  obtain ⟨b, hb, hbf, hbg⟩ := axis_third
    (fun he => hfg x (Subtype.ext he))
  let y : axisPoints := ⟨b, hb⟩
  have hnonzero : (x.val, y.val) ≠ (0 : VectorFour) :=
    fun h => (axis_mem _).mp ha (congrArg Prod.fst h)
  obtain ⟨L, hL, hxL⟩ := spread_line S hS _ hnonzero
  obtain ⟨M, hM, hxM⟩ := spread_line T hT _ hnonzero
  have hdL := mixed_diagonal hS hiS hf hL hxL (fun e => hbf (congrArg Subtype.val e))
  have hdM := mixed_diagonal hT hiT hg hM hxM (fun e => hbg (congrArg Subtype.val e))
  obtain ⟨p, hp⟩ := diagonal_graph (hS.1 L hL) hdL
  obtain ⟨q, hq⟩ := diagonal_graph (hT.1 M hM) hdM
  have at_x {N : Finset VectorFour} (hN : IsLine N)
      (hd : ∀ u ∈ N, u.1 ≠ 0 ∧ u.2 ≠ 0)
      {r : (↥axisPoints) ≃ (↥axisPoints)} (hr : ∀ z, (z.val, (r z).val) ∈ N)
      (hy : (x.val, y.val) ∈ N) : r x = y := by
    apply Subtype.ext
    by_contra h
    have hm := hN.add_mem (hr x) hy (fun he => h (congrArg Prod.snd he))
    exact (hd _ hm).1 (by change x.val + x.val = 0; exact binary_add_self _)
  have hpx := at_x (hS.1 L hL) hdL hp hxL
  have hqx := at_x (hT.1 M hM) hdM hq hxM
  have hpf := graph_avoids_grid hS hf hL hdL hp
  have hqg := graph_avoids_grid hT hg hM hdM hq
  have hpg (z : axisPoints) : p z ≠ g z := by
    intro he
    have heq := matching_unique f p g hpf (fun w => (hfg w).symm) he
    exact hbg (congrArg Subtype.val (hpx.symm.trans (congrArg (fun k => k x) heq)))
  have hpq := matching_unique g p q hpg hqg (hpx.trans hqx.symm)
  have hLsub : L ⊆ M := by
    intro z hz
    let w : axisPoints := ⟨z.1, (axis_mem _).mpr (hdL _ hz).1⟩
    have he : (w.val, (p w).val) = z := by
      by_contra h
      have hm := (hS.1 L hL).add_mem (hp w) hz h
      exact (hdL _ hm).1 (by change z.1 + z.1 = 0; exact binary_add_self _)
    rw [← he, hpq]
    exact hq w
  have he := Finset.eq_of_subset_of_card_le hLsub (by rw [(hS.1 L hL).card, (hT.1 M hM).card])
  exact Finset.disjoint_left.mp hdis hL (he.symm ▸ hM)

end Kurz42

namespace Kurz42

variable {W : Type*} [AddCommGroup W] [DecidableEq W]

private theorem transport_spread {T : Type*} [AddCommGroup T] [Module Binary W]
    [Module Binary T] [DecidableEq T] (e : W ≃ₗ[Binary] T) (S : Finset (Finset W))
    (hS : BinarySpread S) : BinarySpread (S.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) := by
  let emb := (Finset.mapEmbedding e.toEmbedding).toEmbedding
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hl
    obtain ⟨hcard, hzero, hadd⟩ := hS.1 m hm
    refine ⟨by simpa [emb] using hcard, ?_, ?_⟩
    · intro h
      obtain ⟨x, hx, he⟩ := Finset.mem_map.mp h
      have hz : x = 0 := e.injective (he.trans e.map_zero.symm)
      exact hzero (hz ▸ hx)
    · intro a b ha hb hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
      exact Finset.mem_map.mpr ⟨x + y, hadd hx hy (fun he => hne (congrArg e he)), e.map_add x y⟩
  · intro l hl m hm hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (show l ∈ S.map emb from hl)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (show m ∈ S.map emb from hm)
    exact (Finset.disjoint_map _).mpr (hS.2.1 ha hb (fun he => hne (congrArg emb he)))
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← e.map_zero, e.injective.ne_iff, ← hS.2.2 y]
    constructor
    · intro h
      obtain ⟨l, hl, hyl⟩ := Finset.mem_biUnion.mp h
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hl
      obtain ⟨z, hz, he⟩ := Finset.mem_map.mp hyl
      exact Finset.mem_biUnion.mpr ⟨m, hm, e.injective he ▸ hz⟩
    · intro h
      obtain ⟨m, hm, hym⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨emb m, Finset.mem_map.mpr ⟨m, hm, rfl⟩,
        Finset.mem_map.mpr ⟨y, hym, rfl⟩⟩

omit [DecidableEq W] in
private theorem transport_isotropic {T : Type*} [AddCommGroup T] [Module Binary W]
    [Module Binary T] [DecidableEq T] (e : W ≃ₗ[Binary] T)
    (b : W → W → Binary) (c : T → T → Binary)
    (he : ∀ x y, b x y = c (e x) (e y)) (S : Finset (Finset W))
    (hS : ∀ l ∈ S, IsotropicLine (fun x y => b x y) l) :
    ∀ l ∈ S.map (Finset.mapEmbedding e.toEmbedding).toEmbedding, IsotropicLine c l := by
  intro l hl x hx y hy
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hl
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  exact (he u v).symm.trans (hS m hm u hu v hv)

theorem symplectic_spreads_four_not_disjoint [Module Binary W] [FiniteDimensional Binary W]
    (hW : Module.finrank Binary W = 4) (b : BilinForm Binary W)
    (ha : b.IsAlt) (hnd : b.Nondegenerate)
    {A B : Finset (Finset W)} (hA : BinarySpread A) (hB : BinarySpread B)
    (hiA : ∀ l ∈ A, IsotropicLine (fun x y => b x y) l) (hiB : ∀ l ∈ B, IsotropicLine (fun x y => b x y) l) :
    ¬ Disjoint A B := by
  classical
  obtain ⟨e, he⟩ := exists_symplectic_coordinates_four hW b ha hnd
  intro hd
  exact structural_coordinate_spreads_meet (transport_spread e A hA) (transport_spread e B hB)
    (transport_isotropic e (fun x y => b x y) pairingFour he A hiA)
    (transport_isotropic e (fun x y => b x y) pairingFour he B hiB)
    ((Finset.disjoint_map _).mpr hd)

private theorem quadratic_four_sum :
    (∑ x ∈ (Finset.univ.erase (0 : VectorFour)), quadraticFour x) = 0 := by
  have h0 : quadraticFour (0 : VectorFour) = 0 := by simp [quadraticFour]
  have he := Finset.sum_erase_add (Finset.univ : Finset VectorFour) quadraticFour
    (Finset.mem_univ (0 : VectorFour))
  rw [h0, add_zero] at he
  rw [he]
  change (∑ x : VectorFour, (x.1.1 * x.1.2 + x.2.1 * x.2.2)) = 0
  rw [Finset.sum_add_distrib]
  have hcard : Fintype.card Axis = 4 := by simp [Fintype.card_prod, ZMod.card]
  have hleft : (∑ x : Axis × Axis, x.1.1 * x.1.2) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [hcard, nsmul_eq_mul, show (4 : Binary) = 0 by decide]
  have hright : (∑ x : Axis × Axis, x.2.1 * x.2.2) = 0 := by
    rw [Fintype.sum_prod_type_right]
    simp [hcard, nsmul_eq_mul, show (4 : Binary) = 0 by decide]
  rw [hleft, hright, add_zero]

theorem symplectic_spread_parity [Module Binary W] [FiniteDimensional Binary W]
    (hW : Module.finrank Binary W = 4) (b : BilinForm Binary W)
    (ha : b.IsAlt) (hnd : b.Nondegenerate)
    (S : Finset (Finset W)) (hS : BinarySpread S)
    (selected : Finset (Finset W))
    (hsel : ∀ l, l ∈ selected ↔ l ∈ S ∧ ¬ IsotropicLine (fun x y => b x y) l) :
    (selected.card : Binary) = 0 := by
  classical
  obtain ⟨e, he⟩ := exists_symplectic_coordinates_four hW b ha hnd
  let q (x : W) := quadraticFour (e x)
  have hpolar (x y : W) : q (x + y) = q x + q y + b x y := by
    change quadraticFour (e (x + y)) = _
    rw [e.map_add, quadraticFour_add, he]
  have hLines (l : Finset W) (hl : l ∈ S) :
      (∑ x ∈ l, q x) = if l ∈ selected then 1 else 0 := by
    by_cases h : l ∈ selected
    · have hbad : ∃ x ∈ l, ∃ y ∈ l, b x y ≠ 0 := by
        by_contra! hn
        exact ((hsel l).mp h).2 (fun x hx y hy => hn x hx y hy)
      obtain ⟨x, hx, y, hy, hxy⟩ := hbad
      have hne : x ≠ y := by
        intro hh
        subst y
        exact hxy (ha x)
      rw [ite_eq_left h, (hS.1 l hl).sum_refinement hpolar hx hy hne]
      exact (bin_zero_or_one _).resolve_left hxy
    · have hi : IsotropicLine (fun x y => b x y) l := by
        by_contra hh
        exact h ((hsel l).mpr ⟨hl, hh⟩)
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
        (show 1 < l.card by rw [(hS.1 l hl).card]; decide)
      rw [ite_eq_right h, (hS.1 l hl).sum_refinement hpolar hx hy hxy]
      exact hi x hx y hy
  have hcover : (S.biUnion id).map e.toEmbedding = Finset.univ.erase 0 := by
    ext z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [← e.map_zero]
    simp [hS.2.2]
  have hv : (∑ x ∈ S.biUnion id, q x) = 0 := by
    calc
      _ = ∑ z ∈ (S.biUnion id).map e.toEmbedding, quadraticFour z :=
        (Finset.sum_map _ _ _)
          |>.symm
      _ = 0 := by rw [hcover]; exact quadratic_four_sum
  have hsum := Finset.sum_biUnion (f := q) hS.2.1
  change (∑ x ∈ S.biUnion id, q x) = ∑ l ∈ S, ∑ x ∈ l, q x at hsum
  rw [Finset.sum_congr rfl hLines, ← Finset.sum_filter] at hsum
  have hf : S.filter (· ∈ selected) = selected := by
    ext l
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => ((hsel l).mp h).1
  rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, hv] at hsum
  exact hsum.symm
end Kurz42
end
