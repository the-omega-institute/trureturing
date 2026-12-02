/- GID: D5/S3/LinearAlgebra/PolishchukRyanCharTwo
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/PolishchukRyanCharTwo
   mirror-E: none(waiver:pure-structural-proof)
   anchors: [polishchukryan2026almostinvariant, zarhin2002hyperelliptic, mortimer1980modular]
   utility: none
   digest: A characteristic-two orbit forces an exact quadratic reverse distance. -/

import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.NormNum.Prime

/-!
# The characteristic-two one-sided subspace distance bound

SPDX-License-Identifier: Apache-2.0

Adapted from work by Alexander Polishchuk and Jack Ryan, KPLower/Coord.lean,
KPLower/Plane.lean and KPLower/Corollaries.lean, revision
70a80bc731c694bd6a13b33add34028082607cfa. See the Apache License 2.0 and
attribution in Library/LinearAlgebra/polishchukryan2026almostinvariant.md.
The adaptation uses a quadratic field extension and a characteristic-two
translation and Singer sum argument, with exact directed dimensions.

Zarhin, Lemma 3.16, cites Mortimer for absolute simplicity of the characteristic-two
heart of the projective point permutation representation over F₂. The
coordinate argument below works over an arbitrary division ring of
characteristic two and supplies the directed distance calculation.
-/

open scoped BigOperators

universe u
namespace PolishchukRyan

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type u} [DivisionRing K]

/-- The directed distance used in the one-sided estimate. -/
def distance {V : Type*} [AddCommGroup V] [Module K V] (U Z : Submodule K V) : ℕ :=
  Module.finrank K U - Module.finrank K ↥(U ⊓ Z)

section Coordinates

variable {P : Type*}

private def restriction (K : Type u) [DivisionRing K] (X : Finset P) :
    (P → K) →ₗ[K] (X → K) :=
  LinearMap.funLeft K K Subtype.val

/-- Functions vanishing on the coordinates in X. -/
private def zeroOn (K : Type u) [DivisionRing K] (X : Finset P) : Submodule K (P → K) :=
  (restriction K X).ker

@[simp] private theorem mem_zeroOn {X : Finset P} {f : P → K} :
    f ∈ zeroOn K X ↔ ∀ x ∈ X, f x = 0 := by
  change (fun x : X => f x) = 0 ↔ _
  exact ⟨fun h x hx => congrFun h ⟨x, hx⟩, fun h => funext fun x => h x x.property⟩

variable [Finite P]

private theorem distance_zeroOn_eq_range (W : Submodule K (P → K)) (X : Finset P) :
    distance W (zeroOn K X) = Module.finrank K ((restriction K X).domRestrict W).range := by
  let f := (restriction K X).domRestrict W
  have hk : f.ker = (W ⊓ zeroOn K X).submoduleOf W := by
    ext w
    exact ⟨fun h => ⟨w.property, h⟩, fun h => h.2⟩
  have he := (Submodule.submoduleOfEquivOfLe
    (inf_le_left : W ⊓ zeroOn K X ≤ W)).finrank_eq
  have hn := f.finrank_range_add_finrank_ker
  rw [hk, he] at hn
  unfold distance
  change _ = Module.finrank K f.range
  omega

private theorem distance_zeroOn_of_surjective (W : Submodule K (P → K)) (X : Finset P)
    (hs : Function.Surjective ((restriction K X).domRestrict W)) :
    distance W (zeroOn K X) = X.card := by
  rw [distance_zeroOn_eq_range, LinearMap.range_eq_top.mpr hs, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

private theorem finrank_zeroOn [Fintype P] (X : Finset P) :
    Module.finrank K (zeroOn K X) = Fintype.card P - X.card := by
  have hs : Function.Surjective (restriction K X) := by
    intro f
    refine ⟨fun x => if h : x ∈ X then f ⟨x, h⟩ else 0, ?_⟩
    funext x
    exact dite_eq_left x.property
  have hn := (restriction K X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at hn
  change X.card + Module.finrank K (zeroOn K X) = Fintype.card P at hn
  omega

private theorem distance_two_zeroOn (X Y : Finset P) :
    distance (zeroOn K X) (zeroOn K Y) = (Y \ X).card := by
  let : Fintype P := Fintype.ofFinite P
  have hXY : zeroOn K X ⊓ zeroOn K Y = zeroOn K (X ∪ Y) := by
    ext f
    simp [Finset.mem_union, or_imp, forall_and]
  rw [distance, hXY, finrank_zeroOn, finrank_zeroOn, Finset.card_union]
  have hu := Finset.card_le_univ (X ∪ Y)
  rw [Finset.card_union] at hu
  rw [Finset.card_sdiff]
  omega

omit [Finite P]

variable {G : Type*} [Group G] [MulAction G P]

/-- Coordinate permutation representation induced by a group action. -/
def permutationRepresentation (K : Type u) [DivisionRing K] :
    G →* ((P → K) ≃ₗ[K] (P → K)) where
  toFun g := LinearEquiv.funCongrLeft K K (MulAction.toPerm g).symm
  map_one' := by
    ext f x
    change f ((1 : G)⁻¹ • x) = f x
    simp
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x))
    rw [mul_inv_rev, mul_smul]

@[simp] private theorem permutationRepresentation_apply (g : G) (f : P → K) (x : P) :
    permutationRepresentation K g f x = f (g⁻¹ • x) := rfl

def Invariant (W : Submodule K (P → K)) : Prop :=
  ∀ (g : G) (w : P → K), w ∈ W → permutationRepresentation K g w ∈ W

private theorem invariant_iff_map_eq (W : Submodule K (P → K)) :
    Invariant (G := G) W ↔
      ∀ g : G, W.map (permutationRepresentation K g).toLinearMap = W := by
  constructor
  · intro h g
    apply le_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact h g w hw
    · intro w hw
      refine ⟨_, h g⁻¹ w hw, ?_⟩
      change permutationRepresentation K g (permutationRepresentation K g⁻¹ w) = w
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
  · intro h g w hw
    rw [← h g]
    exact ⟨w, hw, rfl⟩

private theorem map_zeroOn (g : G) (X : Finset P) :
    (zeroOn K X).map (permutationRepresentation K g).toLinearMap =
      zeroOn K (X.map (MulAction.toPerm g).toEmbedding) := by
  ext f
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply mem_zeroOn.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change w (g⁻¹ • (g • y)) = 0
    simpa using mem_zeroOn.mp hw y hy
  · intro hf
    refine ⟨permutationRepresentation K g⁻¹ f, mem_zeroOn.mpr ?_, ?_⟩
    · intro x hx
      simpa only [permutationRepresentation_apply, inv_inv] using mem_zeroOn.mp hf (g • x)
        (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    · ext x
      change permutationRepresentation K g (permutationRepresentation K g⁻¹ f) x = f x
      simp only [permutationRepresentation_apply, inv_inv, smul_inv_smul]

/-- A chart with translations fixing its complement and an even family of
permutations acting regularly away from its center. -/
private structure AffineChart (G P S : Type*) [Group G] [MulAction G P] [Fintype S] where
  points : Finset P
  center : P
  center_mem : center ∈ points
  other : P
  other_mem : other ∈ points
  center_ne_other : center ≠ other
  translate : ∀ x ∈ points, ∀ y ∈ points, ∃ g : G,
    g • x = y ∧ ∀ z ∉ points, g • z = z
  singer : S → G
  singer_even : Even (Fintype.card S)
  singer_center : ∀ a, (singer a)⁻¹ • center = center
  singer_outside : ∀ a z, z ∉ points → (singer a)⁻¹ • z ∉ points
  singer_regular : ∀ x ∈ points.erase center, ∃ e : S ≃ (points.erase center),
    ∀ a, (singer a)⁻¹ • x = (e a : P)

private theorem inv_fixed {g : G} {x : P} (h : g • x = x) : g⁻¹ • x = x := by
  rw [← h, inv_smul_smul, h]

private theorem inv_mem_chart {X : Finset P} {g : G}
    (h : ∀ x ∉ X, g • x = x) (x : P) : g⁻¹ • x ∈ X ↔ x ∈ X := by
  constructor
  · intro hi
    by_contra ho
    exact ho ((inv_fixed (h x ho)) ▸ hi)
  · intro hi
    by_contra ho
    have he : x = g⁻¹ • x := (smul_inv_smul g x).symm.trans (h _ ho)
    exact ho (he ▸ hi)

private theorem sum_translate (X : Finset P) (g : G) (h : ∀ x ∉ X, g • x = x)
    (w : P → K) : (∑ x ∈ X, w (g⁻¹ • x)) = ∑ x ∈ X, w x := by
  refine Finset.sum_nbij (g⁻¹ • ·) (fun x hx => (inv_mem_chart h x).2 hx)
    (fun x _ y _ hxy => (MulAction.toPerm g⁻¹).injective hxy) ?_ (fun _ _ => rfl)
  intro y hy
  exact ⟨g • y, (inv_mem_chart h (g • y)).1 (by simpa using hy), inv_smul_smul g y⟩

private def withHole (X : Finset P) (p : P) : P → K :=
  fun x => if x ∈ X.erase p then 1 else 0

private theorem translate_withHole {X : Finset P} {p t : P} {g : G}
    (hpt : g • p = t) (hout : ∀ x ∉ X, g • x = x) :
    permutationRepresentation K g (withHole X p) = withHole X t := by
  ext x
  rw [permutationRepresentation_apply]
  have hne : g⁻¹ • x ≠ p ↔ x ≠ t := by
    rw [← hpt, ne_eq, ne_eq, inv_smul_eq_iff]
  simp only [withHole, Finset.mem_erase, inv_mem_chart hout, hne]

private theorem perm_single (g : G) (p : P) :
    permutationRepresentation K g (Pi.single p (1 : K)) = Pi.single (g • p) 1 := by
  ext x
  simp [Pi.single_apply, inv_smul_eq_iff]

/-- A nonconstant vector in an invariant subspace forces every coordinate
difference, by translation, the even Singer sum, and double transitivity. -/
private theorem contains_differences [CharP K 2] {S : Type*} [Fintype S]
    (B : AffineChart G P S) [MulAction.IsMultiplyPretransitive G P 2]
    {W : Submodule K (P → K)} (hW : Invariant (G := G) W)
    (w : P → K) (hw : w ∈ W) (hn : ∃ a b, w a ≠ w b) (x y : P) :
    Pi.single x (1 : K) - Pi.single y 1 ∈ W := by
  by_cases hxy : x = y
  · subst y
    simp
  have h₂ : ∀ {a b c d : P}, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d :=
    MulAction.is_two_pretransitive_iff.mp
    (inferInstance : MulAction.IsMultiplyPretransitive G P 2)
  obtain ⟨a, b, hab⟩ := hn
  obtain ⟨g, hgo, hgt⟩ := h₂ B.center_ne_other (fun h => hab (congrArg w h))
  let v := permutationRepresentation K g⁻¹ w
  have hv : v ∈ W := hW _ _ hw
  have hvot : v B.center ≠ v B.other := by
    simpa only [v, permutationRepresentation_apply, inv_inv, hgo, hgt] using hab
  obtain ⟨τ, hτ, hτout⟩ := B.translate B.other B.other_mem B.center B.center_mem
  let u := v - permutationRepresentation K τ v
  have hu : u ∈ W := W.sub_mem hv (hW _ _ hv)
  have hune : u B.center ≠ 0 := by
    change v B.center - v (τ⁻¹ • B.center) ≠ 0
    have hback : τ⁻¹ • B.center = B.other := by rw [← hτ, inv_smul_smul]
    rw [hback]
    exact sub_ne_zero.mpr hvot
  have huout (z : P) (hz : z ∉ B.points) : u z = 0 := by
    change v z - v (τ⁻¹ • z) = 0
    rw [inv_fixed (hτout z hz), sub_self]
  have husum : ∑ z ∈ B.points, u z = 0 := by
    change (∑ z ∈ B.points, (v z - v (τ⁻¹ • z))) = 0
    rw [Finset.sum_sub_distrib, sum_translate B.points τ hτout, sub_self]
  have hpairsum : (∑ z ∈ B.points.erase B.center, u z) = u B.center := by
    have h := (Finset.sum_erase_add B.points u B.center_mem).trans husum
    have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hself : u B.center + u B.center = 0 := by rw [← two_mul, htwo, zero_mul]
    exact add_right_cancel (h.trans hself.symm)
  let s := ∑ a : S, permutationRepresentation K (B.singer a) u
  have hs : s ∈ W := W.sum_mem fun a _ => hW (B.singer a) u hu
  have hformula : s = u B.center • withHole B.points B.center := by
    ext z
    change (∑ a : S, permutationRepresentation K (B.singer a) u) z =
      u B.center * withHole B.points B.center z
    rw [Finset.sum_apply]
    simp only [permutationRepresentation_apply, withHole]
    by_cases hz : z ∈ B.points.erase B.center
    · obtain ⟨e, he⟩ := B.singer_regular z hz
      simp only [ite_eq_left hz, mul_one, he]
      rw [e.sum_comp (fun t : B.points.erase B.center => u t),
        ← Finset.sum_subtype (B.points.erase B.center) (fun _ => Iff.rfl), hpairsum]
    · rw [ite_eq_right hz, mul_zero]
      by_cases hcenter : z = B.center
      · subst z
        simp only [B.singer_center, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [(CharP.cast_eq_zero_iff K 2 _).mpr (even_iff_two_dvd.mp B.singer_even), zero_mul]
      · have hout : z ∉ B.points := fun hin => hz (Finset.mem_erase.mpr ⟨hcenter, hin⟩)
        exact Finset.sum_eq_zero fun a _ => huout _ (B.singer_outside a z hout)
  have he : withHole (K := K) B.points B.center ∈ W := by
    have h := W.smul_mem (u B.center)⁻¹ hs
    rwa [hformula, smul_smul, inv_mul_cancel₀ hune, one_smul] at h
  obtain ⟨t, ht, htout⟩ := B.translate B.center B.center_mem B.other B.other_mem
  have hother : withHole (K := K) B.points B.other ∈ W := by
    rw [← translate_withHole (K := K) ht htout]
    exact hW t _ he
  have hdiff : Pi.single B.center (1 : K) - Pi.single B.other 1 ∈ W := by
    have hfun : withHole (K := K) B.points B.other - withHole B.points B.center =
        Pi.single B.center 1 - Pi.single B.other 1 := by
      ext z
      rcases eq_or_ne z B.center with rfl | hz₁
      · simp [withHole, B.center_mem, B.center_ne_other]
      rcases eq_or_ne z B.other with rfl | hz₂
      · simp [withHole, B.other_mem, B.center_ne_other.symm]
      · simp [withHole, hz₁, hz₂]
    rw [← hfun]
    exact W.sub_mem hother he
  obtain ⟨f, hf₁, hf₂⟩ := h₂ B.center_ne_other hxy
  have h := hW f _ hdiff
  rwa [map_sub, perm_single, perm_single, hf₁, hf₂] at h

/-- Coordinate differences permit arbitrary values on any proper subset. -/
private theorem distance_of_differences [Finite P] {W : Submodule K (P → K)}
    (X : Finset P) (t : P) (ht : t ∉ X)
    (hW : ∀ x y : P, Pi.single x (1 : K) - Pi.single y 1 ∈ W) :
    distance W (zeroOn K X) = X.card := by
  apply distance_zeroOn_of_surjective
  intro f
  let w := ∑ x : X, f x • (Pi.single (M := fun _ : P => K) (x : P) 1 - Pi.single t 1)
  refine ⟨⟨w, W.sum_mem fun x _ => W.smul_mem (f x) (hW x t)⟩, ?_⟩
  funext y
  change w y = f y
  have hyt : (y : P) ≠ t := fun h => ht (h ▸ y.property)
  rw [show w y = ∑ x : X, f x *
    (Pi.single (M := fun _ : P => K) (x : P) 1 y -
      Pi.single (M := fun _ : P => K) t 1 y) from
    Finset.sum_apply _ _ _]
  rw [Finset.sum_eq_single y]
  · simp [hyt]
  · intro z _ hz
    have hyz : (y : P) ≠ (z : P) := fun h => hz (Subtype.ext h.symm)
    simp [hyz, hyt]
  · simp

variable [Fintype P]

/-- The abstract action checkpoint for the characteristic-two lower bound. -/
private theorem reverse_distance [CharP K 2] {S : Type*} [Fintype S]
    (B : AffineChart G P S) [MulAction.IsMultiplyPretransitive G P 2]
    (X : Finset P) (hx : X.Nonempty) (t : P) (ht : t ∉ X)
    {W : Submodule K (P → K)} (hW : Invariant (G := G) W)
    (hsmall : distance W (zeroOn K X) < X.card) :
    distance (zeroOn K X) W = Fintype.card P - X.card := by
  have hc (w : P → K) (hw : w ∈ W) (a b : P) : w a = w b := by
    by_contra h
    exact (Nat.ne_of_lt hsmall)
      (distance_of_differences X t ht (contains_differences B hW w hw ⟨a, b, h⟩))
  have hi : zeroOn K X ⊓ W = ⊥ := by
    apply bot_unique
    intro w hw
    obtain ⟨a, ha⟩ := hx
    change w = 0
    funext b
    exact (hc w hw.2 b a).trans (mem_zeroOn.mp hw.1 a ha)
  rw [distance, hi, finrank_bot, Nat.sub_zero, finrank_zeroOn]

end Coordinates
end
end PolishchukRyan

open scoped LinearAlgebra.Projectivization

namespace PolishchukRyan.Plane

noncomputable section

attribute [local instance] Classical.propDecidable

variable (F E : Type) [Field F] [Field E] [Algebra F E]

private abbrev Vector := E × F
private abbrev Point := ℙ F (Vector F E)
private abbrev Group := Vector F E ≃ₗ[F] Vector F E
private abbrev Line := {L : Submodule F (Vector F E) // Module.finrank F L = 2}

variable [Finite F] [Finite E]

local instance : Fintype E := Fintype.ofFinite E

private noncomputable instance pointFintype : Fintype (Point F E) := Fintype.ofFinite _

private instance groupFinite : Finite (Group F E) :=
  Finite.of_injective (fun g : Group F E => (g : Vector F E → Vector F E))
    DFunLike.coe_injective

omit [Finite F] in
private theorem vector_finrank (hE : Module.finrank F E = 2) :
    Module.finrank F (Vector F E) = 3 := by
  rw [Module.finrank_prod, hE, Module.finrank_self]

private theorem point_card (hE : Module.finrank F E = 2) :
    Fintype.card (Point F E) = Nat.card F ^ 2 + Nat.card F + 1 := by
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank F _ (vector_finrank F E hE)]
  simp [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]

variable {F E}

/-- The points whose one-dimensional subspaces lie in the given subspace. -/
private def pointsOn (L : Submodule F (Vector F E)) : Finset (Point F E) :=
  Finset.univ.filter fun x => x.submodule ≤ L

@[simp] private theorem mem_pointsOn {x : Point F E} {L : Submodule F (Vector F E)} :
    x ∈ pointsOn L ↔ x.submodule ≤ L := by simp [pointsOn]

@[simp] private theorem mk_mem_pointsOn {v : Vector F E} (hv : v ≠ 0)
    {L : Submodule F (Vector F E)} :
    Projectivization.mk F v hv ∈ pointsOn L ↔ v ∈ L := by
  rw [mem_pointsOn, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

private def pointsOnEquiv (L : Submodule F (Vector F E)) :
    ℙ F L ≃ pointsOn L := by
  let f := Projectivization.map L.subtype Subtype.coe_injective
  have hf (x : ℙ F L) : f x ∈ pointsOn L := by
    induction x using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk F (v : Vector F E) _ ∈ pointsOn L
      exact (mk_mem_pointsOn _).mpr v.property
  refine Equiv.ofBijective (fun x => ⟨f x, hf x⟩) ⟨?_, ?_⟩
  · intro x y h
    exact Projectivization.map_injective (τ := RingHom.id F) L.subtype
      Subtype.coe_injective (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    induction x using Projectivization.ind with
    | h v hv =>
      have hvL := (mk_mem_pointsOn hv).mp hx
      refine ⟨Projectivization.mk F (⟨v, hvL⟩ : L) ?_, Subtype.ext rfl⟩
      exact fun h => hv (congrArg Subtype.val h)

private theorem line_card (L : Line F E) : (pointsOn L.1).card = Nat.card F + 1 := by
  rw [← Fintype.card_coe, Fintype.card_eq_nat_card,
    ← Nat.card_congr (pointsOnEquiv L.1)]
  exact Projectivization.card_of_finrank_two F _ L.2

private theorem line_inter_card (hE : Module.finrank F E = 2)
    {L M : Line F E} (hLM : L ≠ M) : (pointsOn L.1 ∩ pointsOn M.1).card = 1 := by
  have hne : L.1 ≠ M.1 := fun h => hLM (Subtype.ext h)
  have hle : ¬ M.1 ≤ L.1 := fun h =>
    hne (Submodule.eq_of_le_of_finrank_le h (by rw [M.2, L.2])).symm
  have hs : Module.finrank F ↥(L.1 ⊔ M.1) = 3 := by
    have hlt : L.1 < L.1 ⊔ M.1 := lt_of_le_of_ne le_sup_left fun h =>
      hle (h ▸ le_sup_right)
    have hlo := Submodule.finrank_lt_finrank_of_lt hlt
    have hhi := (L.1 ⊔ M.1).finrank_le
    rw [L.2] at hlo
    rw [vector_finrank F E hE] at hhi
    omega
  have hi : Module.finrank F ↥(L.1 ⊓ M.1) = 1 := by
    have he := L.1.finrank_sup_add_finrank_inf_eq M.1
    rw [hs, L.2, M.2] at he
    omega
  have hpoints : pointsOn L.1 ∩ pointsOn M.1 = pointsOn (L.1 ⊓ M.1) := by
    ext x
    simp [le_inf_iff]
  rw [hpoints, ← Fintype.card_coe, Fintype.card_eq_nat_card,
    ← Nat.card_congr (pointsOnEquiv _), Projectivization.card_of_finrank F _ hi]
  simp

private def infinity (hE : Module.finrank F E = 2) : Line F E :=
  ⟨(LinearMap.snd F E F).ker, by
    have hs : Function.Surjective (LinearMap.snd F E F) := fun c => ⟨(0, c), rfl⟩
    have h := (LinearMap.snd F E F).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self] at h
    change 1 + _ = Module.finrank F (Vector F E) at h
    rw [vector_finrank F E hE] at h
    exact Nat.add_left_cancel (h.trans (show 3 = 1 + 2 from rfl))⟩

/-- The normalized affine point with coordinates (z, 1). -/
private def affine (z : E) : Point F E :=
  Projectivization.mk F (z, 1) (by simp)

omit [Finite F] [Finite E] in
private theorem affine_injective : Function.Injective (affine (F := F) (E := E)) := by
  intro z w h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
  have hc₁ : c = 1 := by simpa using congrArg Prod.snd hc
  simpa [hc₁] using (congrArg Prod.fst hc).symm

private def affinePoints : Finset (Point F E) :=
  (Finset.univ : Finset E).map ⟨affine, affine_injective⟩

omit [Finite F] in
@[simp] private theorem affine_mem (z : E) : affine (F := F) z ∈ affinePoints (F := F) (E := E) :=
  Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩

omit [Finite F] in
private theorem mk_mem_affine {v : Vector F E} (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ affinePoints (F := F) (E := E) ↔ v.2 ≠ 0 := by
  constructor
  · intro h
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp h
    have hz' : Projectivization.mk F (z, 1) (by simp) = Projectivization.mk F v hv := hz
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hz'
    exact fun hzero => by simpa [hzero] using congrArg Prod.snd hc
  · intro hn
    apply Finset.mem_map.mpr
    refine ⟨v.2⁻¹ • v.1, Finset.mem_univ _, ?_⟩
    apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr
    refine ⟨v.2⁻¹, Prod.ext rfl ?_⟩
    exact inv_mul_cancel₀ hn

private def translation (t : E) : Group F E :=
  LinearEquiv.transvection (f := LinearMap.snd F E F) (v := (t, 0)) (by simp)

omit [Finite F] [Finite E] in
@[simp] private theorem translation_affine (t z : E) :
    translation (F := F) t • affine (F := F) z = affine (z + t) := by
  rw [affine, Projectivization.smul_mk, affine]
  congr 1
  change (z, (1 : F)) + (1 : F) • (t, (0 : F)) = (z + t, 1)
  simp

omit [Finite F] in
private theorem translation_fixed (t : E) (x : Point F E)
    (hx : x ∉ affinePoints (F := F) (E := E)) : translation (F := F) t • x = x := by
  induction x using Projectivization.ind with
  | h v hv =>
    have hz : v.2 = 0 := by simpa [mk_mem_affine hv] using hx
    rw [Projectivization.smul_mk]
    congr 1
    change v + v.2 • (t, (0 : F)) = v
    simp [hz]

private def unitMul (a : Eˣ) : E ≃ₗ[F] E where
  toFun z := (a : E) * z
  invFun z := (a⁻¹ : Eˣ).val * z
  left_inv z := by
    dsimp
    simp
  right_inv z := by
    dsimp
    simp
  map_add' z w := mul_add _ _ _
  map_smul' c z := by simp [Algebra.smul_def, mul_left_comm]

private def dilation (a : Eˣ) : Group F E :=
  (unitMul (F := F) a).prodCongr (LinearEquiv.refl F F)

omit [Finite F] [Finite E] in
@[simp] private theorem dilation_affine (a : Eˣ) (z : E) :
    dilation (F := F) a • affine (F := F) z = affine ((a : E) * z) := by
  rw [affine, Projectivization.smul_mk, affine]
  rfl

omit [Finite F] in
private theorem dilation_outside (a : Eˣ) (x : Point F E)
    (hx : x ∉ affinePoints (F := F) (E := E)) :
    dilation (F := F) a • x ∉ affinePoints (F := F) (E := E) := by
  induction x using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.smul_mk, mk_mem_affine]
    change ¬ v.2 ≠ 0
    rw [mk_mem_affine] at hx
    exact hx

private def affineNonzeroEquiv :
    {z : E // z ≠ 0} ≃ ((affinePoints (F := F) (E := E)).erase (affine (F := F) 0)) := by
  let f (z : {z : E // z ≠ 0}) :
      ((affinePoints (F := F) (E := E)).erase (affine (F := F) 0)) :=
    ⟨affine z.1, Finset.mem_erase.mpr
      ⟨affine_injective.ne z.2, affine_mem z.1⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro z w h
    exact Subtype.ext (affine_injective (congrArg Subtype.val h))
  · rintro ⟨x, hx⟩
    obtain ⟨hx₀, hxB⟩ := Finset.mem_erase.mp hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hxB
    exact ⟨⟨z, fun hz => hx₀ (by subst z; rfl)⟩, rfl⟩

private def unitOrbit (z : E) (hz : z ≠ 0) :
    Eˣ ≃ {w : E // w ≠ 0} :=
  ((Equiv.mulRight (Units.mk0 z hz)) : Eˣ ≃ Eˣ).trans unitsEquivNeZero

/-- The affine chart over the extension, with its translations and Singer permutations. -/
private def chart (hE : Module.finrank F E = 2) (hodd : Odd (Nat.card F)) :
    AffineChart (Group F E) (Point F E) Eˣ where
  points := affinePoints
  center := affine 0
  center_mem := affine_mem 0
  other := affine 1
  other_mem := affine_mem 1
  center_ne_other := affine_injective.ne zero_ne_one
  translate := by
    intro x hx y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hy
    refine ⟨translation (w - z), ?_, translation_fixed (w - z)⟩
    change translation (w - z) • affine z = affine w
    rw [translation_affine, add_sub_cancel]
  singer a := (dilation a)⁻¹
  singer_even := by
    rw [Fintype.card_units, Fintype.card_eq_nat_card,
      Module.natCard_eq_pow_finrank (K := F), hE]
    obtain ⟨n, hn⟩ := hodd.pow (n := 2)
    exact ⟨n, by omega⟩
  singer_center a := by rw [inv_inv, dilation_affine, mul_zero]
  singer_outside a x hx := by rw [inv_inv]; exact dilation_outside a x hx
  singer_regular := by
    intro x hx
    obtain ⟨hx₀, hxB⟩ := Finset.mem_erase.mp hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hxB
    have hz : z ≠ 0 := fun he => hx₀ (by subst z; rfl)
    refine ⟨(unitOrbit z hz).trans affineNonzeroEquiv, ?_⟩
    intro a
    change (dilation a)⁻¹⁻¹ • affine z = affine ((a : E) * z)
    rw [inv_inv, dilation_affine]

private theorem line_has_outside (hE : Module.finrank F E = 2) (L : Line F E) :
    ∃ x : Point F E, x ∉ pointsOn L.1 := by
  have hlt : (pointsOn L.1).card < (Finset.univ : Finset (Point F E)).card := by
    rw [line_card L, Finset.card_univ, point_card F E hE, pow_two]
    have hp : 0 < Nat.card F * Nat.card F := Nat.mul_pos Nat.card_pos Nat.card_pos
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨x, hx⟩

private theorem map_pointsOn (g : Group F E) (L : Submodule F (Vector F E)) :
    (pointsOn L).map (MulAction.toPerm g).toEmbedding = pointsOn (L.map g.toLinearMap) := by
  have h (x : Point F E) :
      g • x ∈ pointsOn (L.map g.toLinearMap) ↔ x ∈ pointsOn L := by
    induction x using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.smul_mk, mk_mem_pointsOn, mk_mem_pointsOn]
      change g v ∈ L.map g.toLinearMap ↔ v ∈ L
      exact ⟨fun ⟨w, hw, he⟩ => g.injective he ▸ hw, fun hvL => ⟨v, hvL, rfl⟩⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact (h y).mpr hy
  · intro hx
    have he : g • (g⁻¹ • x) = x := smul_inv_smul g x
    exact Finset.mem_map.mpr ⟨g⁻¹ • x, (h _).mp (he.symm ▸ hx), he⟩

end
end PolishchukRyan.Plane

namespace PolishchukRyan

noncomputable section

attribute [local instance] Classical.propDecidable
variable (K : Type u) [DivisionRing K]

@[simp] private theorem distance_self {V : Type u} [AddCommGroup V] [Module K V]
    (A : Submodule K V) : distance A A = 0 := by
  rw [distance, inf_idem, Nat.sub_self]

@[simp] private theorem distance_bot_left {V : Type u} [AddCommGroup V] [Module K V]
    (A : Submodule K V) : distance ⊥ A = 0 := by
  simp [distance]

namespace Plane

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]

/-- The orbit subspace attached to a line consists of functions vanishing on it. -/
private def lineSubspace (L : Line F E) : Submodule K (Point F E → K) :=
  zeroOn K (pointsOn L.1)

private def imageLine (g : Group F E) (L : Line F E) : Line F E :=
  ⟨L.1.map g.toLinearMap, (g.finrank_map_eq L.1).trans L.2⟩

private theorem map_lineSubspace (g : Group F E) (L : Line F E) :
    (lineSubspace K L).map (permutationRepresentation K g).toLinearMap =
      lineSubspace K (imageLine g L) := by
  simp only [lineSubspace, map_zeroOn, map_pointsOn, imageLine]

private theorem lineSubspace_finrank (hE : Module.finrank F E = 2) (L : Line F E) :
    Module.finrank K (lineSubspace K L) = Nat.card F ^ 2 := by
  rw [lineSubspace, finrank_zeroOn, line_card, point_card F E hE]
  omega

private theorem lineSubspace_distance (hE : Module.finrank F E = 2)
    {L M : Line F E} (hLM : L ≠ M) :
    distance (lineSubspace K L) (lineSubspace K M) = Nat.card F := by
  rw [lineSubspace, lineSubspace, distance_two_zeroOn, Finset.card_sdiff,
    line_card, line_inter_card hE hLM]
  omega

private theorem lineSubspace_reverse [CharP K 2]
    (hE : Module.finrank F E = 2) (hodd : Odd (Nat.card F))
    (L : Line F E) (W : Submodule K (Point F E → K))
    (hW : Invariant (G := Group F E) W)
    (hsmall : distance W (lineSubspace K L) ≤ Nat.card F) :
    distance (lineSubspace K L) W = Nat.card F ^ 2 := by
  obtain ⟨t, ht⟩ := line_has_outside hE L
  have hne : (pointsOn L.1).Nonempty := Finset.card_pos.mp (by rw [line_card]; omega)
  have hlt : distance W (zeroOn K (pointsOn L.1)) < (pointsOn L.1).card := by
    rw [line_card]
    exact Nat.lt_succ_of_le hsmall
  let : Fintype E := Fintype.ofFinite E
  have he := reverse_distance (chart hE hodd) _ hne t ht hW hlt
  rw [point_card F E hE, line_card] at he
  change distance (lineSubspace K L) W = _ at he
  omega

end Plane

/-- For every odd prime power, a finite coordinate-permutation orbit has exact
pairwise directed distance q and forces reverse directed distance q². -/
theorem charTwo_one_sided_lower_bound [CharP K 2] (q : ℕ) (hq : IsPrimePow q) (hodd : Odd q) :
    ∃ (P G : Type) (_ : Fintype P) (_ : Group G) (_ : Finite G) (_ : MulAction G P)
      (A₀ : Submodule K (P → K)),
      let A := fun g : G => A₀.map (permutationRepresentation K g).toLinearMap
      (∀ g : G, Module.finrank K (A g) = q ^ 2) ∧
      (∀ g h : G, A g ≠ A h → distance (A g) (A h) = q) ∧
      (∃ g h : G, A g ≠ A h) ∧
      (Invariant (G := G) (⊥ : Submodule K (P → K)) ∧
        ∀ g : G, distance (⊥ : Submodule K (P → K)) (A g) = 0) ∧
      (∀ W : Submodule K (P → K), Invariant (G := G) W →
        (∀ g : G, distance W (A g) ≤ q) → ∀ g : G, distance (A g) W = q ^ 2) := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p n
  let E := FiniteField.Extension F p 2
  have hF : Nat.card F = p ^ n := GaloisField.card p n hn.ne'
  have hE : Module.finrank F E = 2 := FiniteField.finrank_extension F p 2
  let L₀ := Plane.infinity hE
  refine ⟨Plane.Point F E, Plane.Group F E, inferInstance, inferInstance, inferInstance,
    inferInstance, Plane.lineSubspace K L₀, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · intro g
    rw [(permutationRepresentation K g).finrank_map_eq, Plane.lineSubspace_finrank K hE, hF]
  · intro g h hne
    rw [Plane.map_lineSubspace, Plane.map_lineSubspace] at hne ⊢
    rw [Plane.lineSubspace_distance K hE (fun he => hne (congrArg (Plane.lineSubspace K) he)), hF]
  · obtain ⟨x, hx⟩ : (Plane.pointsOn L₀.1).Nonempty :=
      Finset.card_pos.mp (by rw [Plane.line_card]; omega)
    obtain ⟨y, hy⟩ := Plane.line_has_outside hE L₀
    let : MulAction.IsPretransitive (Plane.Group F E) (Plane.Point F E) :=
      MulAction.isPretransitive_of_is_two_pretransitive
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Plane.Group F E) x y
    have hyn : y ∈ Plane.pointsOn (Plane.imageLine g L₀).1 := by
      rw [Plane.imageLine, ← Plane.map_pointsOn]
      exact Finset.mem_map.mpr ⟨x, hx, hg⟩
    have hne : Plane.imageLine g L₀ ≠ L₀ := fun h => hy (h ▸ hyn)
    refine ⟨g, 1, ?_⟩
    have hid : (Plane.lineSubspace K L₀).map
        (permutationRepresentation K (1 : Plane.Group F E)).toLinearMap =
          Plane.lineSubspace K L₀ := by simp
    rw [hid, Plane.map_lineSubspace]
    intro he
    have hd := Plane.lineSubspace_distance K hE hne
    rw [he, distance_self] at hd
    exact (Nat.card_pos (α := F)).ne' hd.symm
  · constructor
    · intro g w hw
      have he : w = 0 := by simpa using hw
      rw [he, map_zero]
      exact Submodule.zero_mem _
    · intro g
      simp
  · intro W hW hsmall g
    specialize hsmall g
    rw [Plane.map_lineSubspace] at hsmall ⊢
    rw [← hF] at hodd hsmall ⊢
    exact Plane.lineSubspace_reverse K hE hodd _ W hW hsmall

/-- A uniform bound in the second direction of the one-sided estimate. -/
def ValidOneSidedBound (f : ℕ → ℕ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (G : Type) [Group G] [Finite G] (ρ : G →* (V ≃ₗ[K] V)) (A : Submodule K V) (r : ℕ),
    (∀ g : G, distance A (A.map (ρ g).toLinearMap) ≤ r) →
    ∃ W : Submodule K V, (∀ g : G, W.map (ρ g).toLinearMap = W) ∧
      distance W A ≤ r ∧ distance A W ≤ f r

theorem charTwo_one_sided_bound_ge_sq [CharP K 2] (f : ℕ → ℕ)
    (hf : ValidOneSidedBound K f) (q : ℕ) (hq : IsPrimePow q) (hodd : Odd q) :
    q ^ 2 ≤ f q := by
  obtain ⟨P, G, _, _, _, _, A, _, hpair, _, _, hreverse⟩ :=
    charTwo_one_sided_lower_bound K q hq hodd
  let ρ : G →* ((P → K) ≃ₗ[K] (P → K)) := permutationRepresentation K
  have hmapOne : A.map (ρ 1).toLinearMap = A := by simp [ρ]
  have hpair' (g : G) : distance A (A.map (ρ g).toLinearMap) ≤ q := by
    by_cases he : A = A.map (ρ g).toLinearMap
    · rw [← he, distance_self]
      exact Nat.zero_le q
    · have he' : A.map (ρ 1).toLinearMap ≠ A.map (ρ g).toLinearMap := hmapOne.symm ▸ he
      have hp := hpair 1 g he'
      change distance (A.map (ρ 1).toLinearMap) (A.map (ρ g).toLinearMap) = q at hp
      rw [hmapOne] at hp
      exact hp.le
  obtain ⟨W, hWinv, hsmall, hlarge⟩ := hf (P → K) G ρ A q hpair'
  have hinv : Invariant (G := G) W := (invariant_iff_map_eq W).mpr hWinv
  have hsmall' (g : G) : distance W (A.map (ρ g).toLinearMap) ≤ q := by
    have h := hWinv g
    have hdist : distance (W.map (ρ g).toLinearMap) (A.map (ρ g).toLinearMap) =
        distance W A := by
      unfold distance
      rw [← Submodule.map_inf (ρ g).toLinearMap (ρ g).injective, (ρ g).finrank_map_eq W,
        (ρ g).finrank_map_eq (W ⊓ A)]
    rw [h] at hdist
    exact hdist ▸ hsmall
  have hr := hreverse W hinv hsmall' 1
  change distance (A.map (ρ 1).toLinearMap) W = q ^ 2 at hr
  rw [hmapOne] at hr
  exact hr ▸ hlarge

/-- No uniform natural-valued affine-linear bound exists. -/
theorem charTwo_one_sided_not_affine_linear [CharP K 2] :
    ¬ ∃ a b : ℕ, ValidOneSidedBound K (fun r => a * r + b) := by
  rintro ⟨a, b, hf⟩
  let n := a + b + 1
  let q := 3 ^ n
  have hq : IsPrimePow q := ⟨3, n, Nat.prime_three.prime, Nat.succ_pos _, rfl⟩
  have hodd : Odd q := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  have hs : n < q := (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_left (by decide) n)
  have hqpos : 0 < q := Nat.zero_lt_of_lt hs
  have hmul : n * q < q * q := Nat.mul_lt_mul_of_pos_right hs hqpos
  have hb : b ≤ b * q := by
    simpa using Nat.mul_le_mul_left b (show 1 ≤ q from hqpos)
  have hbound := charTwo_one_sided_bound_ge_sq K _ hf q hq hodd
  dsimp [n] at hmul
  rw [Nat.add_mul, Nat.add_mul, one_mul] at hmul
  rw [pow_two] at hbound
  omega

end
end PolishchukRyan
