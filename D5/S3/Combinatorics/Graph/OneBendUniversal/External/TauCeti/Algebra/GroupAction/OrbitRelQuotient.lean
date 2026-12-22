/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Algebra/GroupAction/OrbitRelQuotient
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Algebra/GroupAction/OrbitRelQuotient
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Algebra/GroupAction/OrbitRelQuotient.lean.
License: docs/reports/licenses/TauCeti-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Basic.Rel
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Generic orbit-relation quotient helpers

This file records small generic additions to Mathlib's `MulAction.orbitRel.Quotient` API.

## Main declarations

* `TauCeti.MulAction.orbitRelQuotientBotEquiv`: the quotient by the trivial subgroup is the
  original space.
* `TauCeti.MulAction.transversalEquivOrbitRelQuotient`: a set meeting every orbit, such that a
  group element carrying one of its points into it fixes that point, is a set of orbit
  representatives.
* `TauCeti.MulAction.exists_smul_out_eq`: every point of an orbit is a translate of the chosen
  representative `Quotient.out` of that orbit.
* `TauCeti.MulAction.injOn_quotientMk_slice`: if the slice map `(g, s) ↦ g • σ s` is injective
  on `G × U`, then distinct points of `U` lie in distinct orbits.
* `TauCeti.MulAction.card_orbitRelQuotient_eq_one`: a pretransitive action on a nonempty type
  has exactly one orbit.
* `TauCeti.MulAction.card_orbitRelQuotient_anti`: if there are finitely many `H`-orbits,
  enlarging the acting subgroup `H` can only decrease the number of orbits.
* `TauCeti.MulAction.orbitRelQuotientMapOfLE_bot_eq_iff`: equality after the bottom-to-`H`
  quotient map is membership in an `H`-orbit.
* `TauCeti.MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem`: in a cancellative
  action, two translates `g • x` and `k • x` have the same `H`-orbit class exactly when
  `g * k⁻¹ ∈ H`; this holds for an arbitrary subgroup.
* `TauCeti.MulAction.orbitRelQuotient_smul_eq_base_iff`: in a cancellative action, a
  translate has the same `H`-orbit class as the base point exactly when the translator is in
  `H`.
* `TauCeti.MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem_of_mem_normalizer` and
  `TauCeti.MulAction.orbitRelQuotient_smul_eq_smul_iff_normalizerQuotientMk_inv_eq`: if the
  normalizer of `H` acts freely, equality of two translates by elements of `N(H)` in the
  `H`-orbit quotient is `g * k⁻¹ ∈ H`, equivalently equality of the corresponding inverse
  representatives in `N(H) / H`.
* `TauCeti.MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal`: in a free transitive
  action, the quotient by a normal subgroup is the normalizer quotient `N(H) / H`.
* `TauCeti.MulAction.normalizerOrbitRelQuotientPermHom`: the normalizer action on the
  quotient by `H`-orbits.
* `TauCeti.MulAction.normalizerQuotientOrbitRelQuotientPermHom`: the descended action of
  `N(H) / H` on the quotient by `H`-orbits.
* `Subgroup.normalizerQuotient_isPretransitive_orbitRelQuotient`: if the normalizer
  acts transitively, then the descended `N(H) / H` action on the `H`-orbit quotient is
  transitive.
* `TauCeti.MulAction.normalizerQuotientOrbitRelQuotient_smul_eq_smul_iff`: if the normalizer
  of `H` acts freely, then the descended `N(H) / H` action on the `H`-orbit quotient is free.
* `TauCeti.MulAction.orbitRelQuotientCongr`: an equivalence carrying one action to another along
  a group isomorphism induces an equivalence of orbit spaces.
* `TauCeti.MulAction.orbitRelQuotientLift`: a `G`-invariant map descends to the orbit space,
  uniquely (`TauCeti.MulAction.eq_orbitRelQuotientLift_iff`). A surjection invariant under a
  generating set bounds the number of orbits from below on a finite type
  (`TauCeti.MulAction.card_le_card_orbitRelQuotient_closure_of_surjective`).
* `TauCeti.MulAction.orbitRelQuotientRec`: a `G`-invariant section of the pullback of a family
  `V` over the orbit space descends to a section of `V`, uniquely
  (`TauCeti.MulAction.eq_orbitRelQuotientRec_iff`), and every section of `V` is the descent of its
  pullback (`TauCeti.MulAction.orbitRelQuotientRec_apply_mk`).
* `MulActionHom.orbitRelQuotientMap`: an equivariant map induces a map of orbit spaces,
  functorially. An injection induces an injection when the acting-group map is surjective;
  its image consists of the orbits meeting the image upstairs. Descent is natural along it
  (`MulActionHom.orbitRelQuotientLift_comp_orbitRelQuotientMap`).
* `SubMulAction.orbitRelQuotientMap`: for an `H`-invariant subset `S` of `X`, the map
  `S / H → X / G` sending an `H`-orbit to its `G`-orbit; it is injective when `S` is a slice for
  `H`, that is when every element of `G` carrying a point of `S` into `S` lies in `H`
  (`SubMulAction.orbitRelQuotientMap_injective`). Then two points of `S` lie in the same `H`-orbit
  exactly when they lie in the same `G`-orbit (`SubMulAction.orbitRel_iff`). If the stabilizer in
  `G` of a point of `S` lies in `H`, its stabilizer in `H` is trivial exactly when its stabilizer in
  `G` is (`SubMulAction.stabilizer_eq_bot_iff`).
* `TauCeti.MulAction.stabilizer_sigma_mk`: the stabilizer of a sigma point is its fibre
  stabilizer.
* `TauCeti.MulAction.orbitRelQuotientSigmaEquiv`: the orbit space of a componentwise sigma
  action is the sigma type of the fibre orbit spaces.
* `TauCeti.MulAction.orbitRelQuotientSumEquiv`: the orbit space of an action on `X ⊕ Y` is the
  sum of the orbit spaces of `X` and `Y`.
* `TauCeti.MulAction.equivSubgroupOrbitsQuotientGroup_symm_mk` and
  `TauCeti.MulAction.equivSubgroupOrbitsQuotientGroup_mapOfLE`: the representative convention of
  Mathlib's `equivSubgroupOrbitsQuotientGroup` and its naturality in subgroup inclusions.
* `MulAction.orbitRel.Quotient.instMulActionQuotientGroup`: for a normal subgroup `H`, the
  quotient group `G ⧸ H` acts on the space of `H`-orbits by translating representatives
  (`MulAction.orbitRel.Quotient.mk_smul_mk`), and its additive version.
-/

/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Data/Setoid/Basic.lean.
License: docs/reports/licenses/TauCeti-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

public section

namespace TauCeti

namespace Setoid

/-- The quotient map induced by a setoid inequality sends a representative to the same
representative in the larger quotient. -/
@[simp]
lemma map_of_le_mk {α : Type*} {s t : Setoid α} (h : s ≤ t) (x : α) :
    _root_.Setoid.map_of_le h (Quotient.mk'' x : Quotient s) =
      (Quotient.mk'' x : Quotient t) :=
  Quotient.map'_mk'' id h x

end Setoid

end TauCeti

namespace Setoid

/-- The quotient map induced by a setoid inequality is surjective: every class of the coarser
setoid is the image of the class of any of its representatives. -/
theorem map_of_le_surjective {α : Type*} {s t : Setoid α} (h : s ≤ t) :
    Function.Surjective (map_of_le h) :=
  Quotient.map_surjective _ Function.surjective_id

end Setoid
end


/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/GroupAction/Closure.lean.
License: docs/reports/licenses/TauCeti-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

public section

namespace TauCeti

/-- A function invariant under every element of a set `S` of a group acting on `α` is invariant
under the whole subgroup generated by `S`. -/
theorem apply_eq_of_mem_closure {G α : Type*} {β : Sort*} [Group G] [MulAction G α] {S : Set G}
    {f : α → β} (hS : ∀ g ∈ S, ∀ a, f (g • a) = f a) {g : G} (hg : g ∈ Subgroup.closure S) (a : α) :
    f (g • a) = f a := by
  induction hg using Subgroup.closure_induction generalizing a with
  | mem g hg => exact hS g hg a
  | one => rw [one_smul]
  | mul g g' _ _ ih ih' => rw [mul_smul, ih, ih']
  | inv g _ ih => rw [← ih (g⁻¹ • a), smul_inv_smul]

end TauCeti
end


public section

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X]

/-- Orbit relations are monotone in the acting subgroup. -/
lemma MulAction.orbitRel_le_of_subgroup_le {H K : Subgroup G} (hHK : H ≤ K) :
    MulAction.orbitRel H X ≤ MulAction.orbitRel K X := by
  intro x y h
  rw [MulAction.orbitRel_apply] at h ⊢
  rcases h with ⟨g, hg⟩
  exact ⟨⟨g.1, hHK g.2⟩, hg⟩

/-- If there are finitely many `H`-orbits, enlarging the acting subgroup from `H` to `K` can only
decrease the number of orbits. Finiteness is needed because `Nat.card` of an infinite type is
`0`. -/
theorem MulAction.card_orbitRelQuotient_anti {H K : Subgroup G} (hHK : H ≤ K)
    [Finite (MulAction.orbitRel.Quotient H X)] :
    Nat.card (MulAction.orbitRel.Quotient K X) ≤
      Nat.card (MulAction.orbitRel.Quotient H X) := by
  let f := Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (G := G) (X := X) hHK)
  exact Nat.card_le_card_of_surjective f (Setoid.map_of_le_surjective _)

section Congr

variable {H Y : Type*} [Group H] [MulAction H Y]

end Congr

section Sum

variable {Y : Type*} [MulAction G Y]

end Sum

section Sigma

variable {ι : Type*} {Y : ι → Type*} [∀ i, MulAction G (Y i)]

end Sigma

section Lift

variable {Y Z : Type*}

/-- **Descent of an invariant map to the orbit space.** A map `f : X → Y` that is invariant under
the action of `G` factors through the orbit projection `X → MulAction.orbitRel.Quotient G X`. -/
@[to_additive AddAction.orbitRelQuotientLift
  /-- **Descent of an invariant map to the orbit space.** A map invariant under an additive group
action factors through the orbit projection. -/]
def MulAction.orbitRelQuotientLift (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = f x) :
    MulAction.orbitRel.Quotient G X → Y :=
  Quotient.lift f <| by
    rintro _ x ⟨g, rfl⟩
    exact hf g x

variable {f : X → Y} {hf : ∀ (g : G) (x : X), f (g • x) = f x}

/-- The descent of `f` sends the orbit of `x` to `f x`. -/
@[to_additive (attr := simp) AddAction.orbitRelQuotientLift_mk
  /-- The descent of `f` sends the orbit of `x` to `f x`. -/]
theorem MulAction.orbitRelQuotientLift_mk (x : X) :
    MulAction.orbitRelQuotientLift f hf (Quotient.mk (MulAction.orbitRel G X) x) = f x :=
  (rfl)

/-- **Counting orbits by an invariant surjection.** If a surjection `f : X → Y` is invariant under
each element of a set `S ⊆ G`, then `Y` has at most as many points as `X` has orbits under the
subgroup generated by `S`. Finiteness of the orbit quotient is needed because `Nat.card` of an
infinite type is `0`; it holds when `X` is finite. -/
theorem MulAction.card_le_card_orbitRelQuotient_closure_of_surjective {S : Set G}
    [Finite (MulAction.orbitRel.Quotient (Subgroup.closure S) X)]
    (hS : ∀ g ∈ S, ∀ x, f (g • x) = f x) (hsurj : Function.Surjective f) :
    Nat.card Y ≤ Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure S) X) := by
  have hG : ∀ g ∈ Subgroup.closure S, ∀ x, f (g • x) = f x := fun g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hS g hg
    | one => simp
    | mul g g' _ _ ih ih' => intro x; rw [mul_smul, ih, ih']
    | inv g _ ih => intro x; rw [← ih (g⁻¹ • x), smul_inv_smul]
  refine Nat.card_le_card_of_surjective
    (MulAction.orbitRelQuotientLift f fun g x ↦ hG g g.2 x) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨Quotient.mk _ x, MulAction.orbitRelQuotientLift_mk x⟩

end Lift

section Rec

variable {V : MulAction.orbitRel.Quotient G X → Sort*}

variable {t : ∀ x : X, V (Quotient.mk (MulAction.orbitRel G X) x)}
  {ht : ∀ (g : G) (x : X), t (g • x) ≍ t x}

end Rec

end TauCeti

/-! ### The quotient group action on orbits of a normal subgroup -/

namespace MulAction.orbitRel.Quotient

variable {G P : Type*} [Group G] (H : Subgroup G) [MulAction G P] [H.Normal]

end MulAction.orbitRel.Quotient

namespace MulActionHom

open TauCeti

variable {G X : Type*} [Group G] [MulAction G X] {H Y : Type*} [Group H] [MulAction H Y]
  {σ : G → H}

end MulActionHom

namespace SubMulAction

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} (S : SubMulAction H X)

end SubMulAction
