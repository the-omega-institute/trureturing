/- GID: D5/S3/Combinatorics/Probability/GroupProductMarginal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/GroupProductMarginal
   mirror-E: none(waiver:finite-signed-group-product-observation)
   anchors: []
   utility: none
   digest: Group-product marginal transport, exact rectangular bar boundaries, and abelianization of literal signed measurements. -/
import D5.S3.Combinatorics.Probability.AnchoredFacetMarginal
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.GroupProductMarginal

open Finset
open D5.S3.Combinatorics.Probability.AnchoredFacetMarginal
noncomputable section

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def delta (a : X) : X → ℤ := fun x => if x = a then 1 else 0

def push (f : X → Y) (w : X → ℤ) : Y → ℤ :=
  fun y => ∑ x, if f x = y then w x else 0

def pushHom (f : X → Y) : (X → ℤ) →+ (Y → ℤ) where
  toFun := push f
  map_zero' := by ext y; simp [push]
  map_add' w v := by
    ext y
    simp only [push, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp_all

omit [Fintype Y] in
@[simp] theorem push_delta (f : X → Y) (a : X) :
    push f (delta a) = delta (f a) := by
  classical
  ext y
  unfold push delta
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ a)]
  have h : (∑ x ∈ Finset.univ.erase a, if f x = y then if x = a then (1:ℤ) else 0 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [(Finset.mem_erase.mp hx).1]
  rw [h]
  simp [eq_comm]

omit [DecidableEq X] [Fintype Y] in
theorem push_as_hom (f : X → Y) (w : X → ℤ) : push f w = pushHom f w := rfl

omit [DecidableEq X] [Fintype Y] in
theorem push_expansion (f : X → Y) (w : X → ℤ) :
    push f w = ∑ x : X, w x • delta (f x) := by
  ext y
  simp only [push, Finset.sum_apply, zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = y
  · simp [delta, h]
  · simp [delta, h, Ne.symm h]

theorem delta_expansion (w : X → ℤ) : (∑ x : X, w x • delta x) = w := by
  change (∑ x : X, w x • delta (id x)) = w
  rw [← push_expansion id w]
  ext y
  simp [push]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def left (w : G × G → ℤ) : G → ℤ := push Prod.fst w
def right (w : G × G → ℤ) : G → ℤ := push Prod.snd w
def product (w : G × G → ℤ) : G → ℤ := push (fun p => p.1 * p.2) w

def rectangle (a b : G) : G × G → ℤ :=
  delta (a,b) - delta (a,1) - delta (1,b) + delta (1,1)

def barBoundary (a b : G) : G → ℤ :=
  delta (a*b) - delta a - delta b + delta 1

@[simp] theorem left_rectangle (a b : G) : left (rectangle a b) = 0 := by
  simp only [left, rectangle, push_as_hom, map_add, map_sub]
  simp only [← push_as_hom, push_delta]
  simp

@[simp] theorem right_rectangle (a b : G) : right (rectangle a b) = 0 := by
  simp only [right, rectangle, push_as_hom, map_add, map_sub]
  simp only [← push_as_hom, push_delta]
  simp

@[simp] theorem product_rectangle (a b : G) :
    product (rectangle a b) = barBoundary a b := by
  simp only [product, rectangle, push_as_hom, map_add, map_sub]
  simp only [← push_as_hom, push_delta]
  simp [barBoundary]

def boundaryGroup : AddSubgroup (G → ℤ) :=
  AddSubgroup.closure (Set.range fun p : G × G => barBoundary p.1 p.2)

def transportKernel : AddSubgroup (G × G → ℤ) :=
  (pushHom (Y:=G) Prod.fst).ker ⊓ (pushHom (Y:=G) Prod.snd).ker

theorem rectangle_mem_transportKernel (a b : G) :
    rectangle a b ∈ transportKernel := by
  change left (rectangle a b) = 0 ∧ right (rectangle a b) = 0
  simp

theorem boundary_le_image :
    boundaryGroup (G:=G) ≤ transportKernel.map (pushHom fun p => p.1 * p.2) := by
  rw [boundaryGroup, AddSubgroup.closure_le]
  rintro _ ⟨⟨a,b⟩, rfl⟩
  exact ⟨rectangle a b, rectangle_mem_transportKernel a b, product_rectangle a b⟩

omit [DecidableEq X] in
theorem total_push (f : X → Y) (w : X → ℤ) :
    (∑ y : Y, push f w y) = ∑ x : X, w x := by
  classical
  unfold push
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [eq_comm]

theorem bar_expansion (w : G × G → ℤ) :
    (∑ p : G × G, w p • barBoundary p.1 p.2) =
      product w - left w - right w + (∑ p : G × G, w p) • delta 1 := by
  unfold barBoundary product left right
  simp only [zsmul_add, zsmul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← push_expansion]
  congr 1
  rw [push_expansion, Finset.sum_smul]

theorem image_le_boundary :
    transportKernel.map (pushHom fun p : G × G => p.1 * p.2) ≤ boundaryGroup := by
  rintro _ ⟨w, hw, rfl⟩
  have hl : left w = 0 := hw.1
  have hr : right w = 0 := hw.2
  have ht : (∑ p : G × G, w p) = 0 := by
    rw [← total_push (Y:=G) Prod.fst w]
    change (∑ y : G, left w y) = 0
    simp [hl]
  have h : (∑ p : G × G, w p • barBoundary p.1 p.2) ∈ boundaryGroup := by
    apply AddSubgroup.sum_mem
    intro p _
    have hp : barBoundary p.1 p.2 ∈ boundaryGroup := by
      apply AddSubgroup.subset_closure
      exact ⟨p,rfl⟩
    exact AddSubgroup.zsmul_mem _ hp _
  rw [bar_expansion, hl, hr, ht] at h
  simpa [product, push_as_hom] using h

theorem exact_boundary_image :
    transportKernel.map (pushHom fun p : G × G => p.1 * p.2) = boundaryGroup := by
  exact le_antisymm image_le_boundary boundary_le_image

theorem exists_zero_marginal_iff_boundary (c : G → ℤ) :
    (∃ w : G × G → ℤ, left w = 0 ∧ right w = 0 ∧ product w = c) ↔ c ∈ boundaryGroup := by
  rw [← exact_boundary_image]
  constructor
  · rintro ⟨w, hl, hr, hp⟩
    exact ⟨w, ⟨hl, hr⟩, hp⟩
  · rintro ⟨w, hw, hp⟩
    exact ⟨w, hw.1, hw.2, hp⟩

def groupMoment (w : G → ℤ) : Additive (Abelianization G) :=
  ∑ x : G, w x • Additive.ofMul (Abelianization.of x)

omit [DecidableEq X] in
theorem groupMoment_push (f : X → G) (w : X → ℤ) :
    groupMoment (push f w) = ∑ x : X, w x • Additive.ofMul (Abelianization.of (f x)) := by
  classical
  unfold groupMoment push
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (f x))]
  have h : (∑ y ∈ Finset.univ.erase (f x), (if f x = y then w x else 0) • Additive.ofMul (Abelianization.of y)) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp [Ne.symm (Finset.mem_erase.mp hy).1]
  rw [h]
  simp

theorem groupMoment_product (w : G × G → ℤ) :
    groupMoment (product w) = groupMoment (left w) + groupMoment (right w) := by
  simp only [product,left,right,groupMoment_push, map_mul]
  change (∑ x : G × G, w x • (Additive.ofMul (Abelianization.of x.1) +
      Additive.ofMul (Abelianization.of x.2))) = _
  simp [Finset.sum_add_distrib]

abbrev BoundaryQuotient (G : Type*) [Group G] [Fintype G] [DecidableEq G] :=
  (G → ℤ) ⧸ boundaryGroup

def quotientMap : (G → ℤ) →+ BoundaryQuotient G :=
  QuotientAddGroup.mk' boundaryGroup

theorem boundary_in_quotient (a b : G) : quotientMap (barBoundary a b) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply AddSubgroup.subset_closure
  exact ⟨(a,b),rfl⟩

/-- The normalized bar relations give the universal additive image of the group. -/
def groupToBoundary : G →* Multiplicative (BoundaryQuotient G) where
  toFun x := Multiplicative.ofAdd (quotientMap (delta x - delta 1))
  map_one' := by
    change quotientMap (delta (1:G) - delta 1) = 0
    simp
  map_mul' a b := by
    change quotientMap (delta (a*b) - delta 1) =
      quotientMap (delta a - delta 1) + quotientMap (delta b - delta 1)
    rw [← map_add]
    apply sub_eq_zero.mp
    rw [← map_sub]
    convert boundary_in_quotient a b using 2
    unfold barBoundary
    abel

def abelianizationToBoundary : Additive (Abelianization G) →+ BoundaryQuotient G :=
  (Abelianization.lift groupToBoundary).toAdditive

theorem abelianizationToBoundary_of (x : G) :
    abelianizationToBoundary (Additive.ofMul (Abelianization.of x)) =
      quotientMap (delta x - delta 1) := by
  change Abelianization.lift groupToBoundary (Abelianization.of x) =
    Multiplicative.ofAdd (quotientMap (delta x - delta 1))
  rw [Abelianization.lift_apply_of]
  rfl

theorem moment_in_boundary_quotient (w : G → ℤ) (ht : (∑ x : G, w x) = 0) :
    abelianizationToBoundary (groupMoment w) = quotientMap w := by
  unfold groupMoment
  simp only [map_sum, map_zsmul, abelianizationToBoundary_of]
  simp_rw [← map_zsmul]
  rw [← map_sum]
  congr 1
  simp only [zsmul_sub, Finset.sum_sub_distrib, delta_expansion]
  rw [← Finset.sum_smul, ht, zero_smul, sub_zero]

theorem groupMoment_delta (x : G) :
    groupMoment (delta x) = Additive.ofMul (Abelianization.of x) := by
  classical
  unfold groupMoment delta
  simp [ite_smul]

def groupMomentHom : (G → ℤ) →+ Additive (Abelianization G) where
  toFun := groupMoment
  map_zero' := by simp [groupMoment]
  map_add' a b := by
    simp [groupMoment, add_zsmul, Finset.sum_add_distrib]

theorem groupMoment_barBoundary (a b : G) :
    groupMoment (barBoundary a b) = 0 := by
  change groupMomentHom (barBoundary a b) = 0
  unfold barBoundary
  simp only [map_add, map_sub]
  change groupMoment (delta (a*b)) - groupMoment (delta a) -
    groupMoment (delta b) + groupMoment (delta 1) = 0
  simp only [groupMoment_delta, map_mul, map_one]
  change Additive.ofMul (Abelianization.of a) + Additive.ofMul (Abelianization.of b) -
    Additive.ofMul (Abelianization.of a) - Additive.ofMul (Abelianization.of b) + 0 = 0
  abel

theorem boundary_le_moment_kernel : boundaryGroup ≤ (groupMomentHom (G:=G)).ker := by
  rw [boundaryGroup, AddSubgroup.closure_le]
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact groupMoment_barBoundary a b

/-- For any total-zero integer residual, the actual abelianization is the complete obstruction. -/
theorem boundary_iff_abelianization_zero (w : G → ℤ) (ht : (∑ x : G, w x) = 0) :
    w ∈ boundaryGroup ↔ groupMoment w = 0 := by
  constructor
  · exact fun h => boundary_le_moment_kernel h
  · intro h
    have hq := moment_in_boundary_quotient w ht
    rw [h, map_zero] at hq
    exact (QuotientAddGroup.eq_zero_iff _).mp hq.symm


variable {Z : Type*} [Fintype Z] [DecidableEq Z]

theorem push_comp (f : X → Y) (g : Y → Z) (w : X → ℤ) :
    push g (push f w) = push (g ∘ f) w := by
  rw [push_expansion f w, push_as_hom g]
  rw [map_sum]
  simp only [map_zsmul, ← push_as_hom, push_delta]
  rw [push_expansion]
  rfl

def graphRead (p : G × G) : Fin 3 → G := ![p.1,p.2,p.1*p.2]
def graphTable (w : G × G → ℤ) : (Fin 3 → G) → ℤ := push graphRead w
def anchor : Fin 3 → G := fun _ => 1
def slot (i : Fin 3) (x : G) : Fin 3 → G := fun j => if j=i then x else 1

omit [Fintype G] [DecidableEq G] in
theorem slot_injective (i : Fin 3) : Function.Injective (slot (G:=G) i) := by
  intro x y h
  simpa [slot] using congrFun h i

omit [Fintype G] [DecidableEq G] in
theorem read_graph_singleton (i : Fin 3) (p : G × G) :
    faceRead anchor {i} (graphRead p) = slot i (graphRead p i) := by
  funext j
  by_cases h : j=i <;> simp [faceRead, slot, anchor,h]

theorem push_slot (i : Fin 3) (w : G → ℤ) (x : G) :
    push (slot i) w (slot i x) = w x := by
  simp [push, (slot_injective i).eq_iff]

/-- A literal singleton face marginal on the group multiplication graph, not an abstract proxy. -/
theorem actual_singleton_face (w : G × G → ℤ) (i : Fin 3) (x : G) :
    faceMarginal anchor {i} (graphTable w) (slot i x) =
      push (fun p => graphRead p i) w x := by
  change push (faceRead anchor {i}) (push graphRead w) (slot i x) = _
  rw [push_comp]
  have hf : faceRead (anchor (G:=G)) {i} ∘ graphRead =
      slot i ∘ (fun p => graphRead p i) := by
    funext p
    exact read_graph_singleton i p
  rw [hf, ← push_comp, push_slot]

theorem face_zero (w : G × G → ℤ) (x : G) :
    faceMarginal anchor {0} (graphTable w) (slot 0 x) = left w x := by
  simpa [graphRead,left] using actual_singleton_face w 0 x

theorem face_one (w : G × G → ℤ) (x : G) :
    faceMarginal anchor {1} (graphTable w) (slot 1 x) = right w x := by
  simpa [graphRead,right] using actual_singleton_face w 1 x

theorem face_two (w : G × G → ℤ) (x : G) :
    faceMarginal anchor {2} (graphTable w) (slot 2 x) = product w x := by
  simpa [graphRead,product] using actual_singleton_face w 2 x


def baseline (a b : G → ℤ) : G × G → ℤ :=
  (∑ x : G, a x • delta (x,1)) +
  (∑ y : G, b y • delta (1,y)) - (∑ x : G, a x) • delta (1,1)

theorem baseline_left (a b : G → ℤ) (h : (∑ x : G, a x) = ∑ x : G, b x) :
    left (baseline a b) = a := by
  unfold left baseline
  rw [push_as_hom, map_sub, map_add, map_sum, map_sum]
  simp only [map_zsmul, ← push_as_hom, push_delta]
  simp only [delta_expansion, ← Finset.sum_smul]
  rw [h, add_sub_cancel_right]

theorem baseline_right (a b : G → ℤ) :
    right (baseline a b) = b := by
  unfold right baseline
  rw [push_as_hom, map_sub, map_add, map_sum, map_sum]
  simp only [map_zsmul, ← push_as_hom, push_delta]
  simp only [delta_expansion, ← Finset.sum_smul]
  abel

omit [Group G] in
theorem total_left (w : G × G → ℤ) : (∑ x : G, left w x) = ∑ p, w p :=
  total_push Prod.fst w
omit [Group G] in
theorem total_right (w : G × G → ℤ) : (∑ x : G, right w x) = ∑ p, w p :=
  total_push Prod.snd w
theorem total_product (w : G × G → ℤ) : (∑ x : G, product w x) = ∑ p, w p :=
  total_push (fun p => p.1*p.2) w

/-- Exact signed integer completion for the two input singleton views and their ordered product. -/
theorem exact_completion (a b c : G → ℤ) :
    (∃ w : G × G → ℤ, left w = a ∧ right w = b ∧ product w = c) ↔
      ((∑ x : G, a x) = ∑ x : G, b x) ∧
      ((∑ x : G, a x) = ∑ x : G, c x) ∧
      groupMoment c = groupMoment a + groupMoment b := by
  constructor
  · rintro ⟨w, rfl, rfl, rfl⟩
    exact ⟨(total_left w).trans (total_right w).symm,
      (total_left w).trans (total_product w).symm, groupMoment_product w⟩
  · rintro ⟨hab,hac,hm⟩
    let v := baseline a b
    have hl : left v = a := baseline_left a b hab
    have hr : right v = b := baseline_right a b
    have ht : (∑ x : G, (c-product v) x) = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, total_product]
      rw [← total_left v, hl, hac, sub_self]
    have hmoment : groupMoment (c-product v) = 0 := by
      change groupMomentHom (c-product v) = 0
      rw [map_sub]
      change groupMoment c - groupMoment (product v) = 0
      rw [groupMoment_product, hl, hr, hm, sub_self]
    obtain ⟨u, hul, hur, hup⟩ := (exists_zero_marginal_iff_boundary (c-product v)).mpr
      ((boundary_iff_abelianization_zero (c-product v) ht).mpr hmoment)
    refine ⟨v+u, ?_, ?_, ?_⟩
    · unfold left
      rw [push_as_hom, map_add]
      change left v + left u = a
      simp [hl,hul]
    · unfold right
      rw [push_as_hom, map_add]
      change right v + right u = b
      simp [hr,hur]
    · unfold product
      rw [push_as_hom, map_add]
      change product v + product u = c
      rw [hup]
      abel

/-- The exact completion theorem expressed in the existing anchored observation marginal. -/
theorem actual_face_completion (a b c : G → ℤ) :
    (∃ w : G × G → ℤ,
      (∀ x, faceMarginal anchor {0} (graphTable w) (slot 0 x) = a x) ∧
      (∀ x, faceMarginal anchor {1} (graphTable w) (slot 1 x) = b x) ∧
      (∀ x, faceMarginal anchor {2} (graphTable w) (slot 2 x) = c x)) ↔
      ((∑ x : G, a x) = ∑ x : G, b x) ∧
      ((∑ x : G, a x) = ∑ x : G, c x) ∧
      groupMoment c = groupMoment a + groupMoment b := by
  rw [← exact_completion]
  simp only [face_zero, face_one, face_two, ← funext_iff]


end
end D5.S3.Combinatorics.Probability.GroupProductMarginal
