/- GID: D5/S3/Combinatorics/Probability/BothOrderGroupMarginal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/BothOrderGroupMarginal
   mirror-E: none(waiver:finite-signed-both-order-group-product-observation)
   anchors: []
   utility: none
   digest: Exact signed both-order group product completion by paired bar boundaries and genuine four-slot observation attachment. -/
import D5.S3.Combinatorics.Probability.GroupProductMarginal
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open Finset
open D5.S3.Combinatorics.Probability.AnchoredFacetMarginal
open D5.S3.Combinatorics.Probability.GroupProductMarginal
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def reverseProduct (w : G × G → ℤ) : G → ℤ :=
  push (fun p => p.2 * p.1) w

def bothProduct : (G × G → ℤ) →+ ((G → ℤ) × (G → ℤ)) :=
  (pushHom fun p : G × G => p.1 * p.2).prod (pushHom fun p : G × G => p.2 * p.1)

theorem bothProduct_apply (w : G × G → ℤ) :
    bothProduct w = (product w, reverseProduct w) := rfl

def pairedBoundary (a b : G) : (G → ℤ) × (G → ℤ) :=
  (barBoundary a b, barBoundary b a)

def pairedBoundaryGroup : AddSubgroup ((G → ℤ) × (G → ℤ)) :=
  AddSubgroup.closure (Set.range fun p : G × G => pairedBoundary p.1 p.2)

@[simp] theorem reverse_rectangle (a b : G) :
    reverseProduct (rectangle a b) = barBoundary b a := by
  simp only [reverseProduct, rectangle, push_as_hom, map_add, map_sub]
  simp only [← push_as_hom, push_delta]
  simp [barBoundary]
  abel

theorem both_rectangle (a b : G) :
    bothProduct (rectangle a b) = pairedBoundary a b := by
  simp [bothProduct_apply, pairedBoundary, product_rectangle]

theorem pairedBoundary_le_image :
    pairedBoundaryGroup (G:=G) ≤ transportKernel.map bothProduct := by
  rw [pairedBoundaryGroup, AddSubgroup.closure_le]
  rintro _ ⟨⟨a,b⟩, rfl⟩
  exact ⟨rectangle a b, rectangle_mem_transportKernel a b, both_rectangle a b⟩

theorem reverse_bar_expansion (w : G × G → ℤ) :
    (∑ p : G × G, w p • barBoundary p.2 p.1) =
      reverseProduct w - right w - left w + (∑ p : G × G, w p) • delta 1 := by
  unfold barBoundary reverseProduct left right
  simp only [zsmul_add, zsmul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← push_expansion]
  congr 1
  rw [push_expansion, Finset.sum_smul]

theorem paired_image_le_boundary :
    transportKernel.map bothProduct ≤ pairedBoundaryGroup (G:=G) := by
  rintro _ ⟨w, hw, rfl⟩
  have hl : left w = 0 := hw.1
  have hr : right w = 0 := hw.2
  have ht : (∑ p : G × G, w p) = 0 := by
    rw [← total_left w]
    simp [hl]
  have hmem : (∑ p : G × G, w p • pairedBoundary p.1 p.2) ∈ pairedBoundaryGroup := by
    apply AddSubgroup.sum_mem
    intro p _
    have hp : pairedBoundary p.1 p.2 ∈ pairedBoundaryGroup := by
      apply AddSubgroup.subset_closure
      exact ⟨p,rfl⟩
    exact AddSubgroup.zsmul_mem _ hp _
  have he : (∑ p : G × G, w p • pairedBoundary p.1 p.2) = bothProduct w := by
    rw [bothProduct_apply]
    apply Prod.ext
    · change (AddMonoidHom.fst (G → ℤ) (G → ℤ)) (∑ p : G × G, w p • pairedBoundary p.1 p.2) = product w
      rw [map_sum]
      simp only [map_zsmul, pairedBoundary]
      change (∑ p : G × G, w p • barBoundary p.1 p.2) = product w
      rw [bar_expansion, hl, hr, ht]
      simp
    · change (AddMonoidHom.snd (G → ℤ) (G → ℤ)) (∑ p : G × G, w p • pairedBoundary p.1 p.2) = reverseProduct w
      rw [map_sum]
      simp only [map_zsmul, pairedBoundary]
      change (∑ p : G × G, w p • barBoundary p.2 p.1) = reverseProduct w
      rw [reverse_bar_expansion, hr, hl, ht]
      simp
  rw [← he]
  exact hmem

theorem exact_paired_boundary_image :
    transportKernel.map bothProduct = pairedBoundaryGroup (G:=G) :=
  le_antisymm paired_image_le_boundary pairedBoundary_le_image

/-- The complete both-order residual condition for any finite group. -/
theorem exists_zero_marginal_iff_paired_boundary (c d : G → ℤ) :
    (∃ w : G × G → ℤ, left w = 0 ∧ right w = 0 ∧ product w = c ∧ reverseProduct w = d) ↔
      (c,d) ∈ pairedBoundaryGroup := by
  rw [← exact_paired_boundary_image]
  constructor
  · rintro ⟨w, hl, hr, hc, hd⟩
    exact ⟨w, ⟨hl,hr⟩, by rw [bothProduct_apply,hc,hd]⟩
  · rintro ⟨w, hw, hp⟩
    rw [bothProduct_apply] at hp
    exact ⟨w, hw.1, hw.2, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- The exact extra obstruction when both noncommutative product orders are supplied. -/
theorem exact_both_completion (a b c d : G → ℤ) :
    (∃ w : G × G → ℤ, left w = a ∧ right w = b ∧ product w = c ∧ reverseProduct w = d) ↔
      ((∑ x : G, a x) = ∑ x : G, b x) ∧
      (c - product (baseline a b), d - reverseProduct (baseline a b)) ∈ pairedBoundaryGroup := by
  constructor
  · rintro ⟨w, hl, hr, hc, hd⟩
    have htot : (∑ x : G, a x) = ∑ x : G, b x := by
      rw [← hl, ← hr, total_left, total_right]
    refine ⟨htot, (exists_zero_marginal_iff_paired_boundary _ _).mp ?_⟩
    refine ⟨w - baseline a b, ?_, ?_, ?_, ?_⟩
    · unfold left
      rw [push_as_hom, map_sub]
      change left w - left (baseline a b) = 0
      rw [hl, baseline_left a b htot, sub_self]
    · unfold right
      rw [push_as_hom, map_sub]
      change right w - right (baseline a b) = 0
      rw [hr, baseline_right, sub_self]
    · unfold product
      rw [push_as_hom, map_sub]
      change product w - product (baseline a b) = c - product (baseline a b)
      rw [hc]
    · unfold reverseProduct
      rw [push_as_hom, map_sub]
      change reverseProduct w - reverseProduct (baseline a b) = d - reverseProduct (baseline a b)
      rw [hd]
  · rintro ⟨htot,hmem⟩
    obtain ⟨u, hul, hur, hup, hurp⟩ := (exists_zero_marginal_iff_paired_boundary _ _).mpr hmem
    refine ⟨baseline a b + u, ?_, ?_, ?_, ?_⟩
    · unfold left
      rw [push_as_hom, map_add]
      change left (baseline a b) + left u = a
      simp [baseline_left a b htot,hul]
    · unfold right
      rw [push_as_hom, map_add]
      change right (baseline a b) + right u = b
      simp [baseline_right,hur]
    · unfold product
      rw [push_as_hom, map_add]
      change product (baseline a b) + product u = c
      rw [hup]
      abel
    · unfold reverseProduct
      rw [push_as_hom, map_add]
      change reverseProduct (baseline a b) + reverseProduct u = d
      rw [hurp]
      abel

def graphRead4 (p : G × G) : Fin 4 → G := ![p.1,p.2,p.1*p.2,p.2*p.1]
def graphTable4 (w : G × G → ℤ) : (Fin 4 → G) → ℤ := push graphRead4 w
def anchor4 : Fin 4 → G := fun _ => 1
def slot4 (i : Fin 4) (x : G) : Fin 4 → G := fun j => if j=i then x else 1

omit [Fintype G] [DecidableEq G] in
theorem slot4_injective (i : Fin 4) : Function.Injective (slot4 (G:=G) i) := by
  intro x y h
  simpa [slot4] using congrFun h i

omit [Fintype G] [DecidableEq G] in
theorem read_graph4_singleton (i : Fin 4) (p : G × G) :
    faceRead anchor4 {i} (graphRead4 p) = slot4 i (graphRead4 p i) := by
  funext j
  by_cases h : j=i <;> simp [faceRead,slot4,anchor4,h]

theorem push_slot4 (i : Fin 4) (w : G → ℤ) (x : G) :
    push (slot4 i) w (slot4 i x) = w x := by
  simp [push,(slot4_injective i).eq_iff]

theorem actual_singleton_face4 (w : G × G → ℤ) (i : Fin 4) (x : G) :
    faceMarginal anchor4 {i} (graphTable4 w) (slot4 i x) =
      push (fun p => graphRead4 p i) w x := by
  change push (faceRead anchor4 {i}) (push graphRead4 w) (slot4 i x) = _
  rw [push_comp]
  have hf : faceRead (anchor4 (G:=G)) {i} ∘ graphRead4 =
      slot4 i ∘ (fun p => graphRead4 p i) := by
    funext p
    exact read_graph4_singleton i p
  rw [hf,← push_comp,push_slot4]

theorem face4_zero (w : G × G → ℤ) (x : G) :
    faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 x) = left w x := by
  simpa [graphRead4,left] using actual_singleton_face4 w 0 x
theorem face4_one (w : G × G → ℤ) (x : G) :
    faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 x) = right w x := by
  simpa [graphRead4,right] using actual_singleton_face4 w 1 x
theorem face4_two (w : G × G → ℤ) (x : G) :
    faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 x) = product w x := by
  simpa [graphRead4,product] using actual_singleton_face4 w 2 x
theorem face4_three (w : G × G → ℤ) (x : G) :
    faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 x) = reverseProduct w x := by
  simpa [graphRead4,reverseProduct] using actual_singleton_face4 w 3 x

theorem actual_face4_completion (a b c d : G → ℤ) :
    (∃ w : G × G → ℤ,
      (∀ x, faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 x) = a x) ∧
      (∀ x, faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 x) = b x) ∧
      (∀ x, faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 x) = c x) ∧
      (∀ x, faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 x) = d x)) ↔
      ((∑ x : G, a x) = ∑ x : G, b x) ∧
      (c - product (baseline a b), d - reverseProduct (baseline a b)) ∈ pairedBoundaryGroup := by
  rw [← exact_both_completion]
  simp only [face4_zero,face4_one,face4_two,face4_three,← funext_iff]

variable {A : Type*} [AddCommGroup A]
def moment (U : G → A) (w : G → ℤ) : A := ∑ g : G, w g • U g

variable {X : Type*} [Fintype X]
omit [Group G] in
theorem moment_push (U : G → A) (f : X → G) (w : X → ℤ) :
    moment U (push f w) = ∑ x : X, w x • U (f x) := by
  classical
  unfold moment push
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (f x))]
  have h : (∑ y ∈ Finset.univ.erase (f x), (if f x = y then w x else 0) • U y) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp [Ne.symm (Finset.mem_erase.mp hy).1]
  rw [h]
  simp

def omega (U K : G → A) (a b c d : G → ℤ) : A :=
  - moment U a - moment U b + moment (fun g => U g-K g) c + moment K d

/-- Any concrete class-2 or other order-sensitive obstruction satisfying this literal
pointwise relation annihilates every actual signed four-product observation. -/
theorem omega_zero (U K : G → A)
    (h : ∀ x y : G, U (x*y)-U x-U y = K (x*y)-K (y*x)) (w : G × G → ℤ) :
    omega U K (left w) (right w) (product w) (reverseProduct w) = 0 := by
  unfold omega left right product reverseProduct
  simp only [moment_push]
  have hp : ∀ p : G × G, U (p.1*p.2)-K (p.1*p.2) = U p.1 + U p.2 - K (p.2*p.1) := by
    intro p
    calc
      _ = (U (p.1*p.2)-U p.1-U p.2) + U p.1 + U p.2 - K (p.1*p.2) := by abel
      _ = _ := by rw [h]; abel
  simp only [hp, zsmul_add,zsmul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

theorem actual_face4_omega_zero (U K : G → A)
    (h : ∀ x y : G, U (x*y)-U x-U y = K (x*y)-K (y*x)) (w : G × G → ℤ) :
    omega U K
      (fun x => faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 x))
      (fun x => faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 x))
      (fun x => faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 x))
      (fun x => faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 x)) = 0 := by
  simp only [face4_zero,face4_one,face4_two,face4_three]
  exact omega_zero U K h w

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Any conjugacy-invariant readout agrees for the two ordered products. -/
theorem product_readout_eq (f : G → Y) (h : ∀ x y : G, f (x*y) = f (y*x))
    (w : G × G → ℤ) : push f (product w) = push f (reverseProduct w) := by
  unfold product reverseProduct
  rw [push_comp,push_comp]
  congr 1
  funext p
  exact h p.1 p.2

abbrev PairedQuotient (G : Type*) [Group G] [Fintype G] [DecidableEq G] :=
  ((G → ℤ) × (G → ℤ)) ⧸ pairedBoundaryGroup

def pairedQuotientMap : ((G → ℤ) × (G → ℤ)) →+ PairedQuotient G :=
  QuotientAddGroup.mk' pairedBoundaryGroup

def universalU (g : G) : PairedQuotient G :=
  pairedQuotientMap (delta g-delta 1, delta g-delta 1)
def universalK (g : G) : PairedQuotient G :=
  pairedQuotientMap (0,delta g-delta 1)

theorem pairedBoundary_quotient_zero (a b : G) :
    pairedQuotientMap (pairedBoundary a b) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply AddSubgroup.subset_closure
  exact ⟨(a,b),rfl⟩

theorem universal_relation (x y : G) :
    universalU (x*y)-universalU x-universalU y =
      universalK (x*y)-universalK (y*x) := by
  unfold universalU universalK
  rw [← map_sub, ← map_sub, ← map_sub]
  apply sub_eq_zero.mp
  rw [← map_sub]
  convert pairedBoundary_quotient_zero x y using 2
  apply Prod.ext
  · change (delta (x*y)-delta 1)-(delta x-delta 1)-(delta y-delta 1)-(0-0) =
      barBoundary x y
    unfold barBoundary
    abel
  · change (delta (x*y)-delta 1)-(delta x-delta 1)-(delta y-delta 1)-
      ((delta (x*y)-delta 1)-(delta (y*x)-delta 1)) = barBoundary y x
    unfold barBoundary
    abel

theorem baseline_product (a b : G → ℤ) :
    product (baseline a b) = a+b-(∑ x : G, a x) • delta 1 := by
  unfold product baseline
  rw [push_as_hom,map_sub,map_add,map_sum,map_sum]
  simp only [map_zsmul,← push_as_hom,push_delta]
  simp only [mul_one,one_mul,delta_expansion]

theorem baseline_reverse (a b : G → ℤ) :
    reverseProduct (baseline a b) = a+b-(∑ x : G, a x) • delta 1 := by
  unfold reverseProduct baseline
  rw [push_as_hom,map_sub,map_add,map_sum,map_sum]
  simp only [map_zsmul,← push_as_hom,push_delta]
  simp only [mul_one,one_mul,delta_expansion]

theorem total_reverse (w : G × G → ℤ) : (∑ x : G, reverseProduct w x) = ∑ p, w p :=
  total_push (fun p => p.2*p.1) w

theorem moment_sub (U : G → A) (a b : G → ℤ) :
    moment U (a-b) = moment U a-moment U b := by
  simp only [moment,Pi.sub_apply,sub_eq_add_neg,add_zsmul,neg_zsmul,Finset.sum_add_distrib,Finset.sum_neg_distrib]

theorem universal_moment_K (w : G → ℤ) (ht : (∑ g : G, w g)=0) :
    moment universalK w = pairedQuotientMap (0,w) := by
  unfold moment universalK
  simp_rw [← map_zsmul]
  rw [← map_sum]
  congr 1
  apply Prod.ext
  · change (∑ g : G, w g • ((0:G → ℤ),delta g-delta 1)).1 = 0
    change (AddMonoidHom.fst (G → ℤ) (G → ℤ)) (∑ g : G, w g • ((0:G → ℤ),delta g-delta 1)) = 0
    rw [map_sum]
    simp only [map_zsmul]
    change (∑ g : G, w g • (0:G → ℤ)) = 0
    simp
  · change (AddMonoidHom.snd (G → ℤ) (G → ℤ)) (∑ g : G, w g • ((0:G → ℤ),delta g-delta 1)) = w
    rw [map_sum]
    simp only [map_zsmul]
    change (∑ g : G, w g • (delta g-delta 1)) = w
    simp only [zsmul_sub,Finset.sum_sub_distrib,delta_expansion]
    rw [← Finset.sum_smul,ht,zero_smul,sub_zero]

theorem universal_U_sub_K (g : G) :
    universalU g-universalK g = pairedQuotientMap (delta g-delta 1,0) := by
  unfold universalU universalK
  rw [← map_sub]
  congr 1
  apply Prod.ext <;> simp

theorem universal_moment_UK (w : G → ℤ) (ht : (∑ g : G, w g)=0) :
    moment (fun g => universalU g-universalK g) w = pairedQuotientMap (w,0) := by
  unfold moment
  simp only [universal_U_sub_K]
  simp_rw [← map_zsmul]
  rw [← map_sum]
  congr 1
  apply Prod.ext
  · change (AddMonoidHom.fst (G → ℤ) (G → ℤ)) (∑ g : G, w g • (delta g-delta 1,(0:G → ℤ))) = w
    rw [map_sum]
    simp only [map_zsmul]
    change (∑ g : G, w g • (delta g-delta 1)) = w
    simp only [zsmul_sub,Finset.sum_sub_distrib,delta_expansion]
    rw [← Finset.sum_smul,ht,zero_smul,sub_zero]
  · change (AddMonoidHom.snd (G → ℤ) (G → ℤ)) (∑ g : G, w g • (delta g-delta 1,(0:G → ℤ))) = 0
    rw [map_sum]
    simp only [map_zsmul]
    change (∑ g : G, w g • (0:G → ℤ)) = 0
    simp

/-- The universal obstruction is exactly the paired residual quotient, not just a necessary test. -/
theorem universal_omega_eq (a b c d : G → ℤ)
    (hab : (∑ g : G, a g)=∑ g : G, b g)
    (hac : (∑ g : G, a g)=∑ g : G, c g)
    (had : (∑ g : G, a g)=∑ g : G, d g) :
    omega universalU universalK a b c d =
      pairedQuotientMap (c-product (baseline a b),d-reverseProduct (baseline a b)) := by
  let v := baseline a b
  have hl : left v = a := baseline_left a b hab
  have hr : right v = b := baseline_right a b
  have hzero := omega_zero universalU universalK universal_relation v
  rw [hl,hr] at hzero
  have htc : (∑ g : G, (c-product v) g)=0 := by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,total_product]
    rw [← total_left v,hl,hac,sub_self]
  have htd : (∑ g : G, (d-reverseProduct v) g)=0 := by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,total_reverse]
    rw [← total_left v,hl,had,sub_self]
  change omega universalU universalK a b c d =
    pairedQuotientMap (c-product v,d-reverseProduct v)
  have hs : (c-product v,d-reverseProduct v) = (c-product v,0)+(0,d-reverseProduct v) := by simp
  rw [hs,map_add,← universal_moment_UK _ htc,← universal_moment_K _ htd,
    moment_sub,moment_sub]
  unfold omega at hzero ⊢
  calc
    _ = (moment (fun g => universalU g-universalK g) c -
      moment (fun g => universalU g-universalK g) (product v) +
      (moment universalK d - moment universalK (reverseProduct v))) +
      (-moment universalU a - moment universalU b +
      moment (fun g => universalU g-universalK g) (product v) +
      moment universalK (reverseProduct v)) := by abel
    _ = _ := by rw [hzero,add_zero]

/-- Exact universal normalized group-valued criterion under common totals. -/
theorem actual_face4_universal_iff (a b c d : G → ℤ)
    (hab : (∑ g : G, a g)=∑ g : G, b g)
    (hac : (∑ g : G, a g)=∑ g : G, c g)
    (had : (∑ g : G, a g)=∑ g : G, d g) :
    (∃ w : G × G → ℤ,
      (∀ x, faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 x) = a x) ∧
      (∀ x, faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 x) = b x) ∧
      (∀ x, faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 x) = c x) ∧
      (∀ x, faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 x) = d x)) ↔
      omega universalU universalK a b c d = 0 := by
  rw [actual_face4_completion,universal_omega_eq a b c d hab hac had, and_iff_right hab]
  exact (QuotientAddGroup.eq_zero_iff _).symm


end
end D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
