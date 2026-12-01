/- GID: D5/S3/Geometry/Convex/Resolution/Geometry
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/Resolution/Geometry
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Finite convex geometries and the anti-exchange property of finite convex hull closure. -/

import Mathlib.Analysis.Convex.Join
import Mathlib.Basic.Real.Basic

/-!
Finite convex geometries are represented by their anti-exchange closure
operators, with the intersection and upgrade properties. Finite real point
configurations give such geometries by intersecting each convex hull with
the ground set.
Cantone, Doignon, Giarlotta and Watson, *Resolutions of Convex Geometries*,
arXiv:2103.01581v1, Problem 4.7 (journal Problem 47).
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Convex

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

noncomputable def close (X A : Finset E) : Finset E := by
  classical
  exact X.filter (fun r => r ∈ convexHull ℝ (A : Set E))

@[simp] theorem mem_close {X A : Finset E} {r : E} :
    r ∈ close X A ↔ r ∈ X ∧ r ∈ convexHull ℝ (A : Set E) := by
  classical
  simp [close]

theorem close_subset (X A : Finset E) : close X A ⊆ X :=
  fun _ h => (mem_close.mp h).1

theorem subset_close {X A : Finset E} (h : A ⊆ X) : A ⊆ close X A :=
  fun _ ha => mem_close.mpr ⟨h ha, subset_convexHull ℝ _ ha⟩

theorem close_mono (X : Finset E) {A B : Finset E} (h : A ⊆ B) :
    close X A ⊆ close X B :=
  fun _ ha => mem_close.mpr ⟨(mem_close.mp ha).1, convexHull_mono h (mem_close.mp ha).2⟩

theorem close_idem (X A : Finset E) : close X (close X A) = close X A := by
  apply Finset.Subset.antisymm _ (subset_close (close_subset X A))
  intro r hr
  apply mem_close.mpr
  refine ⟨(mem_close.mp hr).1, ?_⟩
  exact convexHull_min (fun _ h => (mem_close.mp h).2) (convex_convexHull ℝ _) (mem_close.mp hr).2

theorem close_empty (X : Finset E) : close X ∅ = ∅ := by
  ext r
  simp [convexHull_empty]

/-- Finite convex geometry in its equivalent anti-exchange closure formulation. -/
structure Geometry {α : Type*} [DecidableEq α] (Y : Finset α) where
  cl : Finset α → Finset α
  bounded : ∀ A, cl A ⊆ Y
  extensive : ∀ {A}, A ⊆ Y → A ⊆ cl A
  mono : ∀ {A B}, A ⊆ B → cl A ⊆ cl B
  idem : ∀ A, cl (cl A) = cl A
  empty : cl ∅ = ∅
  antiExchange : ∀ {A x y}, A ⊆ Y → x ∈ Y → y ∈ Y →
    x ≠ y → x ∉ cl A → y ∉ cl A →
    x ∈ cl (insert y A) → y ∉ cl (insert x A)

namespace Geometry
variable {α : Type*} [DecidableEq α] {Y : Finset α} (G : Geometry Y)

def Closed (A : Finset α) : Prop := G.cl A = A

theorem closed_ground : G.Closed Y :=
  Finset.Subset.antisymm (G.bounded _) (G.extensive Finset.Subset.rfl)

theorem closed_cl (A : Finset α) : G.Closed (G.cl A) := G.idem _

theorem cl_le_closed {A C : Finset α} (hAC : A ⊆ C) (hC : G.Closed C) :
    G.cl A ⊆ C := hC ▸ G.mono hAC

theorem closed_bounds {C : Finset α} (hC : G.Closed C) : C ⊆ Y :=
  hC ▸ G.bounded C

theorem close_insert_of_mem {A : Finset α} {y : α} (hy : y ∈ G.cl A)
    (hA : A ⊆ Y) : G.cl (insert y A) = G.cl A := by
  apply Finset.Subset.antisymm _ (G.mono (Finset.subset_insert _ _))
  exact G.cl_le_closed (Finset.insert_subset hy (G.extensive hA)) (G.closed_cl _)

/-- Anti-exchange implies that an extreme point of a set remains extreme
    after taking its closure. -/
theorem extreme_stable {A : Finset α} {x : α} (hA : A ⊆ Y) (hx : x ∈ A)
    (he : x ∉ G.cl (A.erase x)) : x ∉ G.cl ((G.cl A).erase x) := by
  have hxY := hA hx
  let B := A.erase x
  have hB : B ⊆ Y := (Finset.erase_subset x A).trans hA
  have hgen : insert x B = A := Finset.insert_erase hx
  have aux (T : Finset α) (hT : T ⊆ (G.cl A).erase x) :
      x ∉ G.cl (B ∪ T) := by
    induction T using Finset.induction_on with
    | empty => simpa [B] using he
    | @insert y T hy ih =>
      have hyC := hT (Finset.mem_insert_self y T)
      have hT' : T ⊆ (G.cl A).erase x := (Finset.subset_insert _ _).trans hT
      have hD : B ∪ T ⊆ Y := Finset.union_subset hB
        (hT'.trans ((Finset.erase_subset _ _).trans (G.bounded A)))
      have hnot := ih hT'
      have hyx := (Finset.mem_erase.mp hyC).1
      have hyY := G.bounded A (Finset.mem_of_mem_erase hyC)
      have hyH : y ∈ G.cl (insert x (B ∪ T)) := by
        apply G.mono _ (Finset.mem_of_mem_erase hyC)
        rw [← hgen]
        exact Finset.insert_subset (Finset.mem_insert_self _ _)
          (Finset.subset_insert _ _ |>.trans (by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)))
      have heq : B ∪ insert y T = insert y (B ∪ T) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [heq]
      by_cases hyD : y ∈ G.cl (B ∪ T)
      · rw [G.close_insert_of_mem hyD hD]
        exact hnot
      · exact G.antiExchange hD hyY hxY hyx hyD hnot hyH
  exact fun h => aux ((G.cl A).erase x) Finset.Subset.rfl
    (G.mono Finset.subset_union_right h)

end Geometry

private theorem hull_insert_repr {A : Finset E} {x y : E}
    (hA : A.Nonempty) (hy : y ∈ convexHull ℝ (↑(insert x A) : Set E)) :
    ∃ v ∈ convexHull ℝ (A : Set E), ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • x + b • v = y := by
  rw [Finset.coe_insert, convexHull_insert (show (A : Set E).Nonempty from hA),
    convexJoin_singleton_left] at hy
  simp only [Set.mem_iUnion] at hy
  obtain ⟨v, hv, hseg⟩ := hy
  exact ⟨v, hv, hseg⟩

private theorem affine_anti_exchange {X A : Finset E} {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (hxA : x ∉ close X A) (hyA : y ∉ close X A)
    (hxH : x ∈ close X (insert y A)) : y ∉ close X (insert x A) := by
  intro hyH
  have hxnot : x ∉ convexHull ℝ (A : Set E) := fun h => hxA (mem_close.mpr ⟨hx, h⟩)
  have hynot : y ∉ convexHull ℝ (A : Set E) := fun h => hyA (mem_close.mpr ⟨hy, h⟩)
  by_cases ha : A.Nonempty
  · obtain ⟨u, hu, a, b, ha0, hb0, hab, hxu⟩ := hull_insert_repr ha (mem_close.mp hxH).2
    obtain ⟨v, hv, c, d, hc0, hd0, hcd, hyv⟩ := hull_insert_repr ha (mem_close.mp hyH).2
    have hb : 0 < b := by
      apply lt_of_le_of_ne hb0
      intro hz
      have ha1 : a = 1 := by simpa [← hz] using hab
      apply hne
      simpa [← hz, ha1] using hxu.symm
    have hd : 0 < d := by
      apply lt_of_le_of_ne hd0
      intro hz
      have hc1 : c = 1 := by simpa [← hz] using hcd
      apply hne.symm
      simpa [← hz, hc1] using hyv.symm
    let k := a * d + b
    have hk : 0 < k := add_pos_of_nonneg_of_pos (mul_nonneg ha0 hd0) hb
    have hk1 : a*c + k = 1 := by
      calc
        a*c + k = a*(c+d)+b := by dsimp [k]; ring
        _ = 1 := by rw [hcd, mul_one, hab]
    have hs : k • x = (a*d) • v + b • u := by
      have hh : (a*c) • x + ((a*d) • v + b • u) = x := by
        calc
          _ = a • (c • x + d • v) + b • u := by module
          _ = x := by rw [hyv, hxu]
      have hh' : (a*c) • x + k • x = x := by rw [← add_smul, hk1, one_smul]
      exact add_left_cancel (hh'.trans hh.symm)
    have hweights : a*d/k + b/k = 1 := by
      rw [← add_div]
      exact div_self (ne_of_gt hk)
    have hh := (convex_convexHull ℝ (A : Set E)) hv hu
      (div_nonneg (mul_nonneg ha0 hd0) hk.le) (div_nonneg hb0 hk.le) hweights
    apply hxnot
    convert hh using 1
    calc
      x = k⁻¹ • (k • x) := (inv_smul_smul₀ (ne_of_gt hk) _).symm
      _ = (a*d/k) • v + (b/k) • u := by rw [hs, smul_add, smul_smul, smul_smul]; congr 1 <;> rw [div_eq_mul_inv, mul_comm]
  · have ha0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    apply hne
    simpa [ha0] using (mem_close.mp hxH).2

/-- The finite convex hull closure is a genuine finite convex geometry. -/
noncomputable def affineGeometry (X : Finset E) : Geometry X where
  cl := close X
  bounded := close_subset X
  extensive := subset_close
  mono := close_mono X
  idem := close_idem X
  empty := close_empty X
  antiExchange := fun _ hx hy hne hxA hyA hh => affine_anti_exchange hx hy hne hxA hyA hh

namespace Geometry
variable {α : Type*} [DecidableEq α] {Y : Finset α} (G : Geometry Y)

/-- The intersection axiom of Definition 2.1. -/
theorem closed_inter {C D : Finset α} (hC : G.Closed C) (hD : G.Closed D) :
    G.Closed (C ∩ D) := by
  apply Finset.Subset.antisymm _ (G.extensive (Finset.inter_subset_left.trans (G.closed_bounds hC)))
  exact Finset.subset_inter (G.cl_le_closed Finset.inter_subset_left hC)
    (G.cl_le_closed Finset.inter_subset_right hD)

/-- The upgrade axiom of Definition 2.1, derived from anti-exchange. -/
theorem closed_upgrade {C : Finset α} (hC : G.Closed C) (hproper : C ≠ Y) :
    ∃ x ∈ Y \ C, G.Closed (insert x C) := by
  have hCY := G.closed_bounds hC
  have hne : (Y \ C).Nonempty := by
    by_contra hn
    apply hproper
    apply Finset.Subset.antisymm hCY
    intro x hx
    by_contra hxc
    exact hn ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxc⟩⟩
  obtain ⟨x, hx, hmin⟩ := (Y \ C).exists_min_image
    (fun x => (G.cl (insert x C)).card) hne
  obtain ⟨hxY, hxC⟩ := Finset.mem_sdiff.mp hx
  refine ⟨x, hx, Finset.Subset.antisymm ?_ (G.extensive (Finset.insert_subset hxY hCY))⟩
  intro y hy
  by_contra hyn
  have hyC : y ∉ C := fun h => hyn (Finset.mem_insert_of_mem h)
  have hyx : y ≠ x := fun e => hyn (Finset.mem_insert.mpr (Or.inl e))
  have hyY := G.bounded _ hy
  have hxcl : x ∉ G.cl C := by change G.cl C = C at hC; rwa [hC]
  have hycl : y ∉ G.cl C := by change G.cl C = C at hC; rwa [hC]
  have hno := G.antiExchange hCY hyY hxY hyx hycl hxcl hy
  have hs : G.cl (insert y C) ⊆ G.cl (insert x C) :=
    G.cl_le_closed (Finset.insert_subset hy
      ((Finset.subset_insert x C).trans (G.extensive (Finset.insert_subset hxY hCY)))) (G.closed_cl _)
  have hlt : (G.cl (insert y C)).card < (G.cl (insert x C)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hs, ?_⟩
    intro eq
    apply hno
    rw [eq]
    exact G.extensive (Finset.insert_subset hxY hCY) (Finset.mem_insert_self _ _)
  exact (not_le_of_gt hlt) (hmin y (Finset.mem_sdiff.mpr ⟨hyY, hyC⟩))

end Geometry

/-- The upgrade axiom also implies anti-exchange for a finite closure operator.
    Thus the abstract base can use the closed-set formulation of Definition 2.1. -/
noncomputable def Geometry.ofUpgrade {α : Type*} [DecidableEq α] {Y : Finset α}
    (cl : Finset α → Finset α) (bounded : ∀ A, cl A ⊆ Y)
    (extensive : ∀ {A}, A ⊆ Y → A ⊆ cl A)
    (mono : ∀ {A B}, A ⊆ B → cl A ⊆ cl B)
    (idem : ∀ A, cl (cl A) = cl A) (empty : cl ∅ = ∅)
    (upgrade : ∀ C, cl C = C → C ≠ Y → ∃ z ∈ Y \ C, cl (insert z C) = insert z C) :
    Geometry Y where
  cl := cl
  bounded := bounded
  extensive := extensive
  mono := mono
  idem := idem
  empty := empty
  antiExchange := by
    classical
    intro A x y hA hxY hyY hne hx hy hxH hyH
    let candidates := Y.powerset.filter
      (fun C => cl C = C ∧ A ⊆ C ∧ x ∉ C ∧ y ∉ C)
    have hne' : candidates.Nonempty := ⟨cl A, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (bounded _), idem _, extensive hA, hx, hy⟩⟩
    obtain ⟨C, hC, hmax⟩ := candidates.exists_max_image Finset.card hne'
    obtain ⟨hCY, hclosed, hAC, hxc, hyc⟩ := Finset.mem_filter.mp hC
    have hproper : C ≠ Y := fun h => hxc (h.symm ▸ hxY)
    obtain ⟨z, hz, hzcl⟩ := upgrade C hclosed hproper
    obtain ⟨hzY, hzC⟩ := Finset.mem_sdiff.mp hz
    have hzx : z ≠ x := by
      intro eq
      subst z
      have h := mono (Finset.insert_subset (Finset.mem_insert_self x C)
        (hAC.trans (Finset.subset_insert x C))) hyH
      rw [hzcl] at h
      rcases Finset.mem_insert.mp h with h | h
      · exact hne h.symm
      · exact hyc h
    have hzy : z ≠ y := by
      intro eq
      subst z
      have h := mono (Finset.insert_subset (Finset.mem_insert_self y C)
        (hAC.trans (Finset.subset_insert y C))) hxH
      rw [hzcl] at h
      rcases Finset.mem_insert.mp h with h | h
      · exact hne h
      · exact hxc h
    have hmem : insert z C ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset hzY (Finset.mem_powerset.mp hCY)), hzcl,
        hAC.trans (Finset.subset_insert z C),
        by simp [Ne.symm hzx, hxc], by simp [Ne.symm hzy, hyc]⟩
    have h := hmax _ hmem
    rw [Finset.card_insert_of_notMem hzC] at h
    omega

end D5.S3.Geometry.Convex
