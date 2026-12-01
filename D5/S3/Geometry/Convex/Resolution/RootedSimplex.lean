/- GID: D5/S3/Geometry/Convex/Resolution/RootedSimplex
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/Resolution/RootedSimplex
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Minimal convex supports and the rooted-simplex criterion for condition (T2). -/

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Basic.Real.Basic

/-!
Minimal convex supports have positive barycentric weights. A rooted support
meeting a fibre at an external root admits vertex replacement exactly when
condition (T2) holds. The exchange lemma subdivides a simplex at its root.
Cantone, Doignon, Giarlotta and Watson, *Resolutions of Convex Geometries*,
arXiv:2103.01581v1, Problem 4.7 (journal Problem 47).
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Convex

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A point of a finite set is extreme if the other points do not generate it. -/
def extreme (A : Finset E) (r : E) : Prop :=
  r ∈ A ∧ r ∉ convexHull ℝ (↑(A.erase r) : Set E)

/-- A rooted simplex is an inclusion-minimal convex support for a root outside the support. -/
structure RootedSimplex (X : Finset E) (r : E) (C : Finset E) : Prop where
  root_mem : r ∈ X
  root_not_mem : r ∉ C
  support_subset : C ⊆ X
  support_mem : r ∈ convexHull ℝ (C : Set E)
  minimal : ∀ c ∈ C, r ∉ convexHull ℝ (↑(C.erase c) : Set E)

theorem RootedSimplex.affineIndependent {X C : Finset E} {r : E}
    (h : RootedSimplex X r C) : AffineIndependent ℝ ((↑) : C → E) := by
  by_contra hdep
  obtain ⟨c, hc⟩ := Caratheodory.mem_convexHull_erase hdep h.support_mem
  exact h.minimal c c.property hc

open scoped BigOperators in
/-- A minimal convex support gives strictly positive barycentric coordinates. -/
theorem RootedSimplex.positive_weights {X C : Finset E} {r : E}
    (h : RootedSimplex X r C) :
    ∃ w : E → ℝ, (∀ c ∈ C, 0 < w c) ∧
      ∑ c ∈ C, w c = 1 ∧ ∑ c ∈ C, w c • c = r := by
  obtain ⟨w, hnonneg, hsum, hpoint⟩ := Finset.mem_convexHull'.mp h.support_mem
  refine ⟨w, ?_, hsum, hpoint⟩
  intro c hc
  refine lt_of_le_of_ne (hnonneg c hc) ?_
  intro hzero
  apply h.minimal c hc
  refine Finset.mem_convexHull'.mpr ⟨w, fun x hx => hnonneg x (Finset.mem_of_mem_erase hx), ?_, ?_⟩
  · rwa [Finset.sum_erase _ hzero.symm]
  · rwa [Finset.sum_erase (f := fun y => w y • y) C (by rw [← hzero, zero_smul])]

theorem exists_rootedSimplex {X A : Finset E} {r : E}
    (hr : r ∈ X) (hAX : A ⊆ X) (hrA : r ∉ A) (h : r ∈ convexHull ℝ (A : Set E)) :
    ∃ C : Finset E, C ⊆ A ∧ RootedSimplex X r C := by
  let C := Caratheodory.minCardFinsetOfMemConvexHull h
  have hCA : C ⊆ A := Caratheodory.minCardFinsetOfMemConvexHull_subseteq h
  refine ⟨C, hCA, hr, fun hrC => hrA (hCA hrC), hCA.trans hAX,
    Caratheodory.mem_minCardFinsetOfMemConvexHull h, ?_⟩
  intro c hc hsmall
  have hle := Caratheodory.minCardFinsetOfMemConvexHull_card_le_card h
    (show (↑(C.erase c) : Set E) ⊆ (A : Set E) from (Finset.erase_subset c C).trans hCA)
    hsmall
  exact (not_le_of_gt (Finset.card_lt_card (Finset.erase_ssubset hc))) hle

/-- Theorem 3.11, condition (T2), on a finite affine ground set. -/
def T2 (X S : Finset E) : Prop :=
  ∀ A : Finset E, A ⊆ X → (A ∩ S).Nonempty →
    ∀ r : E, extreme A r → r ∉ S → extreme (A ∪ S) r

/-- Every support meeting the fiber at an external root uses one fiber vertex,
and that vertex may be replaced by any point of the fiber. -/
def Replacement (X S : Finset E) : Prop :=
  ∀ ⦃r : E⦄ ⦃C : Finset E⦄, RootedSimplex X r C → r ∉ S →
    (C ∩ S).Nonempty →
    ∃ s : E, C ∩ S = {s} ∧ ∀ t ∈ S, r ∈ convexHull ℝ (↑(insert t (C.erase s)) : Set E)

theorem t2_iff_replacement {X S : Finset E} (hSX : S ⊆ X) :
    T2 X S ↔ Replacement X S := by
  constructor
  · intro hT2 r C hC hrS hCS
    obtain ⟨s, hs⟩ := hCS
    obtain ⟨hsC, hsS⟩ := Finset.mem_inter.mp hs
    -- Use a set with exactly one fiber point to test (T2).
    have test (t : E) (ht : t ∈ S) : r ∈ convexHull ℝ (↑(insert t (C \ S)) : Set E) := by
      let D := insert t (C \ S)
      let A := insert r D
      have hrD : r ∉ D := by
        simp [D, Finset.mem_sdiff, hC.root_not_mem, show r ≠ t from fun e => hrS (e ▸ ht)]
      have hAX : A ⊆ X := by
        simp only [A, D, Finset.insert_subset_iff]
        exact ⟨hC.root_mem, hSX ht, (Finset.sdiff_subset (s := C)).trans hC.support_subset⟩
      have hAS : (A ∩ S).Nonempty := ⟨t, Finset.mem_inter.mpr ⟨by simp [A, D], ht⟩⟩
      have hErase : A.erase r = D := by simp [A, hrD]
      by_contra hDr
      have hrA : extreme A r := ⟨by simp [A], by rwa [hErase]⟩
      apply (hT2 A hAX hAS r hrA hrS).2
      refine convexHull_mono (s := (C : Set E)) ?_ hC.support_mem
      intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨fun e => hC.root_not_mem (e ▸ hx), ?_⟩
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_right _ hxS
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)))
    have hsingle : C ∩ S = {s} := by
      ext c
      simp only [Finset.mem_singleton]
      refine ⟨?_, fun e => e.symm ▸ hs⟩
      intro hc
      by_contra hne
      apply hC.minimal c (Finset.mem_inter.mp hc).1
      refine convexHull_mono (s := (↑(insert s (C \ S)) : Set E)) ?_ (test s hsS)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_erase.mpr ⟨Ne.symm hne, hsC⟩
      · obtain ⟨hxC, hxS⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_erase.mpr ⟨fun e => hxS (e ▸ (Finset.mem_inter.mp hc).2), hxC⟩
    refine ⟨s, hsingle, fun t ht => convexHull_mono ?_ (test t ht)⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · obtain ⟨hxC, hxS⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hxS (e ▸ hsS), hxC⟩)
  · intro hR A hAX hAS r hrA hrS
    refine ⟨Finset.mem_union_left _ hrA.1, ?_⟩
    intro hrHull
    obtain ⟨C, hCsub, hroot⟩ := exists_rootedSimplex (hAX hrA.1)
      ((Finset.erase_subset _ _).trans (Finset.union_subset hAX hSX))
      (Finset.notMem_erase r (A ∪ S)) hrHull
    by_cases hCS : (C ∩ S).Nonempty
    · obtain ⟨s, hsingle, hreplace⟩ := hR hroot hrS hCS
      obtain ⟨t, ht⟩ := hAS
      obtain ⟨htA, htS⟩ := Finset.mem_inter.mp ht
      apply hrA.2
      refine convexHull_mono (s := (↑(insert t (C.erase s)) : Set E)) ?_ (hreplace t htS)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_erase.mpr ⟨fun e => hrS (e ▸ htS), htA⟩
      · obtain ⟨hne, hxC⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxr, hxAS⟩ := Finset.mem_erase.mp (hCsub hxC)
        refine Finset.mem_erase.mpr ⟨hxr, ?_⟩
        rcases Finset.mem_union.mp hxAS with hxA | hxS
        · exact hxA
        · have hx : x ∈ C ∩ S := Finset.mem_inter.mpr ⟨hxC, hxS⟩
          rw [hsingle] at hx
          exact (hne (Finset.mem_singleton.mp hx)).elim
    · apply hrA.2
      refine convexHull_mono (s := (C : Set E)) ?_ hroot.support_mem
      intro x hx
      obtain ⟨hxr, hxAS⟩ := Finset.mem_erase.mp (hCsub hx)
      refine Finset.mem_erase.mpr ⟨hxr, ?_⟩
      rcases Finset.mem_union.mp hxAS with hxA | hxS
      · exact hxA
      · exact (hCS ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩).elim

/-- Theorem 3.11, condition (T1), on a finite affine ground set. -/
def T1 (X S : Finset E) : Prop :=
  ∀ A : Finset E, A ⊆ X → (∃ s ∈ S, extreme A s) →
    ∀ r : E, extreme (A ∩ S) r → extreme A r

/-- Every rooted simplex whose root belongs to the fiber is supported in that fiber. -/
def Internal (X S : Finset E) : Prop :=
  ∀ ⦃r : E⦄ ⦃C : Finset E⦄, RootedSimplex X r C → r ∈ S → C ⊆ S

theorem internal_implies_t1 {X S : Finset E} (hI : Internal X S) : T1 X S := by
  intro A hAX _ r hr
  obtain ⟨hrA, hrS⟩ := Finset.mem_inter.mp hr.1
  refine ⟨hrA, fun hrHull => ?_⟩
  obtain ⟨C, hCA, hroot⟩ := exists_rootedSimplex (hAX hrA)
    ((Finset.erase_subset r A).trans hAX) (Finset.notMem_erase r A) hrHull
  apply hr.2
  refine convexHull_mono (s := (C : Set E)) ?_ hroot.support_mem
  intro x hx
  obtain ⟨hxr, hxA⟩ := Finset.mem_erase.mp (hCA hx)
  exact Finset.mem_erase.mpr ⟨hxr, Finset.mem_inter.mpr ⟨hxA, hI hroot hrS hx⟩⟩

/-- Subdivision of a minimal convex support by a point in its hull.
    This is the exchange property needed in Theorem 4.3 of the paper. -/
theorem rooted_exchange {X C : Finset E} {a b : E} (hC : RootedSimplex X a C)
    (hb : b ∈ convexHull ℝ (C : Set E)) :
    ∃ t ∈ C, b ∈ convexHull ℝ (↑(insert a (C.erase t)) : Set E) := by
  obtain ⟨w, hw, hws, hwa⟩ := hC.positive_weights
  obtain ⟨v, hv, hvs, hvb⟩ := Finset.mem_convexHull'.mp hb
  have hne : C.Nonempty := by
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hws
  obtain ⟨t, ht, hmin⟩ := C.exists_min_image (fun x => v x / w x) hne
  let k := v t / w t
  have hk : 0 ≤ k := div_nonneg (hv t ht) (hw t ht).le
  let u : E → ℝ := fun x => v x - k * w x
  have hut : u t = 0 := by
    dsimp [u, k]
    rw [div_mul_cancel₀ _ (ne_of_gt (hw t ht)), sub_self]
  have hunonneg (x : E) (hx : x ∈ C) : 0 ≤ u x := by
    exact sub_nonneg.mpr ((le_div_iff₀ (hw x hx)).mp (hmin x hx))
  have husum : ∑ x ∈ C.erase t, u x = 1 - k := by
    rw [Finset.sum_erase _ hut]
    simp only [u, Finset.sum_sub_distrib, ← Finset.mul_sum, hvs, hws, mul_one]
  have hupoint : ∑ x ∈ C.erase t, u x • x = b - k • a := by
    rw [Finset.sum_erase (f := fun x => u x • x) C (show u t • t = 0 by rw [hut, zero_smul])]
    simp only [u, sub_smul, Finset.sum_sub_distrib, ← smul_smul,
      ← Finset.smul_sum, hvb, hwa]
  let f : E → ℝ := fun x => if x = a then k else u x
  have ha : a ∉ C.erase t := fun hh => hC.root_not_mem (Finset.mem_of_mem_erase hh)
  have hf (x : E) (hx : x ∈ C.erase t) : f x = u x := by
    simp [f, show x ≠ a from fun e => ha (e ▸ hx)]
  refine ⟨t, ht, Finset.mem_convexHull'.mpr ⟨f, ?_, ?_, ?_⟩⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa [f] using hk
    · rw [hf x hx]
      exact hunonneg x (Finset.mem_of_mem_erase hx)
  · rw [Finset.sum_insert ha, Finset.sum_congr rfl hf, husum]
    simp [f]
  · rw [Finset.sum_insert ha, Finset.sum_congr rfl (fun x hx => congrArg (fun z : ℝ => z • x) (hf x hx)), hupoint]
    simp [f]

end D5.S3.Geometry.Convex
