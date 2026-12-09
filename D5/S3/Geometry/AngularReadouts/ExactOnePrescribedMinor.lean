/- GID: D5/S3/Geometry/AngularReadouts/ExactOnePrescribedMinor
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOnePrescribedMinor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Distinct prescribed rows with distinct target columns contribute their product times the sum of matchings between the two unused index sets. -/
import D5.S3.Geometry.AngularReadouts.ExactOneMatchingWeights

namespace D5.S3.Geometry.AngularReadouts.ExactOnePrescribedMinor
open Finset Equiv
set_option autoImplicit false
variable {α ι R : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [CommSemiring R]

abbrev Free (f : ι → α) := {x : α // ∀ i, f i≠x}

noncomputable def completion (row col : ι → α) (B : Matrix α α R) :=
  ∑ e : Free col ≃ Free row, ∏ j : Free col, B (e j) j

private noncomputable def partition (f : ι → α) (inj : Function.Injective f) : (ι ⊕ Free f) ≃ α :=
  Equiv.ofBijective (Sum.elim f Subtype.val) (by
    constructor
    · rintro (i|x) (j|y) h
      · exact congrArg Sum.inl (inj h)
      · exact False.elim (y.property i h)
      · exact False.elim (x.property j h.symm)
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro a
      by_cases old : ∃ i, f i=a
      · obtain ⟨i,rfl⟩ := old; exact ⟨.inl i,rfl⟩
      · exact ⟨.inr ⟨a,by simpa using old⟩,rfl⟩)

private noncomputable def extend (row col : ι → α) (hr : Function.Injective row) (hc : Function.Injective col)
    (e : Free col ≃ Free row) : Perm α :=
  ((partition col hc).symm.trans (Equiv.sumCongr (Equiv.refl _) e)).trans (partition row hr)

omit [Fintype α] [DecidableEq ι] in
private theorem at_fixed (row col : ι → α) (hr : Function.Injective row) (hc : Function.Injective col)
    (e : Free col ≃ Free row) (i) : extend row col hr hc e (col i)=row i := by
  change (partition row hr) ((Equiv.sumCongr (Equiv.refl _) e)
    ((partition col hc).symm ((partition col hc) (.inl i))))=_
  rw [Equiv.symm_apply_apply]; rfl

omit [Fintype α] [DecidableEq ι] in
private theorem at_free (row col : ι → α) (hr : Function.Injective row) (hc : Function.Injective col)
    (e : Free col ≃ Free row) (j : Free col) : extend row col hr hc e j=(e j).val := by
  change (partition row hr) ((Equiv.sumCongr (Equiv.refl _) e)
    ((partition col hc).symm ((partition col hc) (.inr j))))=_
  rw [Equiv.symm_apply_apply]; rfl

omit [DecidableEq ι] in
theorem prescribed (A B : Matrix α α R) (row col : ι → α) (hr : Function.Injective row) (hc : Function.Injective col)
    (w : ι → R) (forced : ∀ i j, A (row i) j=if j=col i then w i else 0)
    (rest : ∀ (x : Free row) (j : Free col), A x j=B x j) :
    A.permanent=(∏ i, w i)*completion row col B := by
  classical
  let φ : (Free col ≃ Free row) ↪ Perm α := ⟨extend row col hr hc,by
    intro e d h
    exact Equiv.ext (fun j => Subtype.ext ((at_free row col hr hc e j).symm.trans
      ((Equiv.congr_fun h j.val).trans (at_free row col hr hc d j))))⟩
  let F (σ : Perm α) := ∏ j, A (σ j) j
  have restrict : (∑ σ∈univ.map φ, F σ)=∑ σ, F σ := by
    apply sum_subset (subset_univ _)
    intro σ _ out
    by_contra nz
    have fixed (i) : σ (col i)=row i := by
      have live : A (σ (σ.symm (row i))) (σ.symm (row i))≠0 := fun h => nz (prod_eq_zero (mem_univ _) h)
      rw [Equiv.apply_symm_apply,forced] at live
      have h : σ.symm (row i)=col i := by by_contra ne; simp [ne] at live
      rw [←h,Equiv.apply_symm_apply]
    have free (j) : (∀ i, col i≠j) ↔ ∀ i, row i≠σ j := by
      simp only [←fixed,ne_eq,EmbeddingLike.apply_eq_iff_eq]
    let e : Free col ≃ Free row := σ.subtypeEquiv (p:=fun x => ∀ i, col i≠x) (q:=fun y => ∀ i, row i≠y) free
    apply out (mem_map.mpr ⟨e,mem_univ _,?_⟩)
    apply Equiv.ext
    intro j
    obtain ⟨(i|c),rfl⟩ := (partition col hc).surjective j
    · exact (at_fixed _ _ hr hc e i).trans (fixed i).symm
    · exact at_free _ _ hr hc e c
  rw [Matrix.permanent,←restrict,sum_map,completion,mul_sum]
  apply sum_congr rfl
  intro e _
  change (∏ j, A (extend row col hr hc e j) j)=_
  rw [← (partition col hc).prod_comp (fun j => A (extend row col hr hc e j) j),Fintype.prod_sum_type]
  change (∏ i, A (extend row col hr hc e (col i)) (col i)) *
    (∏ j : Free col, A (extend row col hr hc e j) j)=_
  simp [at_fixed,at_free,forced,rest]

end D5.S3.Geometry.AngularReadouts.ExactOnePrescribedMinor
