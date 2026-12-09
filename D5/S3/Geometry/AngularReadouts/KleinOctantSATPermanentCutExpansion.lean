/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPermanentCutExpansion
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPermanentCutExpansion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Grouping permutations by the columns used above the row cut gives an exact decomposition with one product per subset. This attains the rational cut lower bound even at empty row blocks. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPermanentRowCut

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPermanentCutExpansion
set_option autoImplicit false

open Finset Equiv Matrix KleinOctantSATPermanentRowCut
variable {k m : ℕ}

abbrev Choices (S : Half k m) := (Fin k ≃ ↥S.val) × (Fin m ≃ {j : Idx k m // j∉S.val})
abbrev Split (k m : ℕ) := (S : Half k m) × Choices S

private def used (σ : Equiv.Perm (Idx k m)) : Half k m :=
  ⟨univ.image (fun i : Fin k => σ (.inl i)),mem_powersetCard.mpr ⟨subset_univ _,by
    have inj : Function.Injective (fun i : Fin k => σ (.inl i)) := σ.injective.comp Sum.inl_injective
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]⟩⟩

private theorem in_used (σ : Equiv.Perm (Idx k m)) (i : Fin k) : σ (.inl i)∈(used σ).val :=
  mem_image_of_mem _ (mem_univ i)

private theorem out_used (σ : Equiv.Perm (Idx k m)) (j : Fin m) : σ (.inr j)∉(used σ).val := by
  intro h
  obtain ⟨i,_,eq⟩ := mem_image.mp h
  cases σ.injective eq

private noncomputable def unpack (σ : Equiv.Perm (Idx k m)) : Split k m :=
  ⟨used σ,Equiv.ofBijective (fun i => ⟨σ (.inl i),in_used σ i⟩)
    ⟨fun _ _ eq => Sum.inl.inj (σ.injective (congrArg Subtype.val eq)),by
      rintro ⟨j,hj⟩
      obtain ⟨i,_,eq⟩ := mem_image.mp hj
      exact ⟨i,Subtype.ext eq⟩⟩,
    Equiv.ofBijective (fun i => ⟨σ (.inr i),out_used σ i⟩)
      ⟨fun _ _ eq => Sum.inr.inj (σ.injective (congrArg Subtype.val eq)),by
        rintro ⟨j,hj⟩
        obtain ⟨x,rfl⟩ := σ.surjective j
        cases x with
        | inl i => exact (hj (in_used σ i)).elim
        | inr i => exact ⟨i,rfl⟩⟩⟩

private def pack (p : Split k m) := assemble p.2.1 p.2.2

private theorem packed_set (p : Split k m) : used (pack p)=p.1 := by
  apply Subtype.ext
  ext j
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact eq ▸ (p.2.1 i).property
  · intro h
    obtain ⟨i,eq⟩ := p.2.1.surjective ⟨j,h⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val eq⟩

private theorem pack_injective : Function.Injective (@pack k m) := by
  rintro ⟨S,a,b⟩ ⟨T,c,d⟩ h
  have st := (packed_set ⟨S,a,b⟩).symm.trans ((congrArg used h).trans (packed_set ⟨T,c,d⟩))
  change S=T at st
  subst T
  have ac : a=c := Equiv.ext fun i => Subtype.ext (Equiv.congr_fun h (.inl i))
  have bd : b=d := Equiv.ext fun i => Subtype.ext (Equiv.congr_fun h (.inr i))
  rw [ac,bd]

noncomputable def assignment : Split k m ≃ Equiv.Perm (Idx k m) :=
  Equiv.ofBijective pack ⟨pack_injective,fun σ => ⟨unpack σ,by ext i; cases i <;> rfl⟩⟩

noncomputable def prefixWeight (A : Top k m) (S : Half k m) : ℚ :=
  ∑ a : Fin k ≃ ↥S.val, ∏ i,A i (a i).val
noncomputable def suffixWeight (B : Bottom k m) (S : Half k m) : ℚ :=
  ∑ b : Fin m ≃ {j : Idx k m // j∉S.val}, ∏ i,B i (b i).val

theorem sharp (A : Top k m) (B : Bottom k m) : (stack A B).permanent=
    ∑ S : Half k m,prefixWeight A S*suffixWeight B S := by
  rw [←Matrix.permanent_transpose,Matrix.permanent]
  let term := fun σ : Equiv.Perm (Idx k m) => ∏ i,stack A B i (σ i)
  change (∑ σ,term σ)=_
  rw [←assignment.sum_comp term,Fintype.sum_sigma]
  refine sum_congr rfl fun S _ => ?_
  rw [Fintype.sum_prod_type,prefixWeight,suffixWeight,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  exact Fintype.prod_sum_type (fun i => stack A B i ((assemble a b) i))


end D5.S3.Geometry.AngularReadouts.KleinOctantSATPermanentCutExpansion
