/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedSelectorWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedSelectorWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Encode a permutation as distinct forward and return slots and identify its crossing factor with the product of the corresponding matrix entries. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedSelectorBalance

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedSelectorWeights
open Finset Equiv ExactOneOrientedTripleCover ExactOneOrientedTripleProjection
open ExactOneOrientedCrossingSum ExactOneOrientedSelectorBalance
set_option autoImplicit false
variable {q : ℕ} {α R : Type*} [CommSemiring R]

private def slots (idx : α ↪ Fin q) (p : Perm α) : α ⊕ α ↪ Slot (q*q) where
  toFun := Sum.elim (fun a => forward (idx a) (idx (p a))) (fun a => backward (idx a))
  inj' := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (idx.injective (congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.fst h))))
    · exact False.elim ((by decide : (1 : Fin 4)≠2) (congrArg Prod.snd h))
    · exact False.elim ((by decide : (2 : Fin 4)≠1) (congrArg Prod.snd h))
    · exact congrArg Sum.inr (idx.injective (congrArg Prod.fst (finProdFinEquiv.injective (congrArg Prod.fst h))))

def encode [Fintype α] (idx : α ↪ Fin q) (p : Perm α) : Finset (Slot (q*q)) := univ.map (slots idx p)

theorem forward_iff [Fintype α] (idx : α ↪ Fin q) (p : Perm α) (i j) :
    forward i j∈encode idx p ↔ ∃ a, idx a=i ∧ idx (p a)=j := by
  constructor
  · intro h
    obtain ⟨a|a,_,eq⟩ := mem_map.mp h
    · have pair : (idx a,idx (p a))=(i,j) := finProdFinEquiv.injective (congrArg Prod.fst eq)
      exact ⟨a,congrArg Prod.fst pair,congrArg Prod.snd pair⟩
    · exact False.elim ((by decide : (2 : Fin 4)≠1) (congrArg Prod.snd eq))
  · rintro ⟨a,rfl,rfl⟩
    exact mem_map.mpr ⟨.inl a,mem_univ _,rfl⟩

theorem backward_iff [Fintype α] (idx : α ↪ Fin q) (p : Perm α) (i) :
    backward i∈encode idx p ↔ ∃ a, idx a=i := by
  constructor
  · intro h
    obtain ⟨a|a,_,eq⟩ := mem_map.mp h
    · exact False.elim ((by decide : (1 : Fin 4)≠2) (congrArg Prod.snd eq))
    · have pair : (idx a,idx a)=(i,i) := finProdFinEquiv.injective (congrArg Prod.fst eq)
      exact ⟨a,congrArg Prod.fst pair⟩
  · rintro ⟨a,rfl⟩
    exact mem_map.mpr ⟨.inr a,mem_univ _,rfl⟩

theorem enabled_encode [Fintype α] (idx : α ↪ Fin q) (p : Perm α) : Enabled (encode idx p) := by
  intro s h
  obtain ⟨a|a,_,rfl⟩ := mem_map.mp h
  · change exitEnabled (forward _ _)=true
    simp [exitEnabled,forward]
  · change exitEnabled (backward _)=true
    simp [exitEnabled,backward]

theorem balanced_encode [Fintype α] (idx : α ↪ Fin q) (p : Perm α) :
    ExactOneOrientedGroupProduct.Balanced (encode idx p) := by
  let e : α ≃ Returned (encode idx p) := Equiv.ofBijective
    (fun a => ⟨idx a,(backward_iff idx p _).mpr ⟨a,rfl⟩⟩) (by
      constructor
      · intro a b eq
        exact idx.injective (congrArg Subtype.val eq)
      · intro i
        obtain ⟨a,h⟩ := (backward_iff idx p _).mp i.property
        exact ⟨a,Subtype.ext h⟩)
  apply balance_of_permutation _ (enabled_encode idx p) ((e.symm.trans p).trans e)
  intro i j
  rw [forward_iff]
  constructor
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨e a,rfl,by simp only [trans_apply,symm_apply_apply]; rfl⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨e.symm a,congrArg Subtype.val (e.apply_symm_apply a),rfl⟩

theorem recover (S : Finset (Slot (q*q))) (enabled : Enabled S) (p : Perm (Returned S)) (graph : GraphOf S p) :
    encode (Function.Embedding.subtype (fun i => backward i∈S)) p=S := by
  let idx := Function.Embedding.subtype (fun i : Fin q => backward i∈S)
  apply Finset.Subset.antisymm
  · intro s h
    obtain ⟨a|a,_,rfl⟩ := mem_map.mp h
    · exact (graph _ _).mpr ⟨a,rfl,rfl⟩
    · exact a.property
  · intro s h
    rcases classify s (enabled s h) with ⟨i,j,rfl⟩|⟨i,rfl⟩
    · exact (forward_iff idx p i j).mpr ((graph i j).mp h)
    · exact (backward_iff idx p i).mpr ⟨⟨i,h⟩,rfl⟩

theorem crossing_product [Fintype α] (X : Matrix (Fin q) (Fin q) R) (idx : α ↪ Fin q) (p : Perm α) :
    (∏ s : encode idx p, crossingWeight X s.val)=∏ a, X (idx a) (idx (p a)) := by
  rw [Finset.prod_coe_sort,encode,prod_map,Fintype.prod_sum_type]
  change (∏ a, crossingWeight X (forward (idx a) (idx (p a)))) *
    (∏ a, crossingWeight X (backward (idx a)))=_
  simp [crossingWeight,forward,backward]

theorem full_injective : Function.Injective (encode (Function.Embedding.refl (Fin q))) := by
  intro p r h
  apply Equiv.ext
  intro i
  have old := (forward_iff (Function.Embedding.refl _) p i (p i)).mpr ⟨i,rfl,rfl⟩
  rw [h,forward_iff] at old
  rcases old with ⟨a,eq,z⟩
  exact z.symm.trans (congrArg r eq)

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedSelectorWeights
