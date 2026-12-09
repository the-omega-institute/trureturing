/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedFullSelectorSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedFullSelectorSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An omitted return leaves an entire active port block intact, forcing zero. Reindex the remaining witness sum by full permutations and their matrix monomials. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedSelectorWeights

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedFullSelectorSum
open Finset Equiv ExactOneOrientedTripleCover ExactOneOrientedTripleProjection
open ExactOneOrientedPortBlock ExactOneOrientedCrossingSum ExactOnePrescribedMinor
open ExactOneOrientedGroupProduct ExactOneOrientedSelectorBalance ExactOneOrientedSelectorWeights
set_option autoImplicit false
variable {q : ℕ} {R : Type*} [CommSemiring R]

abbrev groupOf (a : Anchor (q*q)) := group (triples q) a.1

private noncomputable def intact (S : Finset (Slot (q*q))) (f : Slot (q*q) → Anchor (q*q)) (s : Slot (q*q))
    (free : ∀ k∈S, groupOf (f k)≠group (triples q) s) :
    Fin (ports s).length ≃ Fiber (fun a : Free (fun k : S => f k.val) => groupOf a.val) (group (triples q) s) := by
  let belongs (j) : groupOf (port s j)=group (triples q) s := (mem_ring ..).mp (List.get_mem ..)
  let e (j) : Fiber (fun a : Free (fun k : S => f k.val) => groupOf a.val) (group (triples q) s) :=
    ⟨⟨port s j,fun k eq => free k.val k.property ((congrArg groupOf eq).trans (belongs j))⟩,belongs j⟩
  exact Equiv.ofBijective e ⟨fun a b h => (List.nodup_iff_injective_get.mp (ring_nodup ..))
    (congrArg (fun x => (x : Fiber (fun a : Free (fun k : S => f k.val) => groupOf a.val) _).val.val) h),by
    intro a
    obtain ⟨j,h⟩ := List.mem_iff_get.mp ((mem_ring ..).mpr a.property)
    exact ⟨j,Subtype.ext (Subtype.ext h)⟩⟩

theorem block_relabel {α β γ κ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq κ]
    (row : α → κ) (col : β → κ) (B : Matrix α β R) (g : κ)
    (er : γ ≃ Fiber row g) (ec : γ ≃ Fiber col g) (A : Matrix γ γ R)
    (entries : ∀ i j, A i j=B (er i) (ec j)) : blockSum row col B g=A.permanent := by
  symm
  unfold Matrix.permanent blockSum
  apply Fintype.sum_equiv (ec.equivCongr er)
  intro p
  apply Fintype.prod_equiv ec
  intro j
  rw [equivCongr_apply_apply,symm_apply_apply,entries]

theorem intact_mass (X : Matrix (Fin q) (Fin q) R) (S : Finset (Slot (q*q))) (s : Slot (q*q))
    (hr : ∀ k∈S, groupOf (parent k)≠group (triples q) s)
    (hc : ∀ k∈S, groupOf (target k)≠group (triples q) s) :
    groupMass X S (group (triples q) s)=(square X s).permanent := by
  apply block_relabel (fun a : Rows S => groupOf a.val) (fun a : Cols S => groupOf a.val)
    (fun a b => internalBlock X a.val b.val) _ (intact S parent s hr) (intact S target s hc) (square X s)
  intro i j
  change weights X (number (.inr (port s i))) (number (.inr (port s j)))=internalBlock X (port s i) (port s j)
  simp [weights,internalBlock]

theorem missing_return (X : Matrix (Fin q) (Fin q) R) (S : Finset (Slot (q*q))) (en : Enabled S)
    (bal : ExactOneOrientedGroupProduct.Balanced S) (i : Fin q) (h : backward i∉S) :
    (∏ g, groupMass X S g)=0 := by
  let s := forward i i
  have tag : group (triples q) s=some (0,i) := by
    change some (0,(finProdFinEquiv.symm (finProdFinEquiv (i,i))).1)=_
    simp
  have clear := untouched S en bal i h
  apply prod_eq_zero (mem_univ (group (triples q) s))
  rw [intact_mass X S s (fun k hk => tag ▸ (clear k hk).1) (fun k hk => tag ▸ (clear k hk).2)]
  exact unused X s (Or.inl rfl)

private theorem all_returns (S : Finset (Slot (q*q))) (en : Enabled S)
    (bal : ExactOneOrientedGroupProduct.Balanced S) (all : ∀ i, backward i∈S) :
    ∃ p : Perm (Fin q), encode (Function.Embedding.refl _) p=S := by
  obtain ⟨p,graph,_⟩ := permutation_of_balance S en bal
  let e : Fin q ≃ Returned S := ⟨fun i => ⟨i,all i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  let r := (e.trans p).trans e.symm
  refine ⟨r,?_⟩
  ext s
  by_cases live : exitEnabled s=true
  · rcases classify s live with ⟨i,j,rfl⟩|⟨i,rfl⟩
    · rw [forward_iff,graph]
      constructor
      · rintro ⟨a,rfl,rfl⟩
        exact ⟨e a,rfl,rfl⟩
      · rintro ⟨a,rfl,rfl⟩
        exact ⟨a.val,rfl,rfl⟩
    · exact iff_of_true ((backward_iff _ _ i).mpr ⟨i,rfl⟩) (all i)
  · exact iff_of_false (fun h => live (enabled_encode _ _ s h)) (fun h => live (en s h))

theorem full_sum (X : Matrix (Fin q) (Fin q) R) :
    ExactOneMatchingWeights.total (mask (triples q)) (weights X) =
      ∑ p : Perm (Fin q), (∏ i, X i (p i)) * ∏ g, groupMass X (encode (Function.Embedding.refl _) p) g := by
  classical
  rw [balanced_sum]
  let e : Perm (Fin q) ↪ Finset (Slot (q*q)) := ⟨encode (Function.Embedding.refl _),full_injective⟩
  let F (S : Finset (Slot (q*q))) := (∏ s : S, crossingWeight X s.val) * ∏ g, groupMass X S g
  let L := univ.filter (fun S : Finset (Slot (q*q)) => Enabled S ∧ ExactOneOrientedGroupProduct.Balanced S)
  have restrict : (∑ S∈univ.map e, F S)=∑ S∈L, F S := by
    apply sum_subset
    · intro S h
      obtain ⟨p,_,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,enabled_encode _ _,balanced_encode _ _⟩
    · intro S h out
      obtain ⟨en,bal⟩ := (mem_filter.mp h).2
      by_cases all : ∀ i, backward i∈S
      · obtain ⟨p,eq⟩ := all_returns S en bal all
        exact False.elim (out (mem_map.mpr ⟨p,mem_univ _,eq⟩))
      · obtain ⟨i,absent⟩ := not_forall.mp all
        exact mul_eq_zero_of_right _ (missing_return X S en bal i absent)
  change (∑ S∈L, F S)=_
  rw [← restrict,sum_map]
  apply sum_congr rfl
  intro p _
  change (∏ s : encode (Function.Embedding.refl _) p, crossingWeight X s.val)*_=_
  rw [crossing_product]
  rfl

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedFullSelectorSum
