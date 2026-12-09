/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedGroupProduct
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedGroupProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Once the crossing edges are prescribed, the complementary matching sum factors over the original port groups, even when the remaining group sizes differ. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedCrossingSum

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedGroupProduct
open Finset Equiv ExactOneOrientedTripleCover ExactOneOrientedTripleProjection
open ExactOneOrientedCrossingSum ExactOnePrescribedMinor
open scoped Classical
set_option autoImplicit false
variable {α β κ R : Type*} [CommSemiring R]

abbrev Fiber {δ : Type*} (f : δ → κ) (g : κ) := {x // f x=g}

noncomputable def blockSum [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq κ] (row : α → κ) (col : β → κ)
    (B : Matrix α β R) (g : κ) : R :=
  ∑ e : Fiber col g ≃ Fiber row g, ∏ j : Fiber col g, B (e j) j

private def glue (row : α → κ) (col : β → κ) (e : ∀ g, Fiber col g ≃ Fiber row g) : β ≃ α :=
  ((sigmaFiberEquiv col).symm.trans (sigmaCongrRight e)).trans (sigmaFiberEquiv row)

private theorem glue_apply (row : α → κ) (col : β → κ) (e : ∀ g, Fiber col g ≃ Fiber row g)
    (g) (j : Fiber col g) : glue row col e j = (e g j).val := by
  change glue row col e ((sigmaFiberEquiv col) ⟨g,j⟩)=_
  unfold glue
  simp only [trans_apply,symm_apply_apply]
  rfl

theorem factor [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype κ] [DecidableEq κ] (row : α → κ) (col : β → κ)
    (B : Matrix α β R) (off : ∀ i j, row i≠col j → B i j=0) :
    (∑ e : β ≃ α, ∏ j, B (e j) j) =
      ∏ g, ∑ e : Fiber col g ≃ Fiber row g, ∏ j : Fiber col g, B (e j) j := by
  classical
  let φ : (∀ g, Fiber col g ≃ Fiber row g) ↪ (β ≃ α) := ⟨glue row col,by
    intro e d eq
    funext g
    apply Equiv.ext
    intro j
    exact Subtype.ext ((glue_apply _ _ e g j).symm.trans ((Equiv.congr_fun eq j).trans (glue_apply _ _ d g j)))⟩
  let F (e : β ≃ α) := ∏ j, B (e j) j
  have restrict : (∑ e∈univ.map φ, F e)=∑ e, F e := by
    apply sum_subset (subset_univ _)
    intro e _ out
    by_contra nz
    have same (j) : row (e j)=col j := by
      by_contra ne
      exact nz (prod_eq_zero (mem_univ j) (off _ _ ne))
    let d (g) : Fiber col g ≃ Fiber row g := e.subtypeEquiv
      (p:=fun j => col j=g) (q:=fun i => row i=g) (fun j => by rw [same])
    apply out (mem_map.mpr ⟨d,mem_univ _,?_⟩)
    exact Equiv.ext (fun j => glue_apply row col d (col j) ⟨j,rfl⟩)
  change (∑ e, F e)=_
  rw [←restrict,sum_map,Fintype.prod_sum]
  apply sum_congr rfl
  intro e _
  change (∏ j, B (glue row col e j) j)=_
  rw [← (sigmaFiberEquiv col).prod_comp (fun j => B (glue row col e j) j), Fintype.prod_sigma]
  apply prod_congr rfl
  intro g _
  apply prod_congr rfl
  intro j _
  change B (glue row col e j) j=_
  rw [glue_apply row col e g j]

variable {q : ℕ}
private def portGroup (a : Anchor (q*q)) := group (triples q) a.1

private theorem off_group (X : Matrix (Fin q) (Fin q) R) (a b : Anchor (q*q))
    (off : portGroup a≠portGroup b) : internalBlock X a b=0 := by
  have ne : a≠b := fun eq => off (congrArg portGroup eq)
  have noNext : next (triples q) a≠b := by
    rintro rfl
    exact off (next_group _ _).symm
  simp [internalBlock,entry,ne,noNext]

abbrev Rows (S : Finset (Slot (q*q))) := Free (fun i : S => parent i.val)
abbrev Cols (S : Finset (Slot (q*q))) := Free (fun i : S => target i.val)

noncomputable def groupMass (X : Matrix (Fin q) (Fin q) R) (S : Finset (Slot (q*q))) (g : Option (Fin 3 × Fin q)) :=
  blockSum (fun i : Rows S => portGroup i.val) (fun j : Cols S => portGroup j.val)
    (fun i j => internalBlock X i.val j.val) g

theorem grouped (X : Matrix (Fin q) (Fin q) R) :
    ExactOneMatchingWeights.total (mask (triples q)) (weights X) =
      ∑ S ∈ univ.filter (fun S : Finset (Slot (q*q)) => ∀ s∈S, exitEnabled s=true),
        (∏ i : S, crossingWeight X i.val) * ∏ g, groupMass X S g := by
  rw [expansion]
  apply sum_congr rfl
  intro S _
  apply congrArg (fun z => (∏ i : S, crossingWeight X i.val) * z)
  exact factor (fun i : Rows S => portGroup i.val) (fun j : Cols S => portGroup j.val)
    (fun i j => internalBlock X i.val j.val) (fun i j h => off_group X i.val j.val h)

def Balanced (S : Finset (Slot (q*q))) : Prop :=
  ∀ g, Fintype.card (Fiber (fun j : Cols S => portGroup j.val) g) =
    Fintype.card (Fiber (fun i : Rows S => portGroup i.val) g)

theorem unbalanced (X : Matrix (Fin q) (Fin q) R) (S : Finset (Slot (q*q)))
    (h : ¬ Balanced S) : (∏ g, groupMass X S g)=0 := by
  unfold Balanced at h
  push Not at h
  obtain ⟨g,unequal⟩ := h
  apply prod_eq_zero (mem_univ g)
  let _ : IsEmpty (Fiber (fun j : Cols S => portGroup j.val) g ≃
      Fiber (fun i : Rows S => portGroup i.val) g) := ⟨fun e => unequal (Fintype.card_congr e)⟩
  unfold groupMass blockSum
  exact Finset.sum_of_isEmpty _

theorem balanced_sum (X : Matrix (Fin q) (Fin q) R) :
    ExactOneMatchingWeights.total (mask (triples q)) (weights X) =
      ∑ S ∈ univ.filter (fun S : Finset (Slot (q*q)) => (∀ s∈S, exitEnabled s=true) ∧ Balanced S),
        (∏ i : S, crossingWeight X i.val) * ∏ g, groupMass X S g := by
  rw [grouped]
  symm
  apply sum_subset
  · intro S h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  · intro S enabled out
    have bad : ¬ Balanced S := fun yes => out (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp enabled).2,yes⟩)
    rw [unbalanced X S bad,mul_zero]


end D5.S3.Geometry.AngularReadouts.ExactOneOrientedGroupProduct
