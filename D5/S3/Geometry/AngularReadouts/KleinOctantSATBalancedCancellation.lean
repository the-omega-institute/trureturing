/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBalancedCancellation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBalancedCancellation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Any subexponential exact rational sum of products over individually balanced cell partitions must cancel positive and negative terms on a Boolean splice of two permutation matrices with a zero row or column, at dimensions where the finite width bound is violated. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBalancedCover

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBalancedCancellation
set_option autoImplicit false

open Finset Matrix KleinOctantSATBalancedCellPacking KleinOctantSATCutReassignment
open KleinOctantSATMultipleCutBudget KleinOctantSATMatchingCutSignature KleinOctantSATBalancedCover
variable {n : ℕ} {I : Type*} [Fintype I]
variable (Q : I → Finset (Cell n)) (L : ∀ i,View (Q i) → ℚ) (R : ∀ i,Outside (Q i) → ℚ)

def term (i : I) (x : Bits n) := L i (readLeft (Q i) x)*R i (readRight (Q i) x)

private theorem permanent_zero {x : Bits n} (empty : EmptyLine x) : (adjacency x).permanent=0 := by
  have le := le_of_not_gt (mt (positive x).mp (empty_no_matching empty))
  apply le_antisymm le
  exact sum_nonneg fun p _ => prod_nonneg fun j _ => by dsimp [adjacency]; split <;> norm_num

/-- It suffices to be exact on permutation matrices and on empty-line splices
of pairs of permutation matrices. The latter have at most two entries per line. -/
theorem cancellation (hn : 2≤n) (balanced : ∀ i,(Q i).card=n*n/2)
    (hit : ∀ p : Permutation n,0<∑ i,term Q L R i (board p))
    (zero : ∀ (i : I) (p q : Permutation n),let x := mergeBits (Q i) (board p) (board q)
      EmptyLine x → (∑ j,term Q L R j x)=0)
    (small : Fintype.card I*64^(n/16)<75^(n/16)) :
    ∃ (i : I) (p q : Permutation n),let x := mergeBits (Q i) (board p) (board q)
      EmptyLine x ∧ (∑ j,term Q L R j x)=0 ∧
      (∃ j,0<term Q L R j x) ∧ ∃ j,term Q L R j x<0 := by
  classical
  let left (i) (a : View (Q i)) := L i a≠0
  let right (i) (b : Outside (Q i)) := R i b≠0
  have covers (p : Permutation n) : ∃ i,accepts Q left right i (board p) := by
    obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (hit p).ne'
    exact ⟨i,left_ne_zero_of_mul nz,right_ne_zero_of_mul nz⟩
  obtain ⟨i,p,q,empty,ok⟩ := false_positive Q left right hn balanced covers small
  let x := mergeBits (Q i) (board p) (board q)
  have eq := zero i p q empty
  have nz : ∃ j ∈ univ,term Q L R j x≠0 := ⟨i,mem_univ _,mul_ne_zero ok.1 ok.2⟩
  obtain ⟨a,_,pos⟩ := exists_pos_of_sum_zero_of_exists_nonzero (fun j => term Q L R j x) eq nz
  obtain ⟨b,_,neg⟩ := exists_neg_of_sum_zero_of_exists_nonzero (fun j => term Q L R j x) eq nz
  exact ⟨i,p,q,empty,eq,⟨a,pos⟩,⟨b,neg⟩⟩

theorem exact_cancellation (hn : 2≤n) (balanced : ∀ i,(Q i).card=n*n/2)
    (exactValue : ∀ x,(adjacency x).permanent=∑ i,term Q L R i x)
    (small : Fintype.card I*64^(n/16)<75^(n/16)) :
    ∃ (i : I) (p q : Permutation n),let x := mergeBits (Q i) (board p) (board q)
      EmptyLine x ∧ (∑ j,term Q L R j x)=0 ∧
      (∃ j,0<term Q L R j x) ∧ ∃ j,term Q L R j x<0 := by
  apply cancellation Q L R hn balanced _ _ small
  · intro p
    rw [←exactValue,positive]
    exact ⟨p,fun j => by simp [board]⟩
  · intro i p q
    dsimp only
    intro empty
    rw [←exactValue,permanent_zero empty]

theorem nonnegative_budget (hn : 2≤n) (balanced : ∀ i,(Q i).card=n*n/2)
    (exactValue : ∀ x,(adjacency x).permanent=∑ i,term Q L R i x)
    (nonneg : ∀ i x,EmptyLine x → 0≤term Q L R i x) :
    75^(n/16)≤Fintype.card I*64^(n/16) := by
  by_contra! small
  obtain ⟨i,p,q,empty,_,_,j,neg⟩ := exact_cancellation Q L R hn balanced exactValue small
  exact (not_lt_of_ge (nonneg j _ empty)) neg


end D5.S3.Geometry.AngularReadouts.KleinOctantSATBalancedCancellation
