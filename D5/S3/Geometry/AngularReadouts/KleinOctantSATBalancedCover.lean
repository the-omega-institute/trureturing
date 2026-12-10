/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBalancedCover
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBalancedCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Any sound existential cover of perfect matching with arbitrary balanced partitions has exponential total width. In fact a smaller collection covering the permutations must accept a splice of two permutation matrices with an empty row or column. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSparseBoardMatchings

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBalancedCover
set_option autoImplicit false

open Finset Equiv KleinOctantSATBalancedCellPacking KleinOctantSATMatchingCutSignature
open KleinOctantSATCutReassignment KleinOctantSATMultipleCutBudget KleinOctantSATSignatureSupport
open KleinOctantSATSparseBoardMatchings
variable {n : ℕ} {I : Type*} [Fintype I]

def EmptyLine (x : Bits n) := (∃ j,∀ i,x (i,j)=false) ∨ (∃ i,∀ j,x (i,j)=false)

theorem empty_no_matching {x : Bits n} (empty : EmptyLine x) : ¬Matches x := by
  rintro ⟨p,hp⟩
  rcases empty with ⟨j,hj⟩|⟨i,hi⟩
  · simpa [hj] using hp j
  · simpa [hi] using hp (p.symm i)

private theorem ordered_empty (Q : Finset (Cell n)) (p q : Permutation n)
    (diff : ¬rows Q q⊆rows Q p ∨ ¬cols Q q⊆cols Q p) :
    EmptyLine (mergeBits Q (board p) (board q)) := by
  rcases diff with r|c
  · obtain ⟨i,yes,no⟩ := not_subset.mp r
    have qin : (i,q.symm i)∈Q := (mem_filter.mp yes).2
    have pout : (i,p.symm i)∉Q := fun h => no (mem_filter.mpr ⟨mem_univ _,h⟩)
    right; refine ⟨i,fun j => ?_⟩
    by_cases h : (i,j)∈Q
    · have ne : i≠p j := fun eq => pout (by simpa [eq] using h)
      simp [mergeBits,board,h,ne]
    · have ne : i≠q j := fun eq => h (by simpa [eq] using qin)
      simp [mergeBits,board,h,ne]
  · obtain ⟨j,yes,no⟩ := not_subset.mp c
    have qin : (q j,j)∈Q := (mem_filter.mp yes).2
    have pout : (p j,j)∉Q := fun h => no (mem_filter.mpr ⟨mem_univ _,h⟩)
    left; refine ⟨j,fun i => ?_⟩
    by_cases h : (i,j)∈Q
    · have ne : i≠p j := fun eq => pout (eq ▸ h)
      simp [mergeBits,board,h,ne]
    · have ne : i≠q j := fun eq => h (eq.symm ▸ qin)
      simp [mergeBits,board,h,ne]

theorem cover_count (H : I → Finset (Cell n)) (dense : ∀ i,4*(H i).card≤3*n*n)
    (covers : ∀ p : Permutation n,∃ i,∀ j,(p j,j)∈H i) :
    75^(n/16)≤Fintype.card I*64^(n/16) := by
  classical
  have sub : (univ : Finset (Permutation n))⊆univ.biUnion (fun i => permutations (H i)) := by
    intro p _
    obtain ⟨i,h⟩ := covers p
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have le := (card_le_card sub).trans card_biUnion_le
  simp only [card_univ,Fintype.card_perm,Fintype.card_fin] at le
  have sum := Finset.sum_le_sum (s:=univ) (fun i _ => sparse_capacity (H i) (dense i))
  rw [←Finset.mul_sum] at sum
  have all := (Nat.mul_le_mul_left (75^(n/16)) le).trans sum
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
  simpa [Nat.mul_assoc] using all

variable (Q : I → Finset (Cell n)) (L : ∀ i,View (Q i) → Prop) (R : ∀ i,Outside (Q i) → Prop)
def accepts (i : I) (x : Bits n) := L i (readLeft (Q i) x) ∧ R i (readRight (Q i) x)

omit [Fintype I] in
private theorem paste (i : I) (a b : Bits n) (ha : accepts Q L R i a) (hb : accepts Q L R i b) :
    accepts Q L R i (mergeBits (Q i) a b) := by
  have hl : readLeft (Q i) (mergeBits (Q i) a b)=readLeft (Q i) a := by
    funext u; simp [readLeft,mergeBits,u.property]
  have hr : readRight (Q i) (mergeBits (Q i) a b)=readRight (Q i) b := by
    funext u; simp [readRight,mergeBits,u.property]
  exact ⟨hl ▸ ha.1,hr ▸ hb.2⟩

theorem restricted_cover (hn : 2≤n) (balanced : ∀ i,(Q i).card=n*n/2)
    (covers : ∀ p : Permutation n,∃ i,accepts Q L R i (board p))
    (reject : ∀ i (p q : Permutation n),accepts Q L R i (board p) → accepts Q L R i (board q) →
      ¬EmptyLine (mergeBits (Q i) (board p) (board q))) :
    75^(n/16)≤Fintype.card I*64^(n/16) := by
  classical
  have classBoard (i : I) : ∃ H : Finset (Cell n),4*H.card≤3*n*n ∧
      ∀ p : Permutation n,accepts Q L R i (board p) → ∀ j,(p j,j)∈H := by
    by_cases ex : ∃ p : Permutation n,accepts Q L R i (board p)
    · obtain ⟨p,hp⟩ := ex
      refine ⟨allowed (Q i) (rows (Q i) p) (cols (Q i) p),density _ hn (balanced i) _,?_⟩
      intro q hq j
      have inc (a b : Permutation n) (ha : accepts Q L R i (board a)) (hb : accepts Q L R i (board b)) :
          rows (Q i) b⊆rows (Q i) a ∧ cols (Q i) b⊆cols (Q i) a := by
        by_contra bad
        exact reject i a b ha hb (ordered_empty (Q i) a b (not_and_or.mp bad))
      have pq := inc p q hp hq
      have qp := inc q p hq hp
      rw [Subset.antisymm qp.1 pq.1,Subset.antisymm qp.2 pq.2]
      exact uses_allowed _ _ _
    · exact ⟨∅,by simp,fun p h => (ex ⟨p,h⟩).elim⟩
  choose H size served using classBoard
  apply cover_count H size
  intro p
  obtain ⟨i,h⟩ := covers p
  exact ⟨i,served i p h⟩

theorem witness_budget (hn : 2≤n) (balanced : ∀ i,(Q i).card=n*n/2)
    (correct : ∀ x,Matches x ↔ ∃ i,accepts Q L R i x) :
    75^(n/16)≤Fintype.card I*64^(n/16) := by
  apply restricted_cover Q L R hn balanced
  · intro p
    exact (correct _).mp ⟨p,fun j => by simp [board]⟩
  · intro i p q hp hq empty
    exact empty_no_matching empty ((correct _).mpr ⟨i,paste Q L R i _ _ hp hq⟩)

theorem false_positive (hn : 2≤n) (balanced : ∀ i,(Q i).card=n*n/2)
    (covers : ∀ p : Permutation n,∃ i,accepts Q L R i (board p))
    (small : Fintype.card I*64^(n/16)<75^(n/16)) :
    ∃ (i : I) (p q : Permutation n),let x := mergeBits (Q i) (board p) (board q)
      EmptyLine x ∧ accepts Q L R i x := by
  by_contra none
  apply (Nat.not_le_of_lt small)
  apply restricted_cover Q L R hn balanced covers
  exact fun i p q hp hq empty => none ⟨i,p,q,empty,paste Q L R i _ _ hp hq⟩

theorem eight_faces : 8*64^3*64^(1472/16) < (75:ℕ)^(1472/16) := by decide +kernel


end D5.S3.Geometry.AngularReadouts.KleinOctantSATBalancedCover
