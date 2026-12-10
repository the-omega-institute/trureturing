/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMatchingCutSignature
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMatchingCutSignature
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At any fixed cell partition, all permutation matrices accepted by the same sound existential rectangle have the same set of first-side rows and the same set of first-side columns. Conversely equal signatures allow the two half-matchings to be recombined into a permutation. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMultipleCutBudget
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMatrixReadout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMatchingCutSignature
set_option autoImplicit false

open Equiv Finset KleinOctantSATBalancedCellPacking KleinOctantSATCutReassignment
open KleinOctantSATMultipleCutBudget
variable {n : ℕ}
abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)
def board (p : Permutation n) : Bits n := fun z => decide (z.1=p z.2)
def Matches (x : Bits n) := ∃ p : Permutation n,∀ j,x (p j,j)=true

theorem positive (x : Bits n) : 0<(adjacency x).permanent ↔ Matches x := by
  have nn (i j : Fin n) : 0≤adjacency x i j := by dsimp [adjacency]; split <;> norm_num
  rw [←KleinOctantSATMatrixReadout.permanent,KleinOctantSATMatrixReadout.positive_iff _ nn]
  apply exists_congr
  intro p
  apply forall_congr' fun j => ?_
  cases e : x (p j,j) <;> simp [adjacency,e]

/-- A permutation records which side supplies the unique edge in each line. -/
def rows (Q : Finset (Cell n)) (p : Permutation n) := univ.filter fun i => (i,p.symm i)∈Q
def cols (Q : Finset (Cell n)) (p : Permutation n) := univ.filter fun j => (p j,j)∈Q

private theorem inclusion {Q : Finset (Cell n)} {p q : Permutation n}
    (cross : Matches (mergeBits Q (board p) (board q))) : rows Q q⊆rows Q p ∧ cols Q q⊆cols Q p := by
  obtain ⟨r,hr⟩ := cross
  have edge (j) : ((r j,j)∈Q ∧ r j=p j) ∨ ((r j,j)∉Q ∧ r j=q j) := by
    have h := hr j
    by_cases c : (r j,j)∈Q <;> simp_all [mergeBits,board]
  constructor
  · intro i hi
    have hc : (i,q.symm i)∈Q := (mem_filter.mp hi).2
    have e := edge (r.symm i)
    rw [apply_symm_apply] at e
    rcases e with ⟨h,eq⟩|⟨h,eq⟩
    · have id := congrArg p.symm eq
      simp only [symm_apply_apply] at id
      exact mem_filter.mpr ⟨mem_univ _,id.symm ▸ h⟩
    · have id := congrArg q.symm eq
      simp only [symm_apply_apply] at id
      exact False.elim (h (id ▸ hc))
  · intro j hj
    have hc := (mem_filter.mp hj).2
    rcases edge j with ⟨h,eq⟩|⟨h,eq⟩
    · exact mem_filter.mpr ⟨mem_univ _,eq ▸ h⟩
    · exact False.elim (h (eq.symm ▸ hc))

theorem signature (Q : Finset (Cell n)) (L : View Q → Prop) (R : Outside Q → Prop)
    (sound : ∀ x,L (readLeft Q x) → R (readRight Q x) → Matches x) (p q : Permutation n)
    (lp : L (readLeft Q (board p))) (rp : R (readRight Q (board p)))
    (lq : L (readLeft Q (board q))) (rq : R (readRight Q (board q))) :
    rows Q p=rows Q q ∧ cols Q p=cols Q q := by
  have cross (a b : Bits n) (l : L (readLeft Q a)) (r : R (readRight Q b)) : Matches (mergeBits Q a b) := by
    apply sound
    · have eq : readLeft Q (mergeBits Q a b)=readLeft Q a := funext fun i => by simp [readLeft,mergeBits,i.property]
      exact eq ▸ l
    · have eq : readRight Q (mergeBits Q a b)=readRight Q b := funext fun i => by simp [readRight,mergeBits,i.property]
      exact eq ▸ r
  have ab := inclusion (cross _ _ lp rq)
  have ba := inclusion (cross _ _ lq rp)
  exact ⟨Subset.antisymm ba.1 ab.1,Subset.antisymm ba.2 ab.2⟩

/-- For the reverse direction the common column signature chooses the
permutation in each column; the common row signature supplies its inverse. -/
theorem recombine (Q : Finset (Cell n)) (p q : Permutation n)
    (rowEq : rows Q p=rows Q q) (colEq : cols Q p=cols Q q) :
    Matches (mergeBits Q (board p) (board q)) := by
  have row (i) : (i,p.symm i)∈Q ↔ (i,q.symm i)∈Q := by
    simpa [rows] using Finset.ext_iff.mp rowEq i
  have col (j) : (p j,j)∈Q ↔ (q j,j)∈Q := by
    simpa [cols] using Finset.ext_iff.mp colEq j
  let mix (j) := if (p j,j)∈Q then p j else q j
  let inv (i) := if (i,p.symm i)∈Q then p.symm i else q.symm i
  let e : Permutation n :=
    { toFun := mix
      invFun := inv
      left_inv := by
        intro j
        by_cases h : (p j,j)∈Q
        · simp [mix,inv,h]
        · have nq := mt (col j).mpr h
          have np : (q j,p.symm (q j))∉Q := by simpa using mt (row (q j)).mp (by simpa using nq)
          simp [mix,inv,h,np]
      right_inv := by
        intro i
        by_cases h : (i,p.symm i)∈Q
        · simp [mix,inv,h]
        · have nq := mt (row i).mpr h
          have np : (p (q.symm i),q.symm i)∉Q := by simpa using mt (col (q.symm i)).mp (by simpa using nq)
          simp [mix,inv,h,np] }
  refine ⟨e,fun j => ?_⟩
  change mergeBits Q (board p) (board q) (mix j,j)=true
  by_cases h : (p j,j)∈Q
  · simp [mix,mergeBits,board,h]
  · simp [mix,mergeBits,board,h,mt (col j).mpr h]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMatchingCutSignature
