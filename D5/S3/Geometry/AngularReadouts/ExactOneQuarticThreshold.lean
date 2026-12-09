/- GID: D5/S3/Geometry/AngularReadouts/ExactOneQuarticThreshold
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneQuarticThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At maximum degree four a selected vertex can at most halve the enumeration cost. Achieving that bound at a given budget forces the entire budget to consist of degree-four vertices. -/
import D5.S3.Geometry.AngularReadouts.ExactOneBudgetChoice

namespace D5.S3.Geometry.AngularReadouts.ExactOneQuarticThreshold
open ExactOneMatchingSupport ExactOneMatchingChordCode ExactOneVertexMarginal ExactOneSingleVertexChoice
open SignedMatchingIsolation Finset
set_option autoImplicit false
variable {n : ℕ}

theorem half_step (H : Edges n) (p : Perm n) (hp : Supported H p) (S : Finset (Vertex n))
    {v : Vertex n} (fresh : v∉S) (cap : degree H v≤4) :
    cost H p S≤2*cost H p (insert v S) ∧ (cost H p S=2*cost H p (insert v S) → degree H v=4) := by
  have pos := positive H p hp S
  have newPos := positive H p hp (insert v S)
  have eq := update H p S fresh
  have le := drop_le H p hp S v
  have one : 0<degree H v := by
    rw [←star_card]
    exact card_pos.mpr ⟨_,ExactOneChordDensity.in_star H hp v⟩
  generalize hd : degree H v=d at *
  generalize hr : dropRank H p S v=r at *
  interval_cases d <;> interval_cases r <;> norm_num at * <;> omega

theorem certificate (H : Edges n) (p : Perm n) (hp : Supported H p) (cap : ∀ v, degree H v≤4)
    (S : Finset (Vertex n)) :
    cost H p ∅≤2^S.card*cost H p S ∧
    (cost H p ∅=2^S.card*cost H p S → ∀ v∈S, degree H v=4) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert v S fresh ih =>
    have h := half_step H p hp S fresh (cap v)
    have chain := Nat.mul_le_mul_left (2^S.card) h.1
    rw [card_insert_of_notMem fresh,pow_succ,Nat.mul_assoc]
    refine ⟨ih.1.trans chain,?_⟩
    intro eq a ha
    have eq1 := Nat.le_antisymm ih.1 (eq ▸ chain)
    have eq2 : cost H p S=2*cost H p (insert v S) :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^S.card) (eq1.symm.trans eq)
    rcases mem_insert.mp ha with rfl|old
    · exact h.2 eq2
    · exact ih.2 eq1 _ old

theorem budget_forces (H : Edges n) (p : Perm n) (hp : Supported H p) (cap : ∀ v, degree H v≤4)
    (S : Finset (Vertex n)) (k : ℕ) (budget : S.card≤k) (target : 2^k*cost H p S≤cost H p ∅) :
    S.card=k ∧ ∀ v∈S, degree H v=4 := by
  have cert := certificate H p hp cap S
  have pw := Nat.pow_le_pow_right (by decide : 0<2) budget
  have rev := Nat.le_of_mul_le_mul_right (cert.1.trans' target) (positive H p hp S)
  have eq := Nat.pow_right_injective (by decide : 2≤2) (Nat.le_antisymm pw rev)
  exact ⟨eq,cert.2 (Nat.le_antisymm cert.1 (eq ▸ target))⟩

end D5.S3.Geometry.AngularReadouts.ExactOneQuarticThreshold
