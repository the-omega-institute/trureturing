/- GID: D5/S3/Geometry/AngularReadouts/BlueprintRookProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BlueprintRookProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On the marked rook board the weighted literal reader sum equals a known power of six times the permanent. -/
import D5.S3.Geometry.AngularReadouts.BlueprintConflictFilter
import D5.S3.Geometry.AngularReadouts.ThreeLiteralReverseProjection

namespace D5.S3.Geometry.AngularReadouts.BlueprintRookProjection
open BlueprintConflictFilter ThreeLiteralWireContraction ThreeLiteralRookClauses
open ThreeLiteralReverseProjection ThreeLiteralWitnessPolynomial MvPolynomial
open scoped BigOperators
set_option autoImplicit false

variable {v m n : ℕ}

def pairs (F : Formula v m) (a : Assignment v) : List (Bool × Bool) :=
  List.ofFn (fun c => (!reads a (F (c,0)), !reads a (F (c,1))))

private theorem no_conflict (F : Formula v m) (a : Assignment v)
    (dup : ∀ c, F (c,1) = F (c,2)) :
    true ∉ (pairs F a).map (fun xy => xy.1 && xy.2) ↔ (toCNF F).eval a = true := by
  rw [eval_iff]
  change _ ↔ ∀ c, ∃ p, reads a (F (c,p)) = true
  simp only [pairs, List.map_ofFn, List.mem_ofFn, Function.comp_apply, not_exists]
  apply forall_congr'
  intro c
  simp [Fin.exists_fin_succ, ← dup c]
  cases reads a (F (c,0)) <;> cases reads a (F (c,1)) <;> decide

private theorem marked_dup (n : ℕ) (c : Fin (Clauses n + Area n)) :
    markedBoard n (c,1) = markedBoard n (c,2) := by
  simp only [markedBoard]
  cases finSumFinEquiv.symm c <;> rfl

theorem normalized (F : Formula v m) (a : Assignment v)
    (dup : ∀ c, F (c,1) = F (c,2)) :
    rawSum (pairs F a) (address 0 0) =
      if (toCNF F).eval a then (6:ℤ)^m else 0 := by
  rw [raw_conflict_filter, show (pairs F a).length = m by simp [pairs]]
  have b := no_conflict F a dup
  by_cases h : (toCNF F).eval a = true
  · simp [b.mpr h,h]
  · have k : true ∈ (pairs F a).map (fun xy => xy.1 && xy.2) := by tauto
    simp [h, k]

/-- The raw endpoint computation runs on each board assignment, with all
    the private choices and the single signed endpoint bit summed inside. -/
theorem reader_permanent {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin n) (Fin n) R) :
    (∑ a : Assignment (Area n+n), (rawSum (pairs (markedBoard n) a) (address 0 0) : R) *
      ∏ i, if a i then substitution A i else 1) =
    (6:R)^(Clauses n+Area n) * A.permanent := by
  classical
  rw [← marked_permanent A, eval_witness, Finset.mul_sum]
  simp_rw [normalized _ _ (marked_dup n)]
  simp_rw [apply_ite (fun z : ℤ => (z : R)), Int.cast_pow, Int.cast_ofNat, Int.cast_zero,
    ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

end D5.S3.Geometry.AngularReadouts.BlueprintRookProjection
