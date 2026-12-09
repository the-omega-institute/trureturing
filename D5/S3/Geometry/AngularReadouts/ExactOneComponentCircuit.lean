/- GID: D5/S3/Geometry/AngularReadouts/ExactOneComponentCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneComponentCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Substituting the actual entries into Ryser's Boolean expansion and multiplying the component permanents gives rational arithmetic circuits exponential only in the maximum component size. -/
import D5.S3.Geometry.AngularReadouts.ExactOneMatchingComponents
import D5.S3.Geometry.AngularReadouts.MatchingBlockComposition
import D5.S3.Combinatorics.AlgebraicComplexity.Paper.Ryser

namespace D5.S3.Geometry.AngularReadouts.ExactOneComponentCircuit
open ExactOneMatchingComponents ExactOneMatchingSupport ExactOneMatchingWeights SignedMatchingIsolation
open MvPolynomial Finset Nc
set_option autoImplicit false
variable {V : Type} {k n : ℕ}

private def sign (e : Fin k → Bool) : ℚ := ∏ j, ((-1:ℚ)+2*(if e j then 1 else 0))

private theorem ryser (M : Matrix (Fin k) (Fin k) (MvPolynomial V ℚ)) :
    M.permanent = ∑ e : Fin k → Bool, (∏ i, ∑ j, if e j then M i j else 0)*C (sign e) := by
  rw [←aeval_genPerm M,Paper.genPerm_eq_ryser,map_sum]
  apply sum_congr rfl
  intro e _
  simp only [Paper.ryserWit,bits_mul,bits_prod,bits_sum,bits_inr,bits_inl,bits_add,bits_C,
    map_mul,map_sum,map_prod,map_add,aeval_X,aeval_C,apply_ite,map_one,map_zero,sign]
  congr 1
  · apply prod_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    cases e j <;> simp

/-- One Boolean subset per Ryser summand. Inputs, constants and binary gates are counted. -/
def blockCost (k s : ℕ) := 2^k*(k*(k*(s+1)+2)+4)+1

private theorem block_size (M : Matrix (Fin k) (Fin k) (MvPolynomial V ℚ)) (s : ℕ)
    (inputs : ∀ i j, CSize (M i j) s 1) (hs : 1 ≤ s) : CSize M.permanent (blockCost k s) k := by
  rw [ryser]
  have entry (e : Fin k → Bool) (i j) : CSize (if e j then M i j else 0) s 1 := by
    split
    · exact inputs i j
    · simpa using (CSize.const (X:=V) (0:ℚ)).mono hs (Nat.zero_le 1)
  have term (e : Fin k → Bool) :=
    (CSize.prod univ fun i _ => CSize.sum univ fun j _ => entry e i j).mul (CSize.const (sign e))
  have h := CSize.sum univ fun e _ => term e
  simpa [blockCost,Fintype.card_fun,Nat.add_assoc] using h

theorem size {E : Edges n} (p : Perm n) (base : Supported E p) (A : Matrix (Fin n) (Fin n) (MvPolynomial V ℚ))
    (s w : ℕ) (hs : 1 ≤ s) (inputs : ∀ i j, CSize (A i j) s 1)
    (width : ∀ b, Fintype.card (Block E p b) ≤ w) :
    CSize (total E A) (n*(blockCost w s+1)+1) n := by
  classical
  have mask (i j) : CSize (masked E A i j) s 1 := by
    unfold masked
    split
    · exact inputs i j
    · simpa using (CSize.const (X:=V) (0:ℚ)).mono hs (Nat.zero_le 1)
  have per (b : Fin n) : CSize (blockMatrix E p b A).permanent (blockCost w s) w := by
    let u := (Fintype.equivFin (Block E p b)).symm
    rw [←MatchingBlockComposition.relabel u]
    apply (block_size _ s (fun i j => mask (p (u i).val) (u j).val) hs).mono _ (width b)
    unfold blockCost
    gcongr <;> exact width b
  constructor
  · rw [factor E p base A]
    simpa using (CSize.prod univ fun b _ => per b).1
  · rw [masked_permanent,Matrix.permanent]
    have direct := CSize.sum univ fun q (_ : q∈(univ : Finset (Perm n))) =>
      CSize.prod univ fun j _ => mask (q j) j
    simpa using direct.2

end D5.S3.Geometry.AngularReadouts.ExactOneComponentCircuit
