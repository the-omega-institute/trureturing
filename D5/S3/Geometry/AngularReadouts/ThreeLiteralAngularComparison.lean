/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralAngularComparison
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralAngularComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A binary one-row signed angular instance compares the satisfying counts of two independently sized three-literal formulas. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralGraphCount
import D5.S3.Geometry.AngularReadouts.OneRowBinaryInstance

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralAngularComparison
open ThreeLiteralWireContraction ThreeLiteralSourceMatrix ThreeLiteralGraphCount ThreeLiteralClauseFactors
open PermanentSuffixChain OneRowEncodingBounds OneRowBinaryInstance
open scoped Classical
set_option autoImplicit false
variable {n m k l : ℕ}

noncomputable def satCount (F : Formula n m) := Fintype.card {a : Assignment n // (toCNF F).eval a = true}
private noncomputable def number (n m : ℕ) := Fintype.equivFinOfCardEq (vertex_count (n := n) (m := m))
noncomputable def source (F : Formula n m) : Sq (n+7*m) := Matrix.of fun i j =>
  (adjacency (arrange F) ((number n m).symm i) ((number n m).symm j) : ℚ)

theorem source_count (F : Formula n m) : (source F).permanent = (12 : ℚ)^m * satCount F := by
  have transfer := matching_reindex (number n m).symm (number n m).symm
    (fun i j => adjacency (arrange F) i j)
  have eq : (source F).permanent = ((adjacency (arrange F)).permanent : ℚ) := by
    change _ = (ThreeLiteralResidualMatching.matching (fun i j => adjacency (arrange F) i j) : ℚ)
    rw [transfer]
    simp only [Matrix.permanent,source,Matrix.of_apply,ThreeLiteralResidualMatching.matching,
      Int.cast_sum,Int.cast_prod]
  rw [eq,graph_count]
  push_cast
  rfl

theorem source_fits (F : Formula n m) (i j : Fin (n+7*m)) : Fits 3 (source F i j) := by
  let z := adjacency (arrange F) ((number n m).symm i) ((number n m).symm j)
  have hb : -1 ≤ z ∧ z ≤ 5 := entry_bounds _ _ _
  change Fits 3 (z : ℚ)
  refine ⟨z.natAbs,1,by decide,?_,by simp [Nat.cast_natAbs]⟩
  omega

private theorem scale_fits (j t : ℕ) (hj : j ≤ t) : Fits (4*t+3) ((12 : ℚ)^j) := by
  refine ⟨12^j,1,by decide,?_,by simp,by simp⟩
  calc
    12^j ≤ (2^4)^j := Nat.pow_le_pow_left (by decide) j
    _ = 2^(4*j) := (pow_mul _ _ _).symm
    _ < 2^(4*t+3) := Nat.pow_lt_pow_right (by decide) (by omega)

def orderBound (s : ℕ) := (s+1)*(s*(s+1)+4)
def width (n m k l : ℕ) := (4*max m l+3)+max (n+7*m) (k+7*l)+2

noncomputable def value {s w : ℕ} (P : Payload s w) :=
  GridPortPartition.partition (fun c : GridIncidence.Cell s =>
    SignedRowPartition.matrix P.matrix P.row P.columns 1 c.1 c.2)

/-- Positive scaling cancels the independent clause powers, so signs and equality
both survive storing and reading the file. -/
theorem compare_files (F : Formula n m) (G : Formula k l) :
    ∃ (s : ℕ) (P : Payload s (width n m k l)) (K : ℚ),
      2*s ≤ 2+orderBound (n+7*m)+orderBound (k+7*l) ∧
      P.file.length = 2*(width n m k l)*s*s+s+3*s.size+2*(width n m k l).size+2 ∧
      readFile P.file = some ⟨s,_,P⟩ ∧ 0 < K ∧
      value P = K*((satCount F : ℚ)-satCount G) := by
  let t := max m l
  obtain ⟨s,P,K,dim,bits,read,pos,val⟩ := encoded_comparison (source F) (source G)
    ((12 : ℚ)^l) ((12 : ℚ)^m)
    (fun i j => (source_fits F i j).mono (show 3 ≤ 4*t+3 by omega))
    (fun i j => (source_fits G i j).mono (show 3 ≤ 4*t+3 by omega))
    (scale_fits l t (Nat.le_max_right _ _)) (scale_fits m t (Nat.le_max_left _ _))
  refine ⟨s,P,K*((12 : ℚ)^l*12^m),dim,bits,read,by positivity,?_⟩
  change value P = _ at val
  apply val.trans
  rw [source_count,source_count]
  ring

private def contradiction : Formula 1 2 := fun o => (0,o.1 == 0)

private theorem contradiction_count : satCount contradiction = 0 := by
  let : IsEmpty {a : Assignment 1 // (toCNF contradiction).eval a = true} :=
    ⟨fun ⟨a,ha⟩ => (by decide +kernel : ∀ a : Assignment 1, (toCNF contradiction).eval a ≠ true) a ha⟩
  simp [satCount]

theorem sat_file (F : Formula n m) :
    ∃ (s : ℕ) (P : Payload s (width n m 1 2)),
      2*s ≤ 2+orderBound (n+7*m)+orderBound 15 ∧ readFile P.file = some ⟨s,_,P⟩ ∧
      (0 < value P ↔ ∃ a : Assignment n, (toCNF F).eval a = true) := by
  obtain ⟨s,P,K,dim,_,read,pos,val⟩ := compare_files F contradiction
  refine ⟨s,P,dim,read,?_⟩
  rw [val,contradiction_count,Nat.cast_zero,sub_zero,mul_pos_iff_of_pos_left pos,Nat.cast_pos]
  exact Fintype.card_pos_iff.trans nonempty_subtype

end D5.S3.Geometry.AngularReadouts.ThreeLiteralAngularComparison
