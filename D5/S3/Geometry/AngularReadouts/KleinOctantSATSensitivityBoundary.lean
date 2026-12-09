/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSensitivityBoundary
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSensitivityBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At an actual dyadic threshold for the number of avoiding matchings, a coherent perturbation of one column of size at most one over twice the total matching count reaches zero. The complete graph gives the factorial scale at every positive order. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATDataPrecision

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSensitivityBoundary
set_option autoImplicit false

open KleinOctantSATDataPrecision KleinOctantSATMatrixReadout KleinOctantSATOneEdgeCancellation
open KleinOctantSATRootOracle KleinOctantSATSignCounting KleinOctantSATUnitColumn
open KleinOctantSATDyadicSign KleinOctantSATCountingQueries
variable {q : ℕ}

theorem column_dist (x : Query q) (u v : ℚ) (i j) :
    |column x u i j-column x v i j|≤|u-v| := by
  unfold column
  split_ifs <;> first | (rw [show -u- -v= -(u-v) by ring,abs_neg]) | (rw [show (1-u)-(1-v)= -(u-v) by ring,abs_neg]) | simp [abs_nonneg]

/-- The critical dyadic query for the true count a loses its negative sign if
the shared parameter is moved down to the exact boundary a/N. -/
theorem boundary (x : Query q) (used : 0<(through x.1 x.2).card) :
    let N := (matchings x.1).card
    let a := (around x.1 x.2).card
    let p := probe x N a
    let s := (a:ℚ)/N
    0 ≤ s ∧ s ≤ 1 ∧ value (column x (dyadic p))<0 ∧ value (column x s)=0 ∧
      ∀ i j, |column x (dyadic p) i j-column x s i j|≤1/(2*(N:ℚ)) := by
  let N := (matchings x.1).card
  let a := (around x.1 x.2).card
  let p := probe x N a
  have sum := counts x.1 x.2
  have lt : a<N := by dsimp [a,N]; omega
  have n : 0<(N:ℚ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨lo,hi⟩ := rounding x (N:=N) rfl lt
  change (a:ℚ)-a-1/2≤value (column x (dyadic p)) at lo
  change value (column x (dyadic p))<(a:ℚ)-a-1/2+1/4 at hi
  have eq := readout x (dyadic p)
  change value (column x (dyadic p))=(a:ℚ)-dyadic p*N at eq
  have z : value (column x ((a:ℚ)/N))=0 := by
    rw [readout]
    change (a:ℚ)-((a:ℚ)/N)*N=0
    rw [div_mul_cancel₀ _ n.ne',sub_self]
  refine ⟨div_nonneg (Nat.cast_nonneg a) n.le,(div_le_one n).mpr (by exact_mod_cast lt.le),by linarith,z,?_⟩
  intro i j
  apply (column_dist x (dyadic p) ((a:ℚ)/N) i j).trans
  have id : (dyadic p-(a:ℚ)/N)*N= -value (column x (dyadic p)) := by
    rw [sub_mul,div_mul_cancel₀ _ n.ne',eq]; ring
  apply (le_div_iff₀ (mul_pos (by norm_num) n)).mpr
  rw [show |dyadic p-(a:ℚ)/N| *(2*N)=2*|(dyadic p-(a:ℚ)/N)*N| by rw [abs_mul,abs_of_pos n]; ring,id,
    abs_neg,abs_of_nonpos (by linarith : value (column x (dyadic p))≤0)]
  linarith

theorem full_boundary (e : Edge q) :
    ∃ u v : ℚ, (0 ≤ u ∧ u ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1) ∧
      value (column (full q,e) u)<0 ∧ value (column (full q,e) v)=0 ∧
      ∀ i j, |column (full q,e) u i j-column (full q,e) v i j|≤1/(2*(q.factorial:ℚ)) := by
  let p : Perm q := Equiv.swap e.1 e.2
  have mem : p∈through (full q) e := by
    simp [p,through,matchings,full,Equiv.swap_apply_right]
  have h := boundary (full q,e) (Finset.card_pos.mpr ⟨p,mem⟩)
  dsimp only at h
  have full_count : (matchings (full q)).card=q.factorial := by simp [full,matchings,Fintype.card_perm]
  obtain ⟨l,r,neg,zero,dist⟩ := h
  exact ⟨_,_,unit _,⟨l,r⟩,neg,zero,by convert dist using 1; rw [full_count]⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATSensitivityBoundary
