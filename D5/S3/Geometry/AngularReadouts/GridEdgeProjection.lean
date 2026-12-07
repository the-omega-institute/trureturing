/- GID: D5/S3/Geometry/AngularReadouts/GridEdgeProjection
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/GridEdgeProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Giving each edge an independent variable produces a polynomial whose coefficient and variable substitution is exactly the matrix permanent over the rationals. -/
import D5.S3.Geometry.AngularReadouts.GridEdgePermanent

namespace D5.S3.Geometry.AngularReadouts.GridEdgeProjection
open D5.S3.Geometry.AngularReadouts
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open GridIncidence GridPortPartition MvPolynomial
open scoped Classical
set_option autoImplicit false
variable {n : ℕ}

private noncomputable def slope (h : Active n → Address) (e : EdgeId n) : ℚ :=
  coupling 2 (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2) - 1

/-- One independent indeterminate per edge, with every active vertex summed freely. -/
noncomputable def polynomial (n : ℕ) : MvPolynomial (EdgeId n) ℚ :=
  ∑ h : Active n → Address, ∏ e : EdgeId n, (1 + (X e - 1) * C (slope h e))

/-- A fixed edge is specialized to its rational coefficient; a data edge retains its
matrix indeterminate. The combinatorial label is shared with the executable export. -/
noncomputable def substitution (e : EdgeId n) : MvPolynomial (Cell n) ℚ :=
  (label e).elim C X

private theorem eval_substitution (v : Cell n → ℚ) (e : EdgeId n) :
    eval v (substitution e) = (label e).elim id v := by
  unfold substitution
  cases label e <;> simp

private theorem affine (t : ℚ) (i j : Address) : 1+(t-1)*(coupling 2 i j-1) = coupling t i j := by
  unfold coupling
  ring

theorem eval_projection (v : Cell n → ℚ) :
    eval v (eval₂Hom C substitution (polynomial n)) = GridPortPartition.partition v := by
  rw [partition_records]
  simp only [polynomial,map_sum,map_prod,map_add,map_mul,map_one,map_sub,eval₂Hom_X',eval₂Hom_C,
    eval_C,eval_substitution,slope,affine]

theorem projection_eq_permanent (n : ℕ) :
    eval₂Hom C substitution (polynomial n) =
      (Matrix.of (fun i j : Fin n => (X (i,j) : MvPolynomial (Cell n) ℚ))).permanent := by
  let : Infinite ℚ := Infinite.of_injective (fun k : ℕ => (k : ℚ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  rw [eval_projection]
  simpa only [Matrix.permanent,Matrix.of_apply,map_sum,map_prod,eval_X] using
    GridEdgePermanent.partition_eq_permanent (Matrix.of fun i j : Fin n => v (i,j))

/-- Each shared site is a terminal or attachment. A port has at most 87 interior sites
and a data leaf has one. Thus the six bits for each vertex have quadratic total length. -/
theorem vertex_bound (n : ℕ) : Fintype.card (Active n) ≤ 89 * (9450*(10*n^2+6*n)) + 2*n^2 := by
  classical
  have pub : (shared n).card ≤ Fintype.card (PortId n) * 2 + Fintype.card (Cell n) := by
    unfold shared
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_bool] using
        (Finset.card_image_le (f := fun q : PortId n × Bool => terminal q.1 q.2) (s := Finset.univ))
    · exact Finset.card_image_le.trans_eq Finset.card_univ
  have per (p : PortId n) : Fintype.card (Inner (.inl p)) ≤ 87 := by
    change Fintype.card (LatticePortSites.Interior (RawBilinearPort.parameters (port p).matrix).1.length) ≤ 87
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    exact Nat.add_le_add_right (RawBilinearPort.parameters_spec _).2.1 11
  have hidden := Finset.sum_le_sum (s := Finset.univ) (fun p _ => per p)
  have leaf (c : Cell n) : Fintype.card (Inner (.inr c)) = 1 := Fintype.card_unit
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hidden
  change Fintype.card (↥(shared n) ⊕ Sigma (@Inner n)) ≤ _
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.sum_sum_type,Fintype.card_coe]
  simp only [leaf,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  have cells : Fintype.card (Cell n) = n^2 := by simp [Cell,Fintype.card_prod,pow_two]
  rw [cells] at pub
  rw [← port_count,cells]
  omega

noncomputable def addressBits : Address ≃ (Fin 6 → Bool) :=
  Fintype.equivOfCardEq (by simp [Address])

theorem witness_length (n : ℕ) :
    Fintype.card (Active n × Fin 6) ≤ 6*(89*(9450*(10*n^2+6*n))+2*n^2) := by
  rw [Fintype.card_prod,Fintype.card_fin,mul_comm]
  exact Nat.mul_le_mul_left _ (vertex_bound n)

end D5.S3.Geometry.AngularReadouts.GridEdgeProjection
