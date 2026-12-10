/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallSieveInterpolation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallSieveInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Group surviving rectangle products by the number of deleted vertices. Lagrange coefficients over n squared plus one rational samples recover the permanent from their signed layer totals. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallEdgeSieve
import D5.S3.Geometry.AngularReadouts.SignedPermanentInterpolation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSieveInterpolation
set_option autoImplicit false

open Finset Polynomial KleinOctantSATHallEdgeSieve
variable {n : ℕ}

noncomputable def slice (A : Board n) (t : ℕ) (z : ℚ) :=
  ∑ D ∈ (univ : Finset (Vert n)).powersetCard t, (maskProduct A D).eval z

theorem by_size (A : Board n) (z : ℚ) :
    (sieve A).eval z = ∑ t ∈ range (2*n+1),(-1:ℚ)^t*slice A t z := by
  classical
  simp only [sieve,eval_finsetSum,eval_mul,eval_C]
  have lands (D : Finset (Vert n)) (_ : D∈univ) : D.card∈range (2*n+1) := by
    simpa [Vert,two_mul,Nat.lt_succ_iff] using D.card_le_univ
  rw [←Finset.sum_fiberwise_of_maps_to lands (fun D => (-1:ℚ)^D.card*(maskProduct A D).eval z)]
  apply sum_congr rfl
  intro t _
  rw [slice,mul_sum]
  apply sum_congr
  · ext D; simp
  · intro D h
    rw [(mem_powersetCard.mp h).2]

theorem degree (A : Board n) : (sieve A).natDegree≤n*n := by
  apply natDegree_sum_le_of_forall_le
  intro D _
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_prod_le ..).trans
  have le (p : Fin n × Fin n) : (1+C (A p.1 p.2)*X).natDegree≤1 := by
    apply (natDegree_add_le ..).trans
    exact max_le (by simp) ((natDegree_C_mul_le ..).trans_eq natDegree_X)
  have cards := Finset.sum_le_sum (s:=survives D) (fun p _ => le p)
  exact (by simpa using cards : _ ≤ (survives D).card).trans (by
    simpa [KleinOctantSATBalancedCellPacking.Cell] using (survives D).card_le_univ)

noncomputable def multiplier (j : Fin (n*n+1)) : ℚ :=
  (Lagrange.basis univ SignedPermanentInterpolation.node j).coeff n

theorem read_layers (A : Board n) : A.permanent =
    ∑ j : Fin (n*n+1),multiplier j * ∑ t ∈ range (2*n+1),
      (-1:ℚ)^t*slice A t (SignedPermanentInterpolation.node j) := by
  let node := @SignedPermanentInterpolation.node (n*n)
  have inj : Function.Injective node := fun i j h => Fin.ext (Nat.cast_injective h)
  have deg : (sieve A).degree < ↑(univ : Finset (Fin (n*n+1))).card := by
    apply degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    simpa using Nat.lt_succ_of_le (degree A)
  have eq := congrArg (fun P : ℚ[X] => P.coeff n) (Lagrange.eq_interpolate inj.injOn deg)
  simpa only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_mul_C,coeff_C_mul,←permanent,by_size,multiplier,node,mul_comm] using eq


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSieveInterpolation
