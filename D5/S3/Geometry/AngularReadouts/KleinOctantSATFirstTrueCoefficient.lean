/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueCoefficient
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueCoefficient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mark each selected vertex with a common indeterminate in the pinned numbered face partition. Its degree is bounded by the number of blocks; the coefficient at the block count is the weighted model sum. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCoefficient
open Complexity.SAT Finset Polynomial KleinOctantSATClauseFreeVariables KleinOctantSATFirstTrueTable
open KleinOctantSATFirstTrueWeights KleinOctantSATFirstTrueGraph KleinOctantSATFirstTrueBijection
open KleinOctantSATPathIndependentQuota (size)
open scoped Classical
set_option autoImplicit false
variable (f : CNF)
abbrev Index := Fin (table f).vertices
abbrev Sets := {s : Fin (table f).vertices → Bool // KleinOctantSATPathIndependentEncoding.Independent
  (KleinOctantSATPathGraphFiles.endpoints (table f)) s}

theorem size_le (s : Sets f) : size s.val ≤ quota f := by
  let g : {i // s.val i = true} → Block f := fun i => block f ((number f).symm i.val)
  have inj : Function.Injective g := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    have bad := same_block f eq (fun h => ne ((number f).symm.injective h))
    apply (independent_iff f s.val).mp s.property _ _ _ _ bad
    · change s.val ((number f) ((number f).symm i.val)) = true
      exact (congrArg s.val ((number f).apply_symm_apply i.val)).trans i.property
    · change s.val ((number f) ((number f).symm j.val)) = true
      exact (congrArg s.val ((number f).apply_symm_apply j.val)).trans j.property
  simpa only [Fintype.card_subtype,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,size,quota]
    using Fintype.card_le_of_injective g inj

variable {R : Type} [CommSemiring R]
noncomputable def face (u : Index f → R) : R :=
  let T := table f
  let idx := KleinOctantSATBipyramidNumbering.vertex (KleinOctantSATPathGraphCircuit.G
    (KleinOctantSATPathGraphFiles.endpoints T)) (KleinOctantSATPathGraphFiles.vertexNumber T.vertices T.rows)
    (KleinOctantSATPathGraphFiles.edgeNumber T.vertices T.rows)
  ∑ z : KleinOctantSATAxisFacePropagation.Solution (KleinOctantSATPathGraphFiles.target T).atIndex,
    ∏ i,KleinOctantSATPinnedPathWeights.unary (KleinOctantSATPathIndependentProjection.activity u)
      (idx.symm i) (z.val i)

theorem expand (u : Index f → R) : face f u =
    ∑ s : Sets f, ∏ i, if s.val i then u i else 1 :=
  KleinOctantSATPathGraphFiles.project (table f) u

variable (w : Var f → Bool → R)
def localWeight (i : Index f) := weight f w ((number f).symm i)
def mass (s : Index f → Bool) := ∏ i, if s i then localWeight f w i else 1

noncomputable def curve : R[X] := face f (fun i => C (localWeight f w i) * X)

theorem curve_expand : curve f w =
    ∑ s : Sets f, C (mass f w s.val) * X^(size s.val) := by
  rw [curve,expand]
  apply sum_congr rfl
  intro s _
  rw [mass,←prod_filter,←prod_filter,prod_mul_distrib,map_prod]
  simp [size]

theorem degree_bound : (curve f w).natDegree ≤ quota f := by
  rw [curve_expand]
  apply natDegree_sum_le_of_forall_le
  intro s _
  exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow_le _).trans (size_le f s))

theorem coefficient : (curve f w).coeff (quota f) = ∑ a : Sat f, ∏ v, w v (a.val v) := by
  classical
  rw [curve_expand,finsetSum_coeff,←weighted]
  let good := univ.filter (fun s : Sets f => quota f ≤ size s.val)
  have per (s : Sets f) :
      (C (mass f w s.val) * X^size s.val).coeff (quota f) =
      if quota f ≤ size s.val then mass f w s.val else 0 := by
    have le := size_le f s
    by_cases h : quota f ≤ size s.val
    · simp [coeff_C_mul,coeff_X_pow,le_antisymm le h]
    · simp [coeff_C_mul,coeff_X_pow,h,show quota f ≠ size s.val by omega]
  simp_rw [per]
  rw [←sum_filter]
  change (∑ s ∈ good, mass f w s.val) = _
  rw [sum_subtype good (p := fun s : Sets f => quota f ≤ size s.val) (fun s => by simp [good])]
  let e : {s : Sets f // quota f ≤ size s.val} ≃ FileSet f :=
    Equiv.subtypeSubtypeEquivSubtypeInter (KleinOctantSATPathIndependentEncoding.Independent
      (KleinOctantSATPathGraphFiles.endpoints (table f))) (fun s => quota f ≤ size s)
  exact e.sum_comp (fun s : FileSet f => mass f w s.val)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCoefficient
