/- GID: D5/S3/LinearAlgebra/Matrix/SkewFiveRankTwo
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/SkewFiveRankTwo
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: A continuous even tangent field on the three-sphere gives a rank-two direction in a four-parameter skew family of order five. -/

import D5.S3.StatisticalMechanics.BoseSelectionFixedBathConstruction
import D5.S3.Topology.Antipodal.PairedSphereChains
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.MetricSpace.HausdorffDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Metric Set Submodule
open scoped RealInnerProductSpace

namespace D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo

open D5.S3.StatisticalMechanics.BoseSelectionCubicTwoBathRefutation
  (pfaffianVector pfaffian_kernel)
open D5.S3.StatisticalMechanics.BoseSelectionFixedBathConstruction (rank_four_of_fivePfaffian)

private theorem exists_avoids_signed_range
    (p : (Fin 4 → ℝ) → Fin 5 → ℝ) (hp : Differentiable ℝ p) :
    ∃ u, u ∉ range p ∧ -u ∉ range p := by
  have hpos : dimH (range p) ≤ 4 := by simpa using hp.dimH_range_le
  have hnegF : Differentiable ℝ (fun v => -p v) := fun v => (hp v).neg
  have hneg : dimH (range (fun v => -p v)) ≤ 4 := by simpa using hnegF.dimH_range_le
  have hsmall : dimH (range p ∪ range (fun v => -p v)) ≤ 4 := by
    rw [dimH_union]
    exact max_le hpos hneg
  have hproper : range p ∪ range (fun v => -p v) ≠ univ := by
    intro h
    rw [h, Real.dimH_univ_pi_fin] at hsmall
    norm_num at hsmall
  obtain ⟨u, hu⟩ := Set.nonempty_compl.mpr hproper
  have hu₁ : u ∉ range p := fun h => hu (Or.inl h)
  have hu₂ : -u ∉ range p := by
    rintro ⟨v, hv⟩
    exact hu (Or.inr ⟨v, by change -p v = u; rw [hv, neg_neg]⟩)
  exact ⟨u, hu₁, hu₂⟩

private theorem exists_line_disjoint_quadratic_range
    (p : (Fin 4 → ℝ) → Fin 5 → ℝ) (hp : Differentiable ℝ p)
    (hsmul : ∀ (t : ℝ) v, p (t • v) = t ^ 2 • p v) :
    ∃ u, u ≠ 0 ∧ ∀ v (t : ℝ), t ≠ 0 → p v ≠ t • u := by
  obtain ⟨u, hpos, hneg⟩ := exists_avoids_signed_range p hp
  have hpzero : p 0 = 0 := by simpa using hsmul 0 0
  refine ⟨u, ?_, ?_⟩
  · rintro rfl
    exact hpos ⟨0, hpzero⟩
  · intro v t ht hv
    rcases lt_or_gt_of_ne ht with ht | ht
    · let s := Real.sqrt ((-t)⁻¹)
      have hs : s ^ 2 = (-t)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (neg_nonneg.mpr ht.le))
      have htinv : (-t)⁻¹ * t = -1 := by
        rw [inv_neg, neg_mul, inv_mul_cancel₀ (ne_of_lt ht)]
      apply hneg
      refine ⟨s • v, ?_⟩
      rw [hsmul, hs, hv, smul_smul, htinv, neg_one_smul]
    · let s := Real.sqrt (t⁻¹)
      have hs : s ^ 2 = t⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ht.le)
      apply hpos
      refine ⟨s • v, ?_⟩
      rw [hsmul, hs, hv, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]

private def fourPairing (A : Matrix (Fin 5) (Fin 5) ℝ) (v : Fin 4 → Fin 5) : ℝ :=
  A (v 0) (v 1) * A (v 2) (v 3) -
  A (v 0) (v 2) * A (v 1) (v 3) +
  A (v 0) (v 3) * A (v 1) (v 2)

private theorem fourPairing_swap (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hskew : ∀ i j, A j i = -A i j) (v : Fin 4 → Fin 5)
    (i j : Fin 4) (hne : i ≠ j) :
    fourPairing A (v ∘ Equiv.swap i j) = -fourPairing A v := by
  have h01 := hskew (v 0) (v 1)
  have h02 := hskew (v 0) (v 2)
  have h03 := hskew (v 0) (v 3)
  have h12 := hskew (v 1) (v 2)
  have h13 := hskew (v 1) (v 3)
  have h23 := hskew (v 2) (v 3)
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hne rfl).elim
    | norm_num [fourPairing, Function.comp_apply, Equiv.swap_apply_def]
      simp only [h01, h02, h03, h12, h13, h23]
      ring

private theorem fourPairing_perm_zero (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hskew : ∀ i j, A j i = -A i j) (v : Fin 4 → Fin 5)
    (hv : fourPairing A v = 0) (σ : Equiv.Perm (Fin 4)) :
    fourPairing A (v ∘ σ) = 0 := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact hv
  | mul_swap σ i j hij hσ =>
    change fourPairing A ((v ∘ σ) ∘ Equiv.swap i j) = 0
    rw [fourPairing_swap A hskew (v ∘ σ) i j hij, hσ, neg_zero]

private theorem fourPairing_sorted_zero (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hp : pfaffianVector A = 0) (v : Fin 4 → Fin 5) (hv : StrictMono v) :
    fourPairing A v = 0 := by
  have hv01 : v 0 < v 1 := hv (by decide)
  have hv12 : v 1 < v 2 := hv (by decide)
  have hv23 : v 2 < v 3 := hv (by decide)
  have hlist :
      (v 0 = 1 ∧ v 1 = 2 ∧ v 2 = 3 ∧ v 3 = 4) ∨
      (v 0 = 0 ∧ v 1 = 2 ∧ v 2 = 3 ∧ v 3 = 4) ∨
      (v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 3 ∧ v 3 = 4) ∨
      (v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 2 ∧ v 3 = 4) ∨
      (v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 2 ∧ v 3 = 3) := by omega
  rcases hlist with h | h | h | h | h
  · have hh := congrFun hp 0
    simpa [fourPairing, h.1, h.2.1, h.2.2.1, h.2.2.2, pfaffianVector] using hh
  · have hh := congrFun hp 1
    have hn := neg_eq_zero.mpr hh
    simpa [fourPairing, h.1, h.2.1, h.2.2.1, h.2.2.2, pfaffianVector] using hn
  · have hh := congrFun hp 2
    simpa [fourPairing, h.1, h.2.1, h.2.2.1, h.2.2.2, pfaffianVector] using hh
  · have hh := congrFun hp 3
    have hn := neg_eq_zero.mpr hh
    simpa [fourPairing, h.1, h.2.1, h.2.2.1, h.2.2.2, pfaffianVector] using hn
  · have hh := congrFun hp 4
    simpa [fourPairing, h.1, h.2.1, h.2.2.1, h.2.2.2, pfaffianVector] using hh

private theorem fourPairing_eq_zero (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hskew : ∀ i j, A j i = -A i j) (hp : pfaffianVector A = 0)
    (v : Fin 4 → Fin 5) : fourPairing A v = 0 := by
  by_cases hv : Function.Injective v
  · let σ := Tuple.sort v
    have hs : StrictMono (v ∘ σ) :=
      (Tuple.monotone_sort v).strictMono_of_injective (hv.comp σ.injective)
    have hz := fourPairing_perm_zero A hskew (v ∘ σ)
      (fourPairing_sorted_zero A hp _ hs) σ.symm
    have hcomp : (v ∘ σ) ∘ σ.symm = v := by
      funext i
      exact congrArg v (σ.apply_symm_apply i)
    rwa [hcomp] at hz
  · obtain ⟨i, j, he, hij⟩ : ∃ i j, v i = v j ∧ i ≠ j := by
      by_contra! h
      exact hv fun _ _ he => h _ _ he
    have hsame : v ∘ Equiv.swap i j = v := by
      funext k
      by_cases hki : k = i
      · subst k
        simpa using he.symm
      by_cases hkj : k = j
      · subst k
        simpa using he
      · simp [Equiv.swap_apply_def, hki, hkj]
    have hneg := fourPairing_swap A hskew v i j hij
    rw [hsame] at hneg
    linarith

/-- Vanishing of the signed principal Pfaffian vector forces a real skew matrix
of order five to have rank at most two. -/
private theorem rank_le_two_of_pfaffianVector_eq_zero (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hskew : ∀ i j, A j i = -A i j) (hp : pfaffianVector A = 0) :
    A.rank ≤ 2 := by
  by_cases hA : A = 0
  · simp [hA]
  · obtain ⟨p,q,hpq⟩ : ∃ p q, A p q ≠ 0 := by
      by_contra! hn
      exact hA (Matrix.ext hn)
    let U : Matrix (Fin 5) (Fin 2) ℝ := fun i k => ![A p i, A q i] k
    let V : Matrix (Fin 2) (Fin 5) ℝ := fun k j => ![A q j / A p q, -(A p j / A p q)] k
    have hfactor : A = U * V := by
      ext i j
      have hij := fourPairing_eq_zero A hskew hp ![p,q,i,j]
      simp [fourPairing] at hij
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      change A i j = A p i * (A q j / A p q) + A q i * -(A p j / A p q)
      field_simp
      linear_combination hij
    rw [hfactor]
    exact (rank_mul_le_left _ _).trans (rank_le_width U)

/-- The frozen Pfaffian vector of a rank-four real skew matrix of order five is nonzero. -/
private theorem pfaffianVector_ne_zero_of_rank_four (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hskew : ∀ i j, A j i = -A i j) (hrank : A.rank = 4) :
    pfaffianVector A ≠ 0 := by
  intro hp
  have hle := rank_le_two_of_pfaffianVector_eq_zero A hskew hp
  omega

private abbrev UnitSphereFour :=
  _root_.PairedSphereChains.UnitSphere (EuclideanSpace ℝ (Fin 4))

private theorem lastPfaffian_square_of_reorder (A : Matrix (Fin 5) (Fin 5) ℝ) (i : Fin 5) :
    let e := (finSuccEquiv' (Fin.last 4)).trans (finSuccEquiv' i).symm
    (pfaffianVector (A.submatrix e e) (Fin.last 4)) ^ 2 = (pfaffianVector A i) ^ 2 := by
  dsimp only
  fin_cases i <;> (first | rfl | exact (neg_sq _).symm)

private theorem rank_four_of_pfaffianVector_ne_zero (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hskew : ∀ i j, A j i = -A i j) (hp : pfaffianVector A ≠ 0) : A.rank = 4 := by
  obtain ⟨i, hi⟩ : ∃ i, pfaffianVector A i ≠ 0 := by
    by_contra! h
    exact hp (funext h)
  let e := (finSuccEquiv' (Fin.last 4)).trans (finSuccEquiv' i).symm
  have hne : pfaffianVector (A.submatrix e e) (Fin.last 4) ≠ 0 := by
    intro he
    have hh := lastPfaffian_square_of_reorder A i
    change (pfaffianVector (A.submatrix e e) (Fin.last 4)) ^ 2 = (pfaffianVector A i) ^ 2 at hh
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
    exact pow_ne_zero 2 hi hh.symm
  rw [← rank_submatrix A e e]
  exact rank_four_of_fivePfaffian _ (fun i j => hskew (e i) (e j)) hne

private theorem kernel_eq_span_pfaffian (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hskew : ∀ i j, A j i = -A i j) (hrank : A.rank = 4) :
    LinearMap.ker A.mulVecLin = ℝ ∙ pfaffianVector A := by
  apply eq_span_singleton_of_mem_of_finrank_eq_one
  · have h := A.mulVecLin.finrank_range_add_finrank_ker
    change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = _ at h
    simp [hrank] at h
    omega
  · exact pfaffian_kernel A hskew
  · exact pfaffianVector_ne_zero_of_rank_four A hskew hrank

private theorem dot_skew_mulVec (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hskew : Aᵀ = -A) (x y : Fin 5 → ℝ) :
    y ⬝ᵥ (A *ᵥ x) = -(x ⬝ᵥ (A *ᵥ y)) := by
  rw [← dotProduct_transpose_mulVec A x y, hskew, neg_mulVec, dotProduct_neg]

private theorem pfaffian_family_differentiable
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ) :
    Differentiable ℝ (fun x => pfaffianVector (A x)) := by
  have hA : Differentiable ℝ (fun x => A x) := A.toContinuousLinearMap.differentiable
  have hentry (i j : Fin 5) : Differentiable ℝ (fun x => A x i j) :=
    differentiable_pi.mp (differentiable_pi.mp hA i) j
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> dsimp [pfaffianVector] <;> fun_prop

private theorem pfaffian_family_smul
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ) (t : ℝ) (x : Fin 4 → ℝ) :
    pfaffianVector (A (t • x)) = t ^ 2 • pfaffianVector (A x) := by
  rw [map_smul]
  funext i
  fin_cases i <;> dsimp [pfaffianVector] <;> ring

/-- Every four-parameter real skew matrix family of order five has a
nonzero parameter whose matrix has rank at most two. -/
theorem exists_nonzero_rank_le_two
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ)
    (hskew : ∀ x, (A x)ᵀ = -A x) :
    ∃ x : Fin 4 → ℝ, x ≠ 0 ∧ (A x).rank ≤ 2 := by
  classical
  by_contra! hbad
  have hs (x : Fin 4 → ℝ) (i j : Fin 5) : A x j i = -A x i j :=
    congrFun (congrFun (hskew x) i) j
  have hrank (x : Fin 4 → ℝ) (hx : x ≠ 0) : (A x).rank = 4 := by
    apply rank_four_of_pfaffianVector_ne_zero (A x) (hs x)
    intro hp
    exact not_lt_of_ge (rank_le_two_of_pfaffianVector_eq_zero (A x) (hs x) hp) (hbad x hx)
  let p := fun x => pfaffianVector (A x)
  obtain ⟨u, hu, havoid⟩ := exists_line_disjoint_quadratic_range p
    (pfaffian_family_differentiable A) (pfaffian_family_smul A)
  let w : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 u
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 5)) := (ℝ ∙ w)ᗮ
  have hw : w ≠ 0 := by simpa [w] using hu
  have hdim : Module.finrank ℝ W = 4 := by
    have h := (ℝ ∙ w).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hw, finrank_euclideanSpace_fin] at h
    change 1 + Module.finrank ℝ W = 5 at h
    omega
  let toE := (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm
  let eval := toE.toLinearMap.comp (((Matrix.mulVecBilin ℝ ℝ).flip u).comp A)
  have hmem (x : Fin 4 → ℝ) : eval x ∈ W := by
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪WithLp.toLp 2 u, WithLp.toLp 2 (A x *ᵥ u)⟫ = 0
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    have hh := dot_skew_mulVec (A x) (hskew x) u u
    linarith
  let L := eval.codRestrict W hmem
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hnx
    have hAx : A x *ᵥ u = 0 := by
      have hh := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      exact toE.injective (by simpa [L, eval] using hh)
    have huMem : u ∈ LinearMap.ker (A x).mulVecLin := hAx
    rw [kernel_eq_span_pfaffian (A x) (hs x) (hrank x hnx)] at huMem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp huMem
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hu (by simpa using ht.symm)
    have hh : p x = t⁻¹ • u := by rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    exact havoid x t⁻¹ (inv_ne_zero ht0) hh
  let e := L.linearEquivOfInjective hL (by simp [hdim])
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
  let f (x : UnitSphereFour) : EuclideanSpace ℝ (Fin 4) :=
    b.repr (W.orthogonalProjectionOnto (toE (p (e.symm (b.repr.symm x.val)))))
  have hf : Continuous f := by
    exact b.repr.continuous.comp (W.orthogonalProjectionOnto.continuous.comp
      (toE.toContinuousLinearEquiv.continuous.comp ((pfaffian_family_differentiable A).continuous.comp
        (e.symm.toContinuousLinearEquiv.continuous.comp
          (b.repr.symm.continuous.comp continuous_subtype_val)))))
  obtain ⟨x, hx⟩ := _root_.PairedSphereChains.even_tangent_three_sphere_has_zero
    ⟨f, hf⟩ (by
      intro x
      have hp (v : Fin 4 → ℝ) : p (-v) = p v := by
        simpa [p] using pfaffian_family_smul A (-1) v
      simp [f, hp]) (by
      intro x
      let v := e.symm (b.repr.symm x.val)
      let w' := b.repr.symm x.val
      have hLw : L v = w' := e.apply_symm_apply w'
      have heval : toE (A v *ᵥ u) = (w' : EuclideanSpace ℝ (Fin 5)) :=
        congrArg Subtype.val hLw
      change ⟪b.repr (W.orthogonalProjectionOnto (toE (p v))), x.val⟫ = 0
      have hw' : b.repr w' = x.val := b.repr.apply_symm_apply _
      suffices ⟪b.repr (W.orthogonalProjectionOnto (toE (p v))), b.repr w'⟫ = 0 by
        simpa only [hw'] using this
      rw [b.repr.inner_map_map, W.inner_orthogonalProjectionOnto_eq_of_mem_right, ← heval]
      change ⟪WithLp.toLp 2 (p v), WithLp.toLp 2 (A v *ᵥ u)⟫ = 0
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, dot_skew_mulVec _ (hskew v)]
      simp [p, pfaffian_kernel _ (hs v)])
  let v := e.symm (b.repr.symm x.val)
  have hx0 : x.val ≠ 0 := by
    intro he
    have ht := x.property
    rw [he, mem_sphere, dist_self] at ht
    exact zero_ne_one ht
  have hv0 : v ≠ 0 := by
    intro h
    have hh : e.symm (b.repr.symm x.val) = e.symm 0 := by
      simpa only [map_zero] using h
    exact hx0 (b.repr.symm.injective (by simpa only [map_zero] using e.symm.injective hh))
  have hproj : W.orthogonalProjectionOnto (toE (p v)) = 0 := by
    apply b.repr.injective
    simpa [f, v] using hx
  have hline := (W.orthogonalProjectionOnto_eq_zero_iff.mp hproj)
  change toE (p v) ∈ (ℝ ∙ w)ᗮᗮ at hline
  rw [Submodule.orthogonal_orthogonal] at hline
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hline
  have hpv : p v = t • u := toE.injective (by simpa [w, toE] using ht.symm)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact pfaffianVector_ne_zero_of_rank_four (A v) (hs v) (hrank v hv0)
      (by simpa [p] using hpv)
  exact havoid v t ht0 hpv

end D5.S3.LinearAlgebra.Matrix.SkewFiveRankTwo
