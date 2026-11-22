/- GID: D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Graded Ising cyclic coverage of the actual negative twisted sector. -/

import D5.S3.VertexAlgebra.Ising.IsingGradedSplitting
import D5.S3.VertexAlgebra.HalfFock.NormFourAxisAdjoint
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.FixedSourceIsingEnergy

/-! The native negative sector is spanned by cyclic highest-weight Ising modules. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.IsingGradedSplitting.ActualNegative

open LatticeGeneratingFieldLocality (LatticeData Charge bilinear)
open LatticeHalfFockChargedTensorCoefficients (ActualTensor)
open LatticeHalfFockGradedTrace
open LatticeHalfFockParityT (actualParity actualParity_on_actualGrade)
open LatticeHalfFockTensorHermitian (tensorForm tensorForm_isSymm tensorForm_nonnegative
  tensorForm_positive)
open HalfFock.LatticeHalfFockParityField (paritySpace fixedParitySlice)
open HalfFock.NormFourFirstGradeSpectrum (normFourFixedSource)
open HalfFock.NormFourAxisAdjoint (ising_mode_adjoint)
open TwistedGround.Orbifold
open scoped BigOperators InnerProductSpace VertexOperator

noncomputable section

variable (D : LatticeData) (hu : IsUnit D.G.det)

local notation "V₋" => paritySpace D hu (-1)

/-- Unshifted total conformal energy on the native negative parity space. -/
def totalGrade (d : ℤ) : Submodule ℂ V₋ :=
  ((actualTensorL0 D hu).eigenspace (d : ℂ)).comap V₋.subtype

private theorem mem_totalGrade {d : ℤ} {x : V₋} :
    x ∈ totalGrade D hu d ↔ actualTensorL0 D hu x.val = (d : ℂ) • x.val :=
  Module.End.mem_eigenspace_iff

theorem totalGrade_eq_occupation (h24 : D.rank = 24) (d : ℤ) (hd : 2 ≤ d) :
    totalGrade D hu d = (actualGrade D hu (2 * d - 3).toNat).comap V₋.subtype := by
  have hcast : ((2 * d - 3).toNat : ℤ) = 2 * d - 3 := Int.toNat_of_nonneg (by omega)
  have henergy : (D.rank : ℂ) / 16 + ((2 * d - 3).toNat : ℂ) / 2 = (d : ℂ) := by
    have hc := congrArg (fun n : ℤ => (n : ℂ)) hcast
    push_cast at hc
    rw [h24, hc]
    push_cast
    ring
  ext x
  rw [mem_totalGrade]
  change _ ↔ x.val ∈ actualGrade D hu (2 * d - 3).toNat
  simp only [actualGrade, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, henergy]

/-- The rank-24 vacuum energy already rules out all integer degrees below two. -/
theorem totalGrade_eq_bot_of_lt_two (h24 : D.rank = 24) {d : ℤ} (hd : d < 2) :
    totalGrade D hu d = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change x.val = 0
  apply (actualAmbientBasis D hu).repr.injective
  ext i
  simp only [map_zero, Finsupp.zero_apply]
  have hc := actualTensorL0_repr D hu x.val i
  rw [(mem_totalGrade D hu).mp hx, map_smul, Finsupp.smul_apply, smul_eq_mul, h24] at hc
  by_contra hnonzero
  have henergy : ((24 : ℕ) : ℂ) / 16 + (oddWeight D i.1 : ℂ) / 2 =
      ((24 / 16 + (oddWeight D i.1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [henergy] at hc
  have he := congrArg Complex.re (mul_right_cancel₀ hnonzero hc)
  have hw : (0 : ℝ) ≤ (oddWeight D i.1 : ℝ) := Nat.cast_nonneg _
  have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
  simp only [Complex.intCast_re, Complex.ofReal_re] at he
  linarith

theorem totalGrade_finite (h24 : D.rank = 24) (d : ℤ) :
    Module.Finite ℂ (totalGrade D hu d) := by
  by_cases hd : 2 ≤ d
  · rw [totalGrade_eq_occupation D hu h24 d hd]
    let N := (2 * d - 3).toNat
    have hN : Odd N := ⟨(d - 2).toNat, by dsimp [N]; omega⟩
    have hparity : actualGrade D hu N ≤ V₋ := by
      intro v hv
      have hp := actualParity_on_actualGrade D hu N ⟨v, hv⟩
      change actualParity D hu v - (-1 : ℂ) • v = 0
      rw [hp, hN.neg_one_pow, sub_self]
    exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hparity).symm
  · rw [totalGrade_eq_bot_of_lt_two D hu h24 (lt_of_not_ge hd)]
    infer_instance

/-- The integer total-energy grades exhaust the algebraic negative parity space. -/
theorem iSup_totalGrade (h24 : D.rank = 24) :
    (⨆ d : ℕ, totalGrade D hu (d : ℤ)) = ⊤ := by
  classical
  let U := ⨆ d : ℕ, totalGrade D hu (d : ℤ)
  let P := actualParity D hu
  let p : Module.End ℂ (ActualTensor D hu) := (1 / 2 : ℂ) • (LinearMap.id - P)
  let b := actualAmbientBasis D hu
  have half_sub_neg (v : ActualTensor D hu) :
      (1 / 2 : ℂ) • (v - (-1 : ℂ) • v) = v := by
    rw [neg_one_smul ℂ v, sub_neg_eq_add, ← two_smul ℂ, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have p_basis (i : _) : p (b i) ∈ U.map V₋.subtype := by
    let N := oddWeight D i.1
    have hp : P (b i) = ((-1 : ℂ) ^ N) • b i :=
      actualParity_on_actualGrade D hu N
        ⟨b i, actualGradeVector_mem D hu N (⟨i.1, rfl⟩, i.2)⟩
    change (1 / 2 : ℂ) • (b i - P (b i)) ∈ _
    rw [hp]
    rcases Nat.even_or_odd N with heven | hodd
    · simpa only [heven.neg_one_pow, one_smul, sub_self, smul_zero] using
        (U.map V₋.subtype).zero_mem
    · obtain ⟨k, hk⟩ := hodd
      have hsign : (-1 : ℂ) ^ N = -1 := (show Odd N from ⟨k, hk⟩).neg_one_pow
      rw [hsign, half_sub_neg]
      have hx : b i ∈ V₋ := by
        change P (b i) - (-1 : ℂ) • b i = 0
        rw [hp, hsign, sub_self]
      refine ⟨⟨b i, hx⟩, (le_iSup (fun d : ℕ => totalGrade D hu (d : ℤ)) (k + 2)) ?_, rfl⟩
      apply (mem_totalGrade D hu).mpr
      change actualTensorL0 D hu (b i) = (((k + 2 : ℕ) : ℤ) : ℂ) • b i
      rw [actual_basis_eigenvalue, h24]
      change ((24 : ℂ) / 16 + (N : ℂ) / 2) • b i = _
      rw [hk]
      congr 1
      push_cast
      ring
  apply top_unique
  intro x _
  have hx : P x.val = (-1 : ℂ) • x.val := sub_eq_zero.mp x.property
  have hpx : p x.val = x.val := by
    change (1 / 2 : ℂ) • (x.val - P x.val) = x.val
    rw [hx, half_sub_neg]
  have hxmap : p x.val ∈ U.map V₋.subtype := by
    have hsum := congrArg p (b.linearCombination_repr x.val)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul] at hsum
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (p_basis i)
  rw [hpx] at hxmap
  obtain ⟨y, hy, eq⟩ := hxmap
  exact (V₋.subtype_injective (show V₋.subtype y = V₋.subtype x from eq)) ▸ hy

variable (hD : Matrix.PosDef (D.G.map (Int.cast : ℤ → ℝ))) (h24 : D.rank = 24)
  (hroot : ∀ b : Charge D, bilinear D b b ≠ 2)
  (a : Charge D) (ha : bilinear D a a = 4) (s : ℂ) (hs : s ^ 2 = 1)

/-- The physical coefficient of index `n + 1` is Virasoro mode `n`. -/
def negativeMode (n : ℤ) : Module.End ℂ V₋ :=
  (fixedParitySlice D hu (-1) (normFourFixedSource D a s))[[n + 1]]

local notation "L₋" => negativeMode D hu a s

/-- The actual Ising modes shift the total energy on the negative parity space. -/
theorem negativeMode_mem_totalGrade
    (_hD : Matrix.PosDef (D.G.map (Int.cast : ℤ → ℝ))) (_h24 : D.rank = 24)
    (_hroot : ∀ b : Charge D, bilinear D b b ≠ 2)
    (b : Charge D) (hb : bilinear D b b = 4) (t : ℂ) (_ht : t ^ 2 = 1)
    (n e : ℤ) (x : V₋) (hx : x ∈ totalGrade D hu e) :
    negativeMode D hu b t n x ∈ totalGrade D hu (e - n) := by
  apply (mem_totalGrade D hu).mpr
  exact FixedSourceIsing.odd_mode_energy D hu b hb t n e x ((mem_totalGrade D hu).mp hx)

@[instance_reducible]
private def negativeInnerCore : InnerProductSpace.Core ℂ V₋ where
  inner x y := tensorForm D hu x.val y.val
  conj_inner_symm x y := (tensorForm_isSymm D hu).eq y.val x.val
  re_inner_nonneg x := tensorForm_nonnegative D hu hD x.val
  add_left x y z := by
    change tensorForm D hu (x.val + y.val) z.val = _
    rw [map_add, LinearMap.add_apply]
  smul_left x y r := by
    change tensorForm D hu (r • x.val) y.val = _
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  definite x hx := by
    by_contra hne
    have hpos := tensorForm_positive D hu hD x.val (fun eq => hne (Subtype.ext eq))
    rw [hx, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos

include hD h24 hroot ha hs in
/-- Every native negative-sector state is a finite sum of cyclic vectors generated
by homogeneous Ising highest-weight states of weight `0`, `1/2` or `1/16`. -/
theorem exists_finite_sum_cyclic_negative (x : V₋) :
    ∃ f : {v : V₋ // (∃ d : ℕ, v ∈ totalGrade D hu (d : ℤ)) ∧
        ∃ h : ℂ, IsHighestWeight L₋ v h ∧ (h = 0 ∨ h = 1 / 2 ∨ h = 1 / 16)} →₀ V₋,
      (∀ i, f i ∈ cyclic L₋ i.val) ∧ f.sum (fun _ y => y) = x := by
  let core : InnerProductSpace.Core ℂ V₋ := negativeInnerCore D hu hD
  let pre : PreInnerProductSpace.Core ℂ V₋ := inferInstance
  let : NormedAddCommGroup V₋ := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ V₋ := InnerProductSpace.ofCore pre
  exact exists_finite_sum_cyclic (totalGrade D hu) L₋
    (fun d => totalGrade_finite D hu h24 d)
    (fun d hd => totalGrade_eq_bot_of_lt_two D hu h24 (by omega))
    (iSup_totalGrade D hu h24)
    (negativeMode_mem_totalGrade D hu hD h24 hroot a ha s hs)
    (fun n x y => (ising_mode_adjoint D hu hD a ha s hs n).2 x y)
    (hasIsingCubic_negative D hu hD h24 hroot a ha s hs) x

#print axioms totalGrade_eq_occupation
#print axioms totalGrade_eq_bot_of_lt_two
#print axioms totalGrade_finite
#print axioms iSup_totalGrade
#print axioms negativeMode_mem_totalGrade
#print axioms exists_finite_sum_cyclic_negative

end
end D5.S3.VertexAlgebra.IsingGradedSplitting.ActualNegative
