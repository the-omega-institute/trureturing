/- GID: D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Translation on scalar orbits gives a projective determinant formula and a nonzero demand coefficient. -/

module

public import D5.S3.Combinatorics.FunctionalBatch.Coefficient
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Ring

/-! Projective scalar-orbit determinant and its nonzero demand coefficients. -/

namespace D5.S3.Combinatorics.FunctionalBatch.ProjectiveOrbit

open D5.S3.Combinatorics.FunctionalBatch.Coefficient

section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Projectivization of the subspace inclusion, with image the incident points. -/
private noncomputable def projectiveIncidenceEquiv (W : Submodule K V) :
    Projectivization K W ≃ {p : Projectivization K V // p.submodule ≤ W} := by
  let includePoint := Projectivization.map W.subtype W.injective_subtype
  have belongs (p : Projectivization K W) : (includePoint p).submodule ≤ W := by
    induction p using Projectivization.ind with
    | h v hv =>
      change (Projectivization.map W.subtype W.injective_subtype
        (Projectivization.mk K v hv)).submodule ≤ W
      rw [Projectivization.map_mk, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact v.property
  refine Equiv.ofBijective (fun p => ⟨includePoint p, belongs p⟩) ⟨?_, ?_⟩
  · intro p p' heq
    exact Projectivization.map_injective (τ := RingHom.id K) W.subtype W.injective_subtype
      (congrArg Subtype.val heq)
  · rintro ⟨p, hp⟩
    have hmem : p.rep ∈ W := by
      rwa [p.submodule_eq, Submodule.span_singleton_le_iff_mem] at hp
    let v : W := ⟨p.rep, hmem⟩
    have hv : v ≠ 0 := fun h => p.rep_nonzero (congrArg Subtype.val h)
    refine ⟨Projectivization.mk K v hv, Subtype.ext ?_⟩
    change Projectivization.map W.subtype W.injective_subtype (Projectivization.mk K v hv) = p
    rw [Projectivization.map_mk]
    exact p.mk_rep

/-- The kernel of the nonzero functional represented by a dual projective point. -/
@[expose] public noncomputable def projectiveKernel (h : Projectivization K (Dual K V)) :
    Submodule K V :=
  LinearMap.ker h.rep

private theorem projectiveKernel_eq_dualCoannihilator (h : Projectivization K (Dual K V)) :
    projectiveKernel h = h.submodule.dualCoannihilator := by
  ext v
  rw [projectiveKernel, LinearMap.mem_ker, Submodule.mem_dualCoannihilator, h.submodule_eq]
  constructor
  · intro hv f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    simp [LinearMap.smul_apply, hv]
  · intro hv
    exact hv _ (Submodule.mem_span_singleton_self _)

variable [FiniteDimensional K V]

private theorem projectiveKernel_finrank_add_one (h : Projectivization K (Dual K V)) :
    finrank K (projectiveKernel h) + 1 = finrank K V :=
  Dual.finrank_ker_add_one_of_ne_zero h.rep_nonzero

omit [FiniteDimensional K V] in
private theorem projectiveKernel_injective :
    Function.Injective (projectiveKernel : Projectivization K (Dual K V) → Submodule K V) := by
  intro h g heq
  apply Projectivization.submodule_injective
  have heq' := congrArg Submodule.dualAnnihilator heq
  simpa only [projectiveKernel_eq_dualCoannihilator,
    Subspace.dualCoannihilator_dualAnnihilator_eq] using heq'

/-- Distinct hyperplanes span the ambient space. -/
private theorem projectiveKernel_sup_eq_top {h g : Projectivization K (Dual K V)}
    (hne : h ≠ g) : projectiveKernel h ⊔ projectiveKernel g = ⊤ := by
  by_contra hp
  have hlt := Submodule.finrank_lt hp
  have hh := projectiveKernel_finrank_add_one h
  have hg := projectiveKernel_finrank_add_one g
  have hleft := Submodule.finrank_mono (le_sup_left :
    projectiveKernel h ≤ projectiveKernel h ⊔ projectiveKernel g)
  have hright := Submodule.finrank_mono (le_sup_right :
    projectiveKernel g ≤ projectiveKernel h ⊔ projectiveKernel g)
  have hleftEq := Submodule.eq_of_le_of_finrank_eq (le_sup_left :
    projectiveKernel h ≤ projectiveKernel h ⊔ projectiveKernel g) (by omega)
  have hrightEq := Submodule.eq_of_le_of_finrank_eq (le_sup_right :
    projectiveKernel g ≤ projectiveKernel h ⊔ projectiveKernel g) (by omega)
  exact hne (projectiveKernel_injective (hleftEq.trans hrightEq.symm))

private theorem projectiveKernel_inf_finrank_add_two {h g : Projectivization K (Dual K V)}
    (hne : h ≠ g) :
    finrank K ↥(projectiveKernel h ⊓ projectiveKernel g) + 2 = finrank K V := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (projectiveKernel h) (projectiveKernel g)
  rw [projectiveKernel_sup_eq_top hne, finrank_top] at hd
  have hh := projectiveKernel_finrank_add_one h
  have hg := projectiveKernel_finrank_add_one g
  omega

variable [Finite K]

omit [FiniteDimensional K V] in
public theorem natCard_projectivization :
    Nat.card (Projectivization K V) = projectiveCount (Nat.card K) (finrank K V) :=
  Projectivization.card_of_finrank K V rfl

omit [FiniteDimensional K V] in
private theorem natCard_dual_projectivization :
    Nat.card (Projectivization K (Dual K V)) = projectiveCount (Nat.card K) (finrank K V) := by
  rw [natCard_projectivization, Subspace.dual_finrank_eq]

omit [FiniteDimensional K V] in
private theorem natCard_projective_incidence (W : Submodule K V) :
    Nat.card {p : Projectivization K V // p.submodule ≤ W} =
      projectiveCount (Nat.card K) (finrank K W) := by
  rw [← Nat.card_congr (projectiveIncidenceEquiv W), natCard_projectivization]

omit [FiniteDimensional K V] in
/-- A matching of projective points and dual points for indexing square matrices. -/
private noncomputable def projectivePointDualEquiv
    [Fintype (Projectivization K V)] [Fintype (Projectivization K (Dual K V))] :
    Projectivization K V ≃ Projectivization K (Dual K V) := by
  apply Fintype.equivOfCardEq
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    natCard_projectivization, natCard_dual_projectivization]

variable [Fintype (Projectivization K V)]

/-- The finite set of projective points lying in a subspace. -/
@[expose] public noncomputable def projectivePointsIn (W : Submodule K V) :
    Finset (Projectivization K V) := by
  classical
  exact Finset.univ.filter fun p => p.submodule ≤ W

omit [FiniteDimensional K V] [Finite K] in
@[simp] private theorem mem_projectivePointsIn (W : Submodule K V) (p : Projectivization K V) :
    p ∈ projectivePointsIn W ↔ p.submodule ≤ W := by
  classical
  simp [projectivePointsIn]

omit [FiniteDimensional K V] in
private theorem card_projectivePointsIn (W : Submodule K V) :
    (projectivePointsIn W).card = projectiveCount (Nat.card K) (finrank K W) := by
  classical
  rw [projectivePointsIn, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    natCard_projective_incidence]

private theorem card_projectivePointsIn_kernel (h : Projectivization K (Dual K V)) :
    (projectivePointsIn (projectiveKernel h)).card =
      projectiveCount (Nat.card K) (finrank K V - 1) := by
  rw [card_projectivePointsIn, ← projectiveKernel_finrank_add_one h, Nat.add_sub_cancel]

private theorem card_projectivePointsIn_kernel_inter [DecidableEq (Projectivization K V)]
    {h g : Projectivization K (Dual K V)} (hne : h ≠ g) :
    (projectivePointsIn (projectiveKernel h) ∩ projectivePointsIn (projectiveKernel g)).card =
      projectiveCount (Nat.card K) (finrank K V - 2) := by
  classical
  have hpoints : projectivePointsIn (projectiveKernel h) ∩
      projectivePointsIn (projectiveKernel g) =
      projectivePointsIn (projectiveKernel h ⊓ projectiveKernel g) := by
    ext p
    simp [le_inf_iff]
  rw [hpoints, card_projectivePointsIn, ← projectiveKernel_inf_finrank_add_two hne,
    Nat.add_sub_cancel]

end

section

open Module
open scoped Matrix Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Finite K]

local notation "P" => Projectivization K V
local notation "H" => Projectivization K (Dual K V)
local notation "q" => (Nat.card K : ℤ)
local notation "s" => finrank K V
local notation "N" => fun r : ℕ => (projectiveCount (Nat.card K) r : ℤ)

variable [Fintype (Projectivization K V)]

/-- The integer incidence indicator for a projective point and a dual point. -/
private noncomputable def projectiveIncidenceIndicator (h : H) (p : P) : ℤ :=
  if p ∈ projectivePointsIn (projectiveKernel h) then 1 else 0

/-- The proposed orbit eigenvectors, with the constant column at `none`. -/
private noncomputable def projectiveColumns : Matrix (Option P) (Option H) ℤ
  | _, none => 1
  | none, some _ => q - 1
  | some p, some h => q * projectiveIncidenceIndicator h p - 1

/-- Orbit sizes at zero and at a nonzero projective point. -/
private noncomputable def projectiveOrbitWeight : Option P → ℤ
  | none => 1
  | some _ => q - 1

/-- The weighted squared norms of the constant and hyperplane columns. -/
private noncomputable def projectiveGramDiagonal : Option H → ℤ
  | none => q ^ s
  | some _ => (q - 1) * q ^ s

private theorem cast_projectiveCount (a n : ℕ) :
    (projectiveCount a n : ℤ) = ∑ k ∈ Finset.range n, (a : ℤ) ^ k := by
  simp [projectiveCount]

private theorem cast_count_succ (a n : ℕ) :
    (projectiveCount a (n + 1) : ℤ) = (a : ℤ) * projectiveCount a n + 1 := by
  simp only [cast_projectiveCount, geom_sum_succ]

private theorem weighted_count (a n : ℕ) :
    1 + ((a : ℤ) - 1) * projectiveCount a n = (a : ℤ) ^ n := by
  rw [cast_projectiveCount, mul_comm, geom_sum_mul]
  ring

variable [FiniteDimensional K V]

omit [FiniteDimensional K V] in
private theorem sum_one_points : (∑ _ : P, (1 : ℤ)) = N s := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card,
    natCard_projectivization]

private theorem sum_incidence (h : H) :
    (∑ p : P, projectiveIncidenceIndicator h p) = N (s - 1) := by
  simp only [projectiveIncidenceIndicator]
  rw [Finset.sum_boole, Finset.filter_univ_mem, card_projectivePointsIn_kernel]

/-- The ordinary incidence Gram entry, including its exact diagonal and off-diagonal counts. -/
private theorem projectiveIncidence_gram_entry (h g : H) :
    (∑ p : P, projectiveIncidenceIndicator h p * projectiveIncidenceIndicator g p) =
      if h = g then N (s - 1) else N (s - 2) := by
  have hterm (p : P) :
      projectiveIncidenceIndicator h p * projectiveIncidenceIndicator g p =
        if p ∈ projectivePointsIn (projectiveKernel h) ∩
            projectivePointsIn (projectiveKernel g) then (1 : ℤ) else 0 := by
    by_cases hp : p ∈ projectivePointsIn (projectiveKernel h) <;>
      by_cases hg : p ∈ projectivePointsIn (projectiveKernel g) <;>
      simp [projectiveIncidenceIndicator, hp, hg]
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_univ_mem]
  by_cases heq : h = g
  · subst g
    rw [Finset.inter_self, card_projectivePointsIn_kernel, ite_eq_left rfl]
  · rw [ite_eq_right heq, card_projectivePointsIn_kernel_inter heq]

private theorem sum_column (h : H) :
    (∑ p : P, projectiveColumns (some p) (some h)) = q * N (s - 1) - N s := by
  simp only [projectiveColumns, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_incidence,
    sum_one_points]

private theorem sum_column_pair (h g : H) :
    (∑ p : P, projectiveColumns (some p) (some h) * projectiveColumns (some p) (some g)) =
      q ^ 2 * (if h = g then N (s - 1) else N (s - 2)) - q * N (s - 1) -
        q * N (s - 1) + N s := by
  calc
    _ = ∑ p : P, (q ^ 2 * (projectiveIncidenceIndicator h p * projectiveIncidenceIndicator g p) -
        q * projectiveIncidenceIndicator h p - q * projectiveIncidenceIndicator g p + 1) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [projectiveColumns]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        projectiveIncidence_gram_entry, sum_incidence, sum_one_points]

omit [Finite K] [Fintype (Projectivization K V)] in
private theorem count_step (h : H) : N s = q * N (s - 1) + 1 := by
  have hs : s - 1 + 1 = s := by
    have := projectiveKernel_finrank_add_one h
    omega
  simpa only [hs] using cast_count_succ (Nat.card K) (s - 1)

omit [Finite K] [Fintype (Projectivization K V)] in
private theorem count_step_of_ne {h g : H} (hne : h ≠ g) :
    N (s - 1) = q * N (s - 2) + 1 := by
  have hs : s - 2 + 1 = s - 1 := by
    have := projectiveKernel_inf_finrank_add_two hne
    omega
  simpa only [hs] using cast_count_succ (Nat.card K) (s - 2)

/-- The integer weighted Gram matrix is diagonal. -/
private theorem projectiveColumns_weightedGram :
    (projectiveColumns (K := K) (V := V))ᵀ * Matrix.diagonal (projectiveOrbitWeight (K := K) (V := V)) *
      projectiveColumns = Matrix.diagonal projectiveGramDiagonal := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [Fintype.sum_option]
  cases i with
  | none =>
    cases j with
    | none =>
      simp only [projectiveColumns, projectiveOrbitWeight, one_mul, mul_one,
        Matrix.diagonal_apply_eq, projectiveGramDiagonal]
      have hsum : (∑ _ : P, (q - 1)) = (q - 1) * N s := by
        rw [← sum_one_points (K := K) (V := V), Finset.mul_sum]
        simp only [mul_one]
      rw [hsum]
      exact weighted_count _ _
    | some g =>
      simp only [projectiveColumns, projectiveOrbitWeight, one_mul, Matrix.diagonal_apply,
        reduceCtorEq, ite_false, ← Finset.mul_sum]
      change (q - 1) + (q - 1) * (∑ p : P, projectiveColumns (some p) (some g)) = 0
      rw [sum_column, count_step g]
      ring
  | some h =>
    cases j with
    | none =>
      simp only [projectiveColumns, projectiveOrbitWeight, mul_one, Matrix.diagonal_apply,
        reduceCtorEq, ite_false, ← Finset.sum_mul]
      change (q - 1) + (∑ p : P, projectiveColumns (some p) (some h)) * (q - 1) = 0
      rw [sum_column, count_step h]
      ring
    | some g =>
      simp only [projectiveOrbitWeight, mul_one, Matrix.diagonal_apply, Option.some_inj,
        projectiveGramDiagonal]
      simp_rw [mul_right_comm _ (q - 1), ← Finset.sum_mul]
      change (q - 1) * (q - 1) +
          (∑ p : P, projectiveColumns (some p) (some h) * projectiveColumns (some p) (some g)) *
            (q - 1) = if h = g then (q - 1) * q ^ s else 0
      rw [sum_column_pair]
      calc
        _ = (q - 1) * q * (1 + q * (if h = g then N (s - 1) else N (s - 2)) - N (s - 1)) := by
          rw [count_step h]
          ring
        _ = _ := by
          by_cases heq : h = g
          · rw [ite_eq_left heq, ite_eq_left heq]
            rw [show 1 + q * N (s - 1) - N (s - 1) = q ^ (s - 1) by
              calc
                _ = 1 + (q - 1) * N (s - 1) := by ring
                _ = _ := weighted_count _ _]
            rw [mul_assoc, ← pow_succ', show s - 1 + 1 = s by
              have := projectiveKernel_finrank_add_one h
              omega]
          · rw [ite_eq_right heq, ite_eq_right heq, count_step_of_ne heq]
            ring

/-- Square eigenvector matrix with columns indexed through an arbitrary matching. -/
private noncomputable def projectiveSquareColumns (e : Option P ≃ Option H) :
    Matrix (Option P) (Option P) ℤ :=
  projectiveColumns.submatrix id e

/-- The Gram certificate makes the column determinant nonzero for any matching. -/
private theorem projectiveSquareColumns_det_ne_zero (e : Option P ≃ Option H) :
    (projectiveSquareColumns e).det ≠ 0 := by
  let E := projectiveSquareColumns e
  have hgram : Eᵀ * Matrix.diagonal (projectiveOrbitWeight (K := K) (V := V)) * E =
      Matrix.diagonal (projectiveGramDiagonal ∘ e) := by
    ext i j
    have heq := congrFun₂ (projectiveColumns_weightedGram (K := K) (V := V)) (e i) (e j)
    simpa only [E, projectiveSquareColumns, Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal, Matrix.mul_apply,
       Matrix.transpose_apply, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq,
      Function.comp_apply] using heq
  have hq_nat : 1 < Nat.card K := Finite.one_lt_card
  have hq : (1 : ℤ) < q := by exact_mod_cast hq_nat
  have hpow : q ^ s ≠ 0 := pow_ne_zero _ (by omega)
  have hdiag (h : Option H) : projectiveGramDiagonal h ≠ 0 := by
    cases h with
    | none => exact hpow
    | some h => exact mul_ne_zero (by omega) hpow
  have hprod : (Eᵀ * Matrix.diagonal (projectiveOrbitWeight (K := K) (V := V)) * E).det ≠ 0 := by
    rw [hgram, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hdiag (e i)
  intro hzero
  apply hprod
  rw [Matrix.det_mul, show E.det = 0 from hzero, mul_zero]

end

section

open Module

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
variable [Fintype (Projectivization K V)] [Fintype (Projectivization K (Dual K V))]

/-- The projective point count in the quotient form used in Problem 3.13. -/
public theorem projectiveCount_eq_quotient (s : ℕ) :
    projectiveCount (Nat.card K) s = (Nat.card K ^ s - 1) / (Nat.card K - 1) :=
  Nat.geomSum_eq (show 2 ≤ Nat.card K from Finite.one_lt_card) s

/-- Nonvanishing specialized to the projective hyperplanes. -/
private theorem projectiveDirectCoefficient_ne_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hq : Nat.card K = 2 ^ ℓ) (hs : 1 ≤ finrank K V)
    (c : Projectivization K V →₀ ℕ)
    (hc : c.sum (fun _ k => k) = projectiveCount (Nat.card K) (finrank K V) + 1) :
    (directCoefficientPolynomial (fun h : Projectivization K (Dual K V) =>
      projectivePointsIn (projectiveKernel h)) (Nat.card K : ℤ)).coeff c ≠ 0 := by
  have hcard : Fintype.card (Projectivization K (Dual K V)) =
      projectiveCount (Nat.card K) (finrank K V) := by
    rw [← Nat.card_eq_fintype_card, natCard_dual_projectivization]
  have hz : (Nat.card K : ℤ) = 2 ^ ℓ := by exact_mod_cast hq
  rw [hz]
  exact directCoefficient_ne_zero_of_card_eq_projectiveCount _ hℓ hs
    (hq ▸ hcard) c (hcard ▸ hc)

end

section

open MvPolynomial
open scoped Classical Matrix

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

local notation "P" => Projectivization K V
local notation "I" => Option P
local notation "R" => MvPolynomial P ℤ

/-- Zero is a separate orbit, and a nonzero vector has its projective direction. -/
@[expose] public noncomputable def projectiveOrbit (v : V) : I :=
  if hv : v = 0 then none else some (Projectivization.mk K v hv)

/-- Use zero for the zero orbit and the projective representative elsewhere. -/
@[expose] public noncomputable def projectiveOrbitRep : I → V
  | none => 0
  | some p => p.rep

@[simp] public theorem projectiveOrbit_rep (i : I) :
    projectiveOrbit (K := K) (projectiveOrbitRep i) = i := by
  cases i with
  | none => simp [projectiveOrbit, projectiveOrbitRep]
  | some p => simp [projectiveOrbit, projectiveOrbitRep, p.rep_nonzero, p.mk_rep]

/-- A vector is a unit multiple of the representative of its orbit. -/
public theorem exists_unit_smul_projectiveOrbitRep (v : V) :
    ∃ a : Kˣ, (a : K) • projectiveOrbitRep (projectiveOrbit (K := K) v) = v := by
  by_cases hv : v = 0
  · exact ⟨1, by simp [projectiveOrbit, projectiveOrbitRep, hv]⟩
  · let p := Projectivization.mk K v hv
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K v p.rep hv p.rep_nonzero).mp
      p.mk_rep.symm
    exact ⟨a, by simpa only [projectiveOrbit, dite_eq_right hv, projectiveOrbitRep, p, Units.smul_def] using ha⟩

variable [Finite K]

local notation "unitScalars" => @Finset.univ Kˣ (Fintype.ofFinite Kˣ)

/-- The multiplicity of direction `p` counts its unit translates from orbit `i` to `j`. -/
@[expose] public noncomputable def projectiveOrbitMultiplicity (i j : I) (p : P) : ℕ :=
  ((unitScalars).filter fun a : Kˣ =>
    projectiveOrbit (K := K) (projectiveOrbitRep i + (a : K) • p.rep) = j).card

public theorem projectiveOrbitMultiplicity_pos_iff (i j : I) (p : P) :
    0 < projectiveOrbitMultiplicity i j p ↔
      ∃ a : Kˣ, projectiveOrbit (K := K) (projectiveOrbitRep i + (a : K) • p.rep) = j := by
  rw [projectiveOrbitMultiplicity, Finset.card_pos]
  simp [Finset.Nonempty]

variable [Fintype (Projectivization K V)]

/-- Each entry weights a direction by the number of actual unit translates realizing it. -/
@[expose] public noncomputable def projectiveOrbitMatrix : Matrix I I R :=
  Matrix.of fun i j => ∑ p : P, C (projectiveOrbitMultiplicity i j p : ℤ) * X p

/-- Multiplication by a row of the orbit matrix groups the translates by their destination. -/
private theorem projectiveOrbitMatrix_sum (i : I) (f : I → R) :
    ∑ j : I, projectiveOrbitMatrix i j * f j =
      ∑ p : P, X p * ∑ a ∈ unitScalars,
        f (projectiveOrbit (K := K) (projectiveOrbitRep i + (a : K) • p.rep)) := by
  simp only [projectiveOrbitMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [mul_comm (C _ : R) (X p), mul_assoc, ← Finset.mul_sum]
  congr 1
  let destination (a : Kˣ) : I :=
    projectiveOrbit (K := K) (projectiveOrbitRep i + (a : K) • p.rep)
  rw [← Finset.sum_fiberwise' unitScalars destination f]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_const, nsmul_eq_mul]
  change C (projectiveOrbitMultiplicity i j p : ℤ) * f j =
    ((projectiveOrbitMultiplicity i j p : ℕ) : R) * f j
  rw [map_natCast]

end

end

section

open Module MvPolynomial
open scoped Classical Matrix

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]

local notation "P" => Projectivization K V
local notation "H" => Projectivization K (Dual K V)
local notation "I" => Option P
local notation "R" => MvPolynomial P ℤ
local notation "q" => (Nat.card K : ℤ)
local notation "fieldScalars" => @Finset.univ K (Fintype.ofFinite K)
local notation "unitScalars" => @Finset.univ Kˣ (Fintype.ofFinite Kˣ)

private noncomputable def hyperplaneValue (φ : Dual K V) (v : V) : ℤ :=
  q * (if φ v = 0 then 1 else 0) - 1

private theorem card_unitScalars : ((unitScalars).card : ℤ) = q - 1 := by
  let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  have h := Nat.card_eq_card_units_add_one K
  rw [Nat.card_eq_fintype_card (α := Kˣ)] at h
  simp only [Finset.card_univ]
  omega

omit [Finite K] in
/-- In a transverse direction the translate lands in the kernel for exactly one scalar. -/
private theorem projectiveTranslate_root (φ : Dual K V) (v u : V) (hu : φ u ≠ 0) (a : K) :
    φ (v + a • u) = 0 ↔ a = -φ v / φ u := by
  rw [map_add, map_smul, smul_eq_mul, eq_div_iff hu]
  exact ⟨eq_neg_of_add_eq_zero_right, fun ha => by rw [ha, add_neg_cancel]⟩

/-- The full field sum along a transverse direction vanishes uniformly at every base vector. -/
private theorem sum_hyperplaneValue_field (φ : Dual K V) (v u : V) (hu : φ u ≠ 0) :
    ∑ a ∈ fieldScalars, hyperplaneValue φ (v + a • u) = 0 := by
  have hroot : (∑ a ∈ fieldScalars, (if a = -φ v / φ u then 1 else 0 : ℤ)) = 1 := by
    let _ : Fintype K := Fintype.ofFinite K
    simp
  simp_rw [hyperplaneValue, projectiveTranslate_root φ v u hu]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hroot, mul_one]
  simp [← Nat.card_eq_fintype_card]

private theorem sum_hyperplaneValue_units (φ : Dual K V) (v u : V) :
    ∑ a ∈ unitScalars, hyperplaneValue φ (v + (a : K) • u) =
      (if φ u = 0 then q * hyperplaneValue φ v else 0) - hyperplaneValue φ v := by
  by_cases hu : φ u = 0
  · have hconst (a : Kˣ) :
        hyperplaneValue φ (v + (a : K) • u) = hyperplaneValue φ v := by
      simp [hyperplaneValue, map_add, map_smul, hu]
    simp_rw [hconst]
    rw [Finset.sum_const, nsmul_eq_mul, card_unitScalars, ite_eq_left hu, sub_mul, one_mul]
  · let _ : Fintype K := Fintype.ofFinite K
    let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
    let f (a : K) := hyperplaneValue φ (v + a • u)
    have hall : ∑ a : K, f a = 0 := sum_hyperplaneValue_field φ v u hu
    rw [Fintype.sum_eq_add_sum_subtype_ne f 0, ← unitsEquivNeZero.sum_comp] at hall
    have hzero : f 0 = hyperplaneValue φ v := by simp [f]
    rw [hzero] at hall
    rw [ite_eq_right hu, zero_sub]
    exact eq_neg_of_add_eq_zero_right hall

variable [Fintype (Projectivization K V)]

omit [Finite K] in
private theorem mem_projectiveKernel_points_iff (p : P) (h : H) :
    p ∈ projectivePointsIn (projectiveKernel h) ↔ h.rep p.rep = 0 := by
  rw [mem_projectivePointsIn, p.submodule_eq, Submodule.span_singleton_le_iff_mem,
    projectiveKernel, LinearMap.mem_ker]

omit [Finite K] in
private theorem projectiveColumns_some_rep (i : I) (h : H) :
    projectiveColumns i (some h) = hyperplaneValue h.rep (projectiveOrbitRep i) := by
  cases i with
  | none => simp [projectiveColumns, hyperplaneValue, projectiveOrbitRep]
  | some p =>
    by_cases hp : h.rep p.rep = 0 <;>
      simp only [projectiveColumns, projectiveIncidenceIndicator, mem_projectiveKernel_points_iff,
        hyperplaneValue, projectiveOrbitRep, hp, ite_true, ite_false]

omit [Finite K] in
private theorem projectiveColumns_some_orbit (v : V) (h : H) :
    projectiveColumns (projectiveOrbit (K := K) v) (some h) = hyperplaneValue h.rep v := by
  rw [projectiveColumns_some_rep]
  obtain ⟨a, ha⟩ := exists_unit_smul_projectiveOrbitRep (K := K) v
  have hval := congrArg h.rep ha
  rw [map_smul, smul_eq_mul] at hval
  have htest : h.rep v = 0 ↔ h.rep (projectiveOrbitRep (projectiveOrbit (K := K) v)) = 0 := by
    rw [← hval, mul_eq_zero]
    simp [Units.ne_zero]
  simp only [hyperplaneValue, htest]

/-- The constant and hyperplane eigenvalues of the translate matrix. -/
private noncomputable def projectiveOrbitEigenvalue : Option H → R
  | none => C (q - 1) * ∑ p : P, X p
  | some h => C q * (∑ p ∈ projectivePointsIn (projectiveKernel h), X p) - ∑ p : P, X p

/-- Unit translates act on the constant column by the total weighted number of translates. -/
private theorem projectiveOrbitMatrix_constant (i : I) :
    (∑ j : I, projectiveOrbitMatrix i j * C (projectiveColumns j (none : Option H))) =
      projectiveOrbitEigenvalue (none : Option H) := by
  rw [projectiveOrbitMatrix_sum]
  simp only [projectiveColumns, map_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    projectiveOrbitEigenvalue]
  have hcard : ((unitScalars).card : R) = C (q - 1) := by
    rw [← card_unitScalars (K := K), map_natCast]
  rw [hcard, ← Finset.sum_mul, mul_comm]

/-- Unit translates act on the lifted hyperplane column by its incidence polynomial. -/
private theorem projectiveOrbitMatrix_hyperplane (i : I) (h : H) :
    (∑ j : I, projectiveOrbitMatrix i j * C (projectiveColumns j (some h))) =
      C (projectiveColumns i (some h)) * projectiveOrbitEigenvalue (some h) := by
  rw [projectiveOrbitMatrix_sum]
  simp_rw [projectiveColumns_some_orbit, ← map_sum, sum_hyperplaneValue_units]
  rw [projectiveColumns_some_rep, projectiveOrbitEigenvalue]
  let value := hyperplaneValue h.rep (projectiveOrbitRep i)
  calc
    _ = ∑ p : P, (((if p ∈ projectivePointsIn (projectiveKernel h) then X p else 0) *
          C q) * C value - X p * C value) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p ∈ projectivePointsIn (projectiveKernel h)
      · have hp' := (mem_projectiveKernel_points_iff p h).mp hp
        simp [value, hp, hp', map_sub, map_mul, mul_sub, mul_assoc]
      · have hp' : h.rep p.rep ≠ 0 := fun hz => hp ((mem_projectiveKernel_points_iff p h).mpr hz)
        simp [value, hp, hp', mul_neg]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ _),
        ← sub_mul, mul_comm _ (C value), mul_comm (C q)]

/-- Reindex the existing integer columns, then lift them through the polynomial constant map. -/
private theorem projectiveOrbitMatrix_intertwines (e : I ≃ Option H) :
    projectiveOrbitMatrix * (projectiveSquareColumns e).map (C : ℤ →+* R) =
      (projectiveSquareColumns e).map (C : ℤ →+* R) *
        Matrix.diagonal (projectiveOrbitEigenvalue ∘ e) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [projectiveSquareColumns, Matrix.map_apply, Matrix.submatrix_apply,
    id_eq, Function.comp_apply]
  cases e j with
  | none => simpa only [projectiveColumns, map_one, one_mul] using
      projectiveOrbitMatrix_constant (K := K) i
  | some h => exact projectiveOrbitMatrix_hyperplane i h

end

section

open Module MvPolynomial
open scoped Classical Matrix

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable [Fintype (Projectivization K V)] [Fintype (Projectivization K (Dual K V))]

local notation "P" => Projectivization K V
local notation "H" => Projectivization K (Dual K V)
local notation "I" => Option P
local notation "R" => MvPolynomial P ℤ
local notation "q" => (Nat.card K : ℤ)
local notation "N" => projectiveCount (Nat.card K) (finrank K V)
local notation "incident" => fun h : H => projectivePointsIn (projectiveKernel h)

private theorem orbit_det_eq_eigenvalue_product :
    (projectiveOrbitMatrix (K := K) (V := V)).det = ∏ h : Option H, projectiveOrbitEigenvalue h := by
  let e : I ≃ Option H := Equiv.optionCongr projectivePointDualEquiv
  let E : Matrix I I R := (projectiveSquareColumns e).map (C : ℤ →+* R)
  let L : Matrix I I R := Matrix.diagonal (projectiveOrbitEigenvalue ∘ e)
  have hE : E.det ≠ 0 := by
    rw [show E.det = C (projectiveSquareColumns e).det from (RingHom.map_det C _).symm]
    exact C_ne_zero.mpr (projectiveSquareColumns_det_ne_zero e)
  have hmul := congrArg Matrix.det (projectiveOrbitMatrix_intertwines e)
  change (projectiveOrbitMatrix * E).det = (E * L).det at hmul
  rw [Matrix.det_mul, Matrix.det_mul] at hmul
  calc
    _ = L.det := mul_right_cancel₀ hE (hmul.trans (mul_comm _ _))
    _ = _ := by
      rw [show L.det = ∏ i : I, projectiveOrbitEigenvalue (e i) from Matrix.det_diagonal]
      exact e.prod_comp projectiveOrbitEigenvalue

/-- The actual orbit-translate determinant is the signed Stage 2 polynomial. -/
public theorem projectiveOrbitMatrix_det :
    (projectiveOrbitMatrix (K := K) (V := V)).det =
      C ((-1 : ℤ) ^ N * (q - 1)) * directCoefficientPolynomial incident q := by
  have hcard : Fintype.card H = N := by
    rw [← Nat.card_eq_fintype_card, natCard_dual_projectivization]
  rw [orbit_det_eq_eigenvalue_product, Fintype.prod_option]
  simp only [projectiveOrbitEigenvalue, directCoefficientPolynomial]
  have hfactor (h : H) :
      C q * (∑ p ∈ projectivePointsIn (projectiveKernel h), X p) - (∑ p : P, X p) =
        -((∑ p : P, X p) - C q * (∑ p ∈ projectivePointsIn (projectiveKernel h), X p)) :=
    (neg_sub _ _).symm
  simp_rw [hfactor]
  rw [Finset.prod_neg, Finset.card_univ, hcard, map_mul, map_pow, map_neg, map_one]
  ac_rfl

/-- Every determinant coefficient has the same signed integer prefactor. -/
private theorem projectiveOrbitMatrix_det_coeff (c : P →₀ ℕ) :
    (projectiveOrbitMatrix (K := K) (V := V)).det.coeff c =
      ((-1 : ℤ) ^ N * (q - 1)) * (directCoefficientPolynomial incident q).coeff c := by
  rw [projectiveOrbitMatrix_det, coeff_C_mul]

/-- Every demand vector of the registered degree has a nonzero translate determinant coefficient. -/
public theorem projectiveOrbitMatrix_det_coeff_ne_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hq : Nat.card K = 2 ^ ℓ) (hs : 1 ≤ finrank K V)
    (c : P →₀ ℕ) (hc : c.sum (fun _ k => k) = N + 1) :
    (projectiveOrbitMatrix (K := K) (V := V)).det.coeff c ≠ 0 := by
  have hq_pos : 1 < Nat.card K := Finite.one_lt_card
  have hw : q - 1 ≠ 0 := by omega
  rw [projectiveOrbitMatrix_det_coeff]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) hw)
    (projectiveDirectCoefficient_ne_zero hℓ hq hs c hc)

end

end D5.S3.Combinatorics.FunctionalBatch.ProjectiveOrbit
