/- GID: D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/CompletelyPositive
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/CompletelyPositive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One-copy completely positive branches for exact cell permutations act by scaled monomial conjugation. -/

import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import D5.S3.Quantum.Matrix.MonomialDiagonalPreserving
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations


namespace D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.CompletelyPositive

namespace PhysicalKrausEntries
open _root_.Matrix
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

private theorem basis_entry (A : Matrix I I ℂ) (i a b : I) :
    (A * Matrix.single i i (1:ℂ) * Aᴴ) a b = A a i * star (A b i) := by
  rw [single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
    mulVec_single_one, single_one_vecMul]
  rfl

/-- If the diagonal image of a basis projector is supported on one label,
every Kraus matrix sends that basis vector to the same output ray. -/
private theorem kraus_column_supported (A : K → Matrix I I ℂ) (i b : I)
    (zero : (∑ r, A r * Matrix.single i i (1:ℂ) * (A r)ᴴ) b b = 0) (k : K) :
    A k b i = 0 := by
  simp only [Matrix.sum_apply, basis_entry] at zero
  have h := congrArg Complex.re zero
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.zero_re] at h
  exact Complex.normSq_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Complex.normSq_nonneg (A r b i)).mp
      h k (Finset.mem_univ k)

omit [DecidableEq I] in
private theorem monomial_entry (A : Matrix I I ℂ) (σ : Equiv.Perm I)
    (supported : ∀ a i, a ≠ σ i → A a i = 0) (X : Matrix I I ℂ) (i j : I) :
    (A * X * Aᴴ) (σ i) (σ j) = A (σ i) i * star (A (σ j) j) * X i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [conjTranspose_apply]
      ring
    · intro r _ ne
      rw [supported _ _ (fun h => ne (σ.injective h.symm)),zero_mul]
    · simp
  · intro r _ ne
    rw [conjTranspose_apply,supported _ _ (fun h => ne (σ.injective h.symm)),star_zero,mul_zero]
  · simp

omit [DecidableEq I] in
/-- The surviving Kraus coefficients are the Gram entries of the
vectors of multipliers on the input basis rays. -/
private theorem supported_kraus_gram (A : K → Matrix I I ℂ) (σ : Equiv.Perm I)
    (supported : ∀ k a i, a ≠ σ i → A k a i = 0)
    (X : Matrix I I ℂ) (i j : I) :
    let v (i : I) : EuclideanSpace ℂ K := WithLp.toLp 2 (fun k => A k (σ i) i)
    (∑ k, A k * X * (A k)ᴴ) (σ i) (σ j) = ⟪v j,v i⟫_ℂ * X i j := by
  simp only [Matrix.sum_apply, monomial_entry _ _ (supported _)]
  rw [← Finset.sum_mul]
  congr 1

end PhysicalKrausEntries

namespace PhysicalPhaseGram
open scoped InnerProductSpace ComplexConjugate

variable {L K : Type*} [Nonempty L] [Fintype K]

/-- A complex Gram matrix whose entries all have the same positive
modulus is a positive scalar times the outer product of unit phases. -/
private theorem equal_modulus_gram (v : L → EuclideanSpace ℂ K) (p : ℝ) (pos : 0 < p)
    (diag : ∀ i, ⟪v i, v i⟫_ℂ = (p:ℂ))
    (modulus : ∀ i j, ‖⟪v j, v i⟫_ℂ‖ = p) :
    ∃ phase : L → ℂ, (∀ i, ‖phase i‖ = 1) ∧
      ∀ i j, ⟪v j, v i⟫_ℂ = (p:ℂ)*phase i*conj (phase j) := by
  let root : L := Classical.choice inferInstance
  have sq (i : L) : ‖v i‖^2 = p := by
    rw [@norm_sq_eq_re_inner ℂ, diag]
    exact Complex.ofReal_re p
  have nz (i : L) : v i ≠ 0 := by
    intro h
    have s := sq i
    rw [h,norm_zero] at s
    norm_num at s
    exact (ne_of_gt pos) s.symm
  have same (i : L) : ‖v i‖ = ‖v root‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((sq i).trans (sq root).symm)
  have collinear (i : L) : ∃ c : ℂ, c ≠ 0 ∧ v i = c • v root := by
    apply (norm_inner_eq_norm_iff (nz root) (nz i)).mp
    rw [modulus, same i, ← pow_two, sq]
  choose phase _ phases using collinear
  have unit (i : L) : ‖phase i‖ = 1 := by
    apply (mul_right_inj' (norm_ne_zero_iff.mpr (nz root))).mp
    rw [mul_one, mul_comm ‖v root‖ ‖phase i‖, ← norm_smul, ← phases i, same i]
  refine ⟨phase,unit,fun i j => ?_⟩
  conv_lhs => rw [phases i, phases j]
  rw [inner_smul_left, inner_smul_right, diag]
  ring

end PhysicalPhaseGram

namespace PhysicalKrausPairGram
open _root_.Matrix
open scoped ComplexOrder InnerProductSpace
open D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum
  (physicalReadout)

variable {I : Type} {K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

omit [DecidableEq I] in
/-- Equal normalized cell readings for a balanced pair force the
three relevant Gram entries of a monomial Kraus family to have equal modulus. -/
private theorem pair_gram_moduli (v : I → EuclideanSpace ℂ K) (i j : I)
    (Z : Matrix I I ℂ) (a b : I) (p : ℂ) (hp : p ≠ 0)
    (p11 : Z a a = p * ⟪v i,v i⟫_ℂ)
    (p22 : Z b b = p * ⟪v j,v j⟫_ℂ)
    (p12 : Z a b = p * ⟪v j,v i⟫_ℂ)
    (den : (Z*Z).trace.re ≠ 0)
    (diagReadings : physicalReadout Z a a = physicalReadout Z b b)
    (crossReading : physicalReadout Z a a = physicalReadout Z a b) :
    ‖⟪v i,v i⟫_ℂ‖ = ‖⟪v j,v j⟫_ℂ‖ ∧
      ‖⟪v j,v i⟫_ℂ‖ = ‖⟪v i,v i⟫_ℂ‖ := by
  have compare (c d : I) (same : physicalReadout Z a a = physicalReadout Z c d) :
      ‖Z a a‖ = ‖Z c d‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (div_left_inj' den).mp same
  refine ⟨?_,?_⟩
  · have h := compare b b diagReadings
    rw [p11,p22,norm_mul,norm_mul] at h
    exact (mul_right_inj' (norm_ne_zero_iff.mpr hp)).mp h
  · have h := compare a b crossReading
    rw [p11,p12,norm_mul,norm_mul] at h
    exact ((mul_right_inj' (norm_ne_zero_iff.mpr hp)).mp h).symm

end PhysicalKrausPairGram

namespace PhysicalKrausNormalization
open _root_.Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius
open D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum
  (Density physicalReadout physical_readout_scale norm_diagonal_sum tracePair)

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem normalize (X : Matrix I I ℂ) (psd : X.PosSemidef)
    (success : 0 < X.trace.re) :
    let Z := (1/X.trace.re : ℝ) • X
    Density Z ∧ physicalReadout Z = physicalReadout X := by
  let factor : ℝ := 1/X.trace.re
  let Z := factor • X
  have pos : 0 < factor := one_div_pos.mpr success
  have hz : Z.PosSemidef := psd.smul pos.le
  have imag := (Complex.nonneg_iff.mp psd.trace_nonneg).2
  have cast : X.trace = (X.trace.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using imag.symm
  have trace : Z.trace = 1 := by
    dsimp [Z]
    rw [Matrix.trace_smul,cast,Complex.real_smul,← Complex.ofReal_mul]
    simp [factor,success.ne']
  exact ⟨⟨hz,trace⟩, physical_readout_scale X psd factor pos⟩

private theorem mass_ne_zero (Y : Matrix I I ℂ) (psd : Y.PosSemidef) (nonzero : Y ≠ 0)
    (i j : I) : physicalReadout Y i j ≠ 0 ↔ Y i j ≠ 0 := by
  have den : 0 < (Y*Y).trace.re := by
    change 0 < tracePair Y Y
    rw [norm_diagonal_sum Y psd.isHermitian]
    exact sq_pos_of_pos (norm_pos_iff.mpr nonzero)
  unfold physicalReadout
  rw [div_ne_zero_iff, pow_ne_zero_iff (by decide : (2:ℕ) ≠ 0), norm_ne_zero_iff]
  simp [den.ne']

end PhysicalKrausNormalization

namespace PhysicalKrausMonomial
open _root_.Matrix
open scoped ComplexOrder InnerProductSpace ComplexConjugate Matrix.Norms.Frobenius
open D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum
  (physicalReadout Density norm_diagonal_sum tracePair)
open D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations
  (Realizable realizable_iff Compatible uniform_probe_entries)
open PhysicalKrausEntries
open PhysicalKrausNormalization
open PhysicalKrausPairGram
open PhysicalPhaseGram

variable {I : Type} {K : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K]

private def reduceKraus (A : K → Matrix I I ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ k, A k * X * (A k)ᴴ

omit [DecidableEq I] [Nonempty I] in
private theorem kraus_positive (A : K → Matrix I I ℂ) (X : Matrix I I ℂ)
    (positive : X.PosSemidef) : (reduceKraus A X).PosSemidef := by
  exact posSemidef_sum _ (fun k _ => positive.mul_mul_conjTranspose_same (A k))

/-- A finite Kraus success branch realizing an ordered-cell permutation
acts as a constant probability times phase and basis permutation. -/
private theorem kraus_monomial (A : K → Matrix I I ℂ) (π : Equiv.Perm (I × I))
    (success : ∀ X, Density X → 0 < (reduceKraus A X).trace.re ∧
      (reduceKraus A X).trace.re ≤ 1)
    (exactReadout : ∀ X, Density X → ∀ a b,
      physicalReadout (reduceKraus A X) (π (a,b)).1 (π (a,b)).2 =
        physicalReadout X a b) :
    ∃ σ : Equiv.Perm I, Compatible π σ ∧ ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      ∃ phase : I → ℂ, (∀ i, ‖phase i‖ = 1) ∧
      ∀ X : Matrix I I ℂ, ∀ i j, reduceKraus A X (σ i) (σ j) =
        (p:ℂ) * phase i * conj (phase j) * X i j := by
  have realizable : Realizable π := by
    intro X dens
    let Y := reduceKraus A X
    have setup := normalize Y (kraus_positive A X dens.1) (success X dens).1
    exact ⟨_,setup.1,fun i j => by rw [setup.2]; exact exactReadout X dens i j⟩
  obtain ⟨σ,compatible⟩ := (realizable_iff π).mp realizable
  have diagonalPlace (i : I) : π (i,i) = (σ i,σ i) := (compatible i i).elim id id
  have basis (i : I) : Density (Matrix.single i i (1:ℂ)) := by
    have pos : (Matrix.single i i (1:ℂ)).PosSemidef := by
      rw [single_eq_single_vecMulVec_single]
      have starSingle : star (Pi.single i (1:ℂ) : I → ℂ) = Pi.single i 1 := by
        ext j
        by_cases hj : j=i <;> simp [hj]
      simpa only [starSingle] using posSemidef_vecMulVec_self_star (Pi.single i (1:ℂ))
    exact ⟨pos,by simp⟩
  have output_psd (X : Matrix I I ℂ) (density : Density X) :=
    kraus_positive A X density.1
  have nonzero (X : Matrix I I ℂ) (density : Density X) :
      reduceKraus A X ≠ 0 := by
    intro zero
    have h := (success X density).1
    simp [zero] at h
  have basis_support (i b : I) (hb : b ≠ σ i) :
      reduceKraus A (Matrix.single i i 1) b b = 0 := by
    let j := σ.symm b
    have ij : i ≠ j := by
      intro he
      apply hb
      rw [he,Equiv.apply_symm_apply]
    have h := exactReadout _ (basis i) j j
    rw [diagonalPlace j] at h
    have image : σ j = b := Equiv.apply_symm_apply σ b
    simp only [image] at h
    have entry : (Matrix.single i i (1:ℂ)) j j = 0 := by simp [Matrix.single,ij]
    have zero : physicalReadout (reduceKraus A (Matrix.single i i 1)) b b = 0 := by
      rw [h,physicalReadout,entry]
      simp
    by_contra nz
    exact (mass_ne_zero _ (output_psd _ (basis i)) (nonzero _ (basis i)) b b).mpr nz zero
  have columns (k : K) (b i : I) (hb : b ≠ σ i) :
      A k b i = 0 := kraus_column_supported A i b (basis_support i b hb) k
  let v (i : I) : EuclideanSpace ℂ K := WithLp.toLp 2 (fun k => A k (σ i) i)
  have gram (X : Matrix I I ℂ) (i j : I) :
      reduceKraus A X (σ i) (σ j) = ⟪v j,v i⟫_ℂ * X i j :=
    supported_kraus_gram A σ columns X i j
  have trace_basis (i : I) :
      (reduceKraus A (Matrix.single i i 1)).trace = ⟪v i,v i⟫_ℂ := by
    classical
    rw [Matrix.trace]
    simp only [diag_apply]
    rw [← Equiv.sum_comp σ (fun k => reduceKraus A (Matrix.single i i 1) k k)]
    simp_rw [gram]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [Matrix.single,ne.symm]
    · simp
  have diagonalReal (i : I) :
      ⟪v i,v i⟫_ℂ = ((⟪v i,v i⟫_ℂ).re : ℂ) := by
    exact (inner_self_ofReal_re (𝕜 := ℂ) (v i)).symm
  have diagonalNorm (i : I) : ‖⟪v i,v i⟫_ℂ‖ = (⟪v i,v i⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖((‖v i‖:ℝ):ℂ)^2‖ = (((‖v i‖:ℝ):ℂ)^2).re
    rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  have pair (i j : I) :
      ‖⟪v i,v i⟫_ℂ‖ = ‖⟪v j,v j⟫_ℂ‖ ∧
        ‖⟪v j,v i⟫_ℂ‖ = ‖⟪v i,v i⟫_ℂ‖ := by
    by_cases equal : i=j
    · subst j
      exact ⟨rfl,rfl⟩
    let s : Finset I := {i,j}
    obtain ⟨X,density,entries⟩ := uniform_probe_entries s (by simp [s])
    let Y := reduceKraus A X
    let c : ℂ := 1/2
    have hp : c ≠ 0 := by norm_num [c]
    have card : s.card = 2 := by simp [s,equal]
    have x11 : X i i = c := by rw [entries]; norm_num [s,card,c]
    have x22 : X j j = c := by rw [entries]; norm_num [s,card,c]
    have x12 : X i j = c := by rw [entries]; norm_num [s,card,c]
    have x21 : X j i = c := by rw [entries]; norm_num [s,card,c]
    have z11 : Y (σ i) (σ i) = c*⟪v i,v i⟫_ℂ := by rw [show Y = reduceKraus A X from rfl,gram,x11,mul_comm]
    have z22 : Y (σ j) (σ j) = c*⟪v j,v j⟫_ℂ := by rw [show Y = reduceKraus A X from rfl,gram,x22,mul_comm]
    have z12 : Y (σ i) (σ j) = c*⟪v j,v i⟫_ℂ := by rw [show Y = reduceKraus A X from rfl,gram,x12,mul_comm]
    have den : (Y*Y).trace.re ≠ 0 := by
      change tracePair Y Y ≠ 0
      rw [norm_diagonal_sum Y (output_psd X density).isHermitian]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (nonzero X density))
    have reading1 := exactReadout X density i i
    have reading2 := exactReadout X density j j
    rw [diagonalPlace i] at reading1
    rw [diagonalPlace j] at reading2
    have sameDiag : physicalReadout Y (σ i) (σ i) = physicalReadout Y (σ j) (σ j) := by
      rw [reading1,reading2]
      simp only [physicalReadout,x11,x22]
    have sameCross : physicalReadout Y (σ i) (σ i) = physicalReadout Y (σ i) (σ j) := by
      rcases compatible i j with placed | placed
      · have h := exactReadout X density i j
        rw [placed] at h
        rw [reading1,h]
        simp only [physicalReadout,x11,x12]
      · have place : π (j,i) = (σ i,σ j) := by
          rcases compatible j i with alt | alt
          · exact False.elim (equal (congrArg Prod.fst (π.injective (placed.trans alt.symm))))
          · exact alt
        have h := exactReadout X density j i
        rw [place] at h
        rw [reading1,h]
        simp only [physicalReadout,x11,x21]
    exact pair_gram_moduli v i j Y (σ i) (σ j) c hp z11 z22 z12 den sameDiag sameCross
  let root : I := Classical.choice inferInstance
  let p := (⟪v root,v root⟫_ℂ).re
  have prob := success (Matrix.single root root 1) (basis root)
  rw [trace_basis] at prob
  have diag (i : I) : ⟪v i,v i⟫_ℂ = (p:ℂ) := by
    have h := (pair i root).1
    rw [diagonalNorm,diagonalNorm] at h
    rw [diagonalReal i,h]
  have modulus (i j : I) : ‖⟪v j,v i⟫_ℂ‖ = p := by
    rw [(pair i j).2,diag i,Complex.norm_real,Real.norm_of_nonneg prob.1.le]
  obtain ⟨phase,unit,phases⟩ := equal_modulus_gram v p prob.1 diag modulus
  exact ⟨σ,compatible,p,prob.1,prob.2,phase,unit,fun X i j => by rw [gram,phases]⟩

end PhysicalKrausMonomial


open _root_.Matrix
open scoped ComplexOrder InnerProductSpace ComplexConjugate
open PhysicalKrausEntries

section Monomial
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The monomial matrix sends the input ray i to σ i with multiplier phase i. -/
def monomial (σ : Equiv.Perm I) (phase : I → ℂ) : Matrix I I ℂ :=
  (D5.S3.Quantum.Matrix.MonomialDiagonalPreserving.monomial σ phase)ᵀ

private theorem monomial_mem_unitary (σ : Equiv.Perm I) (phase : I → ℂ)
    (unit : ∀ i, ‖phase i‖ = 1) : monomial σ phase ∈ Matrix.unitaryGroup I ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  change (monomial σ phase)ᴴ * monomial σ phase = 1
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · by_cases ij : i=j
    · subst j
      simp only [conjTranspose_apply,monomial,Matrix.transpose_apply,D5.S3.Quantum.Matrix.MonomialDiagonalPreserving.monomial_apply,eq_self,ite_true,Matrix.one_apply_eq]
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq, unit]
      norm_num
    · simp [conjTranspose_apply,monomial,σ.injective.ne ij,Matrix.one_apply_ne ij]
  · intro a _ ne
    simp [conjTranspose_apply,monomial,ne]
  · simp

private theorem monomial_conj_entry (σ : Equiv.Perm I) (phase : I → ℂ)
    (X : Matrix I I ℂ) (i j : I) :
    (monomial σ phase * X * (monomial σ phase)ᴴ) (σ i) (σ j) =
      phase i * conj (phase j) * X i j := by
  have h := PhysicalKrausEntries.monomial_entry (monomial σ phase) σ
    (fun a i ne => ite_eq_right ne) X i j
  simpa [monomial,Complex.star_def] using h


end Monomial

open _root_.Matrix
open scoped ComplexOrder MatrixOrder CStarAlgebra
open D5.S3.Quantum.Foundation.FiniteKrausChannel (krausRepresentation)
open D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations (Compatible)
open D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum (Density physicalReadout physical_readout_scale)
open PhysicalKrausMonomial (kraus_monomial reduceKraus kraus_positive)
open PhysicalKrausNormalization (mass_ne_zero)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

noncomputable def action
    (Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ)) (X : Matrix I I ℂ) :
    Matrix I I ℂ := CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X))

/-- Exact ordered-cell readout with trace at most one characterizes a
one-copy success branch as scaled monomial unitary conjugation.
Readout preservation forces positive success on each input density. -/
theorem completely_positive_monomial
    (Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ))
    (π : Equiv.Perm (I × I)) :
    ((∀ X, Density X → (action Φ X).trace.re ≤ 1) ∧
      (∀ X, Density X → ∀ a b,
        physicalReadout (action Φ X) (π (a,b)).1 (π (a,b)).2 = physicalReadout X a b)) ↔
    (∃ σ : Equiv.Perm I, Compatible π σ ∧ ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      ∃ phase : I → ℂ, (∀ i, ‖phase i‖ = 1) ∧
      monomial σ phase ∈ Matrix.unitaryGroup I ℂ ∧
      (∀ X : Matrix I I ℂ,
        action Φ X = (p:ℂ) • (monomial σ phase * X * (monomial σ phase)ᴴ)) ∧
      ∀ X : Matrix I I ℂ, Density X → (action Φ X).trace.re = p) := by
  constructor
  · rintro ⟨traceUpper,readings⟩
    let K := krausRepresentation Φ
    have eq (X : Matrix I I ℂ) : action Φ X = reduceKraus K.1 X := K.2 X
    have tracePositive (X : Matrix I I ℂ) (density : Density X) :
        0 < (action Φ X).trace.re := by
      have diagonal : ∃ i, X i i ≠ 0 := by
        by_contra! none
        have tr := density.2
        simp [Matrix.trace,none] at tr
      obtain ⟨i,entry⟩ := diagonal
      have input : X ≠ 0 := by
        intro zero
        exact entry (by simp [zero])
      have output : action Φ X ≠ 0 := by
        intro zero
        have r := readings X density i i
        rw [zero] at r
        exact (mass_ne_zero X density.1 input i i).mpr entry <| r.symm.trans (by
          simp [physicalReadout])
      have psd : (action Φ X).PosSemidef := by
        rw [eq]
        exact kraus_positive K.1 X density.1
      have nonnegative := Complex.nonneg_iff.mp psd.trace_nonneg
      refine lt_of_le_of_ne nonnegative.1 (fun zero => output ?_)
      exact psd.trace_eq_zero_iff.mp (Complex.ext zero.symm nonnegative.2.symm)
    obtain ⟨σ,compatible,p,p0,p1,phase,unit,entry⟩ := kraus_monomial K.1 π
      (fun X hX => by rw [← eq]; exact ⟨tracePositive X hX, traceUpper X hX⟩)
      (fun X hX a b => by rw [← eq]; exact readings X hX a b)
    let U := monomial σ phase
    have unitary : U ∈ Matrix.unitaryGroup I ℂ := monomial_mem_unitary σ phase unit
    have evaluate (X : Matrix I I ℂ) : action Φ X = (p:ℂ) • (U * X * Uᴴ) := by
      ext i j
      obtain ⟨i,rfl⟩ := σ.surjective i
      obtain ⟨j,rfl⟩ := σ.surjective j
      rw [eq,entry,Matrix.smul_apply,monomial_conj_entry,smul_eq_mul]
      ring
    refine ⟨σ,compatible,p,p0,p1,phase,unit,unitary,evaluate,fun X hX => ?_⟩
    have cancel : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp unitary
    rw [evaluate,Matrix.trace_smul,Matrix.trace_mul_comm (U * X) Uᴴ,
      ← Matrix.mul_assoc,cancel,Matrix.one_mul,hX.2,smul_eq_mul,mul_one,Complex.ofReal_re]
  · rintro ⟨σ,compatible,p,p0,p1,phase,unit,unitary,evaluate,traceLaw⟩
    refine ⟨fun X density => (traceLaw X density).trans_le p1, ?_⟩
    intro X density i j
    let U := monomial σ phase
    let Y := U * X * Uᴴ
    have cancel : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp unitary
    have psd : Y.PosSemidef := density.1.mul_mul_conjTranspose_same U
    have output : action Φ X = p • Y := by
      rw [evaluate]
      ext a b
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Y, U]
    rw [output, physical_readout_scale Y psd p p0]
    have squareEq : Y * Y = U * (X * X) * Uᴴ := by
      dsimp [Y]
      calc
        _ = U * X * (Uᴴ * U) * X * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by simp [cancel, Matrix.mul_assoc]
    have traceEq : (Y * Y).trace = (X * X).trace := by
      rw [squareEq, Matrix.trace_mul_comm (U * (X * X)) Uᴴ,
        ← Matrix.mul_assoc, cancel, Matrix.one_mul]
    have atPlaced (a b : I) :
        physicalReadout Y (σ a) (σ b) = physicalReadout X a b := by
      unfold physicalReadout Y
      rw [monomial_conj_entry,traceEq,norm_mul,norm_mul,Complex.norm_conj,unit,unit,
        mul_one,one_mul]
    rcases compatible i j with place | place
    · rw [place]
      exact atPlaced i j
    · rw [place,atPlaced j i]
      unfold physicalReadout
      rw [← density.1.isHermitian.apply j i, Complex.star_def, Complex.norm_conj]

end D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.CompletelyPositive
