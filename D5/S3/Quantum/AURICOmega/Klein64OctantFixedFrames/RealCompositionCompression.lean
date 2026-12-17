/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp five-by-five purity among compressions of square eight-dimensional norm compositions. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity
import D5.S3.VertexAlgebra.MonsterTwistedOctonionNorm
import D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped BigOperators

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression

open D5.S3.Quantum.Foundation.FlatRealCompositionGram
  (normalized_gram_density_iff productVector)

def NormComposing {a b ρ : Type*} [Fintype a] [Fintype b] [Fintype ρ]
    (G : Matrix ρ (a × b) ℝ) : Prop :=
  ∀ (u : a → ℝ) (v : b → ℝ), let w := G *ᵥ productVector u v
  w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v)

private def restrictColumns {a b a' b' ρ : Type*}
    (G : Matrix ρ (a × b) ℝ) (f : a' → a) (g : b' → b) : Matrix ρ (a' × b') ℝ :=
  G.submatrix id (Prod.map f g)

private theorem row_gram_of_norm {a ρ : Type*} [Fintype a] [Fintype ρ]
    [DecidableEq a] [DecidableEq ρ]
    (M : Matrix ρ a ℝ) (hdim : Fintype.card a = Fintype.card ρ)
    (h : ∀ u, (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ u) : M * Mᵀ = 1 := by
  apply (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hdim)).mp
  have hdiag (i : a) : (M.col i) ⬝ᵥ (M.col i) = 1 := by
    simpa only [Matrix.mulVec_single_one, single_one_dotProduct, Pi.single_eq_same] using
      h (Pi.single i (1 : ℝ))
  ext i j
  change M.col i ⬝ᵥ M.col j = (1 : Matrix a a ℝ) i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.one_apply_eq] using hdiag i
  · have hp := h (Pi.single i (1 : ℝ) + Pi.single j 1)
    simp only [Matrix.mulVec_add, Matrix.mulVec_single_one, add_dotProduct, dotProduct_add,
      single_one_dotProduct, Pi.single_eq_same, Pi.single_eq_of_ne hij,
      Pi.single_eq_of_ne (Ne.symm hij), zero_add, add_zero] at hp
    have hc := dotProduct_comm (M.col j) (M.col i)
    rw [Matrix.one_apply_ne hij]
    linarith only [hp, hdiag i, hdiag j, hc]

private theorem left_slice_row_gram {a b ρ : Type*} [Fintype a] [Fintype b] [Fintype ρ]
    [DecidableEq ρ] (G : Matrix ρ (a × b) ℝ) (h : NormComposing G)
    (hdim : Fintype.card b = Fintype.card ρ) (i : a) :
    let M : Matrix ρ b ℝ := G.submatrix id (fun j => (i, j))
    M * Mᵀ = 1 := by
  classical
  intro M
  apply row_gram_of_norm M hdim
  intro v
  have hv : G *ᵥ productVector (Pi.single i (1 : ℝ)) v = M *ᵥ v := by
    ext k
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [productVector, M, Matrix.mulVec, dotProduct]
    · intro j _ hj
      simp [productVector, Pi.single_eq_of_ne hj]
    · simp
  simpa only [hv, single_one_dotProduct, Pi.single_eq_same, one_mul] using
    h (Pi.single i 1) v

private theorem right_slice_row_gram {a b ρ : Type*} [Fintype a] [Fintype b] [Fintype ρ]
    [DecidableEq ρ] (G : Matrix ρ (a × b) ℝ) (h : NormComposing G)
    (hdim : Fintype.card a = Fintype.card ρ) (j : b) :
    let M : Matrix ρ a ℝ := G.submatrix id (fun i => (i, j))
    M * Mᵀ = 1 := by
  classical
  intro M
  apply row_gram_of_norm M hdim
  intro u
  have hu : G *ᵥ productVector u (Pi.single j (1 : ℝ)) = M *ᵥ u := by
    ext k
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_eq_single j]
    · simp [productVector, M, Matrix.mulVec, dotProduct]
    · intro i _ hi
      simp [productVector, Pi.single_eq_of_ne hi]
    · simp
  simpa only [hu, single_one_dotProduct, Pi.single_eq_same, mul_one] using
    h u (Pi.single j 1)

private theorem row_gram_complement
    {a a' b b' ρ : Type*} [Fintype a] [Fintype a'] [Fintype b] [Fintype b']
    [Fintype ρ] [DecidableEq ρ]
    (G : Matrix ρ ((a ⊕ a') × (b ⊕ b')) ℝ) (h : NormComposing G)
    (ha : Fintype.card (a ⊕ a') = Fintype.card ρ)
    (hb : Fintype.card (b ⊕ b') = Fintype.card ρ) :
    let X := restrictColumns G Sum.inl Sum.inl
    let Y := restrictColumns G Sum.inr Sum.inr
    X * Xᵀ = ((Fintype.card a : ℝ) + Fintype.card b - Fintype.card ρ) •
      (1 : Matrix ρ ρ ℝ) + Y * Yᵀ := by
  classical
  intro X Y
  ext i j
  let f (x : a ⊕ a') (y : b ⊕ b') := G i (x,y) * G j (x,y)
  have hleft (x : a) : (∑ y, f (Sum.inl x) y) = (1 : Matrix ρ ρ ℝ) i j := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, f]
      using congrFun (congrFun (left_slice_row_gram G h hb (Sum.inl x)) i) j
  have hright (y : b') : (∑ x, f x (Sum.inr y)) = (1 : Matrix ρ ρ ℝ) i j := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, f]
      using congrFun (congrFun (right_slice_row_gram G h ha (Sum.inr y)) i) j
  have hleft_sum := congrArg (fun g : a → ℝ => ∑ x, g x) (funext hleft)
  have hright_sum := congrArg (fun g : b' → ℝ => ∑ y, g y) (funext hright)
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hleft_sum hright_sum
  rw [Finset.sum_comm (f := fun y x => f (Sum.inl x) (Sum.inr y)),
    Finset.sum_comm (f := fun y x => f (Sum.inr x) (Sum.inr y))] at hright_sum
  simp only [X, Y, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, restrictColumns, Matrix.submatrix_apply, id_eq, Prod.map_apply,
    Fintype.sum_prod_type]
  rw [Fintype.card_sum] at hb
  have hb' : (Fintype.card b : ℝ) + Fintype.card b' = Fintype.card ρ := by
    exact_mod_cast hb
  rw [← hb']
  dsimp [f] at hleft_sum hright_sum
  linear_combination hleft_sum - hright_sum

private theorem norm_composing_complement
    {a a' b b' ρ : Type*} [Fintype a] [Fintype a'] [Fintype b] [Fintype b'] [Fintype ρ]
    (G : Matrix ρ ((a ⊕ a') × (b ⊕ b')) ℝ) (h : NormComposing G) :
    NormComposing (restrictColumns G (Sum.inr : a' → a ⊕ a') (Sum.inr : b' → b ⊕ b')) := by
  intro u v
  let u' : a ⊕ a' → ℝ := Sum.elim 0 u
  let v' : b ⊕ b' → ℝ := Sum.elim 0 v
  have hmul : G *ᵥ productVector u' v' =
      restrictColumns G (Sum.inr : a' → a ⊕ a') (Sum.inr : b' → b ⊕ b') *ᵥ
        productVector u v := by
    ext k
    simp only [Matrix.mulVec, dotProduct, productVector, Fintype.sum_prod_type,
      Fintype.sum_sum_type, u', v', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add, restrictColumns,
      Matrix.submatrix_apply, id_eq, Prod.map_apply]
  have hleft : u' ⬝ᵥ u' = u ⬝ᵥ u := by simp [u', dotProduct, Fintype.sum_sum_type]
  have hright : v' ⬝ᵥ v' = v ⬝ᵥ v := by simp [v', dotProduct, Fintype.sum_sum_type]
  simpa only [hmul, hleft, hright] using h u' v'

private theorem trace_sq_row_gram {c ρ : Type*} [Fintype c] [Fintype ρ]
    (G : Matrix ρ c ℝ) :
    ((G * Gᵀ) * (G * Gᵀ)).trace = ((Gᵀ * G) * (Gᵀ * G)).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm G]
  simp only [Matrix.mul_assoc]

open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity
  (Flat sharp_flat_purity)

/-- In dimension eight, the raw trace of the square on five by five exceeds that of the
complementary three by three by exactly 68, so it is at most 89. -/
private theorem five_by_five_complement_purity
    (G : Matrix (Fin 8) ((Fin 5 ⊕ Fin 3) × (Fin 5 ⊕ Fin 3)) ℝ)
    (h : NormComposing G) :
    let X := restrictColumns G Sum.inl Sum.inl
    let Y := restrictColumns G Sum.inr Sum.inr
    let P := Xᵀ * X
    let Q := Yᵀ * Y
    (P * P).trace = 68 + (Q * Q).trace ∧ (P * P).trace ≤ 89 := by
  intro X Y P Q
  have hcard : Fintype.card (Fin 5 ⊕ Fin 3) = Fintype.card (Fin 8) := by
    simp [Fintype.card_sum]
  have hcomp : X * Xᵀ = (2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) + Y * Yᵀ := by
    have htwo : (Fintype.card (Fin 5) : ℝ) + Fintype.card (Fin 5) -
        Fintype.card (Fin 8) = 2 := by norm_num
    simpa only [htwo] using row_gram_complement G h hcard hcard
  have hnorm : NormComposing Y := norm_composing_complement G h
  have htrace : (Y * Yᵀ).trace = 9 := by
    have htraceY := ((normalized_gram_density_iff Y).mpr hnorm).2.1
    rw [Matrix.trace_mul_comm]
    norm_num [Matrix.trace_smul, smul_eq_mul, Fintype.card_prod] at htraceY
    linarith only [htraceY]
  have htraceSquare : (P * P).trace = 68 + (Q * Q).trace := by
    change ((Xᵀ * X) * (Xᵀ * X)).trace = 68 + ((Yᵀ * Y) * (Yᵀ * Y)).trace
    rw [← trace_sq_row_gram, ← trace_sq_row_gram, hcomp]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_one, Fintype.card_fin, htrace]
    push_cast
    ring
  have hpositive : Q.PosSemidef := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Y
  have hflat : Flat Q := by
    intro u v
    change productVector u v ⬝ᵥ ((Yᵀ * Y) *ᵥ productVector u v) = (u ⬝ᵥ u) * (v ⬝ᵥ v)
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    exact hnorm u v
  have hbound : (Q * Q).trace ≤ 21 :=
    sharp_flat_purity.1.2 ⟨Q, hpositive, hflat, rfl⟩
  exact ⟨htraceSquare, by linarith⟩

/-- The coefficient matrix of a real bilinear multiplication in split eight-dimensional
coordinates, with the two five-dimensional inputs listed first. -/
abbrev Factor := Matrix (Fin 8) ((Fin 5 ⊕ Fin 3) × (Fin 5 ⊕ Fin 3)) ℝ

/-- The normalized column Gram matrix on the two five-dimensional input factors. -/
noncomputable def compression (G : Factor) : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ :=
  let X := restrictColumns G Sum.inl Sum.inl
  (25 : ℝ)⁻¹ • (Xᵀ * X)

open D5.S3.VertexAlgebra

private abbrev coordinate : Fin 5 ⊕ Fin 3 ≃ Fin 8 := finSumFinEquiv

private def octonionCoefficients : Matrix (Fin 8) (Fin 8 × Fin 8) ℝ :=
  fun k ij => MonsterTwistedOctonionNorm.mul (Pi.single ij.1 1) (Pi.single ij.2 1) k

private def octonionFactor : Factor :=
  restrictColumns octonionCoefficients coordinate coordinate

private theorem octonionCoefficients_apply (u v : Fin 8 → ℝ) :
    octonionCoefficients *ᵥ productVector u v = MonsterTwistedOctonionNorm.mul u v := by
  ext k
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
      octonionCoefficients, productVector, MonsterTwistedOctonionNorm.mul] <;> ring

private theorem octonionFactor_norm : NormComposing octonionFactor := by
  intro u v
  let u' : Fin 8 → ℝ := u ∘ coordinate.symm
  let v' : Fin 8 → ℝ := v ∘ coordinate.symm
  have hmul : octonionFactor *ᵥ productVector u v =
      octonionCoefficients *ᵥ productVector u' v' := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, octonionFactor,
      restrictColumns, Matrix.submatrix_apply, id_eq, Prod.map_apply, productVector]
    apply Fintype.sum_equiv coordinate
    intro i
    apply Fintype.sum_equiv coordinate
    intro j
    simp [u', v']
  dsimp only
  rw [hmul, octonionCoefficients_apply]
  have h : (MonsterTwistedOctonionNorm.mul u' v') ⬝ᵥ
      (MonsterTwistedOctonionNorm.mul u' v') = (u' ⬝ᵥ u') * (v' ⬝ᵥ v') := by
    simpa only [MonsterTwistedOctonionNorm.normSq, pow_two, dotProduct] using
      MonsterTwistedOctonionNorm.norm_mul u' v'
  rw [h]
  simp only [dotProduct]
  congr 1

/-- Among normalized five-by-five Grams from square eight-dimensional real norm
compositions, the greatest purity is 89/625. -/
theorem sharp_compression_purity :
    IsGreatest {q : ℝ | ∃ G : Factor, NormComposing G ∧
      ((compression G) * (compression G)).trace = q} (89 / 625) := by
  have normalized_trace (G : Factor) :
      let X := restrictColumns G Sum.inl Sum.inl
      ((compression G) * (compression G)).trace = ((Xᵀ * X) * (Xᵀ * X)).trace / 625 := by
    simp only [compression, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  constructor
  · refine ⟨octonionFactor, octonionFactor_norm, ?_⟩
    rw [normalized_trace]
    suffices hraw : let X := restrictColumns octonionFactor Sum.inl Sum.inl
        ((Xᵀ * X) * (Xᵀ * X)).trace = 89 by rw [hraw]
    obtain ⟨hshift, _⟩ := five_by_five_complement_purity octonionFactor octonionFactor_norm
    dsimp only
    rw [hshift]
    let Y : Matrix (Fin 8) (Fin 3 × Fin 3) ℝ :=
      restrictColumns octonionFactor Sum.inr Sum.inr
    let table : Matrix (Fin 8) (Fin 3 × Fin 3) ℝ :=
      fun k ij => (![!![-1, 0, 0; 0, -1, 0; 0, 0, -1],
        !![0, 0, 0; 0, 0, -1; 0, 1, 0], !![0, 0, 1; 0, 0, 0; -1, 0, 0],
        !![0, -1, 0; 1, 0, 0; 0, 0, 0], 0, 0, 0, 0] k) ij.1 ij.2
    have hfin (i : Fin 3) : coordinate (Sum.inr i) =
        (![5,6,7] : Fin 3 → Fin 8) i := by
      fin_cases i <;> rfl
    have htable : Y = table := by
      ext k ⟨i, j⟩
      change MonsterTwistedOctonionNorm.mul (Pi.single (coordinate (Sum.inr i)) 1)
        (Pi.single (coordinate (Sum.inr j)) 1) k = _
      rw [hfin i, hfin j]
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        norm_num [table, MonsterTwistedOctonionNorm.mul, Pi.single_apply]
    have hgram : Y * Yᵀ = Matrix.diagonal ![3, 2, 2, 2, 0, 0, 0, 0] := by
      rw [htable]
      ext i j
      change (∑ p, table i p * table j p) = _
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, table]
    change 68 + ((Yᵀ * Y) * (Yᵀ * Y)).trace = 89
    rw [← trace_sq_row_gram, hgram, Matrix.diagonal_mul_diagonal]
    norm_num [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ]
  · rintro q ⟨G, hG, rfl⟩
    rw [normalized_trace]
    exact div_le_div_of_nonneg_right (five_by_five_complement_purity G hG).2 (by norm_num)

section SingletHerald

open Complex
open scoped ComplexOrder Kronecker
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Entanglement.AbsolutePPT.RealProductFlatTranspose
  (partialTranspose_ofReal_flat_gram)

private abbrev Octonion := Fin 8
private abbrev Local := Fin 5
private abbrev Qubit := Fin 2

private abbrev octonionFiveFactor : Matrix Octonion (Local × Local) ℝ :=
  restrictColumns octonionFactor Sum.inl Sum.inl

private theorem octonionFiveFactor_norm : NormComposing octonionFiveFactor := by
  intro x y
  let u : Fin 5 ⊕ Fin 3 → ℝ := Sum.elim x 0
  let v : Fin 5 ⊕ Fin 3 → ℝ := Sum.elim y 0
  have hmul : octonionFactor *ᵥ productVector u v = octonionFiveFactor *ᵥ productVector x y := by
    ext k
    simp only [Matrix.mulVec, dotProduct, productVector, Fintype.sum_prod_type,
      Fintype.sum_sum_type, u, v, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, octonionFiveFactor,
      restrictColumns, Matrix.submatrix_apply, id_eq, Prod.map_apply]
  have hu : u ⬝ᵥ u = x ⬝ᵥ x := by simp [u, dotProduct, Fintype.sum_sum_type]
  have hv : v ⬝ᵥ v = y ⬝ᵥ y := by simp [v, dotProduct, Fintype.sum_sum_type]
  simpa only [hmul, hu, hv] using octonionFactor_norm u v

private abbrev factor : Matrix Octonion (Local × Local) ℂ :=
  octonionFiveFactor.map Complex.ofReal

private theorem octonion_gram_map :
    (octonionFiveFactorᵀ * octonionFiveFactor).map Complex.ofReal = factorᴴ * factor := by
  ext p q
  simp [factor, Matrix.mul_apply, Matrix.conjTranspose_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]

local notation "ρ" => Matrix.map (compression octonionFactor) Complex.ofReal

private theorem octonion_compression_eq : ρ = (1 / 25 : ℂ) • (factorᴴ * factor) := by
  rw [← octonion_gram_map]
  ext p q
  change (↑((25 : ℝ)⁻¹ * (octonionFiveFactorᵀ * octonionFiveFactor) p q) : ℂ) = _
  push_cast
  simp [one_div]

private theorem octonion_partial_transpose :
    partialTranspose (factorᴴ * factor) = (2 : ℂ) • 1 - factorᴴ * factor := by
  rw [← octonion_gram_map]
  apply partialTranspose_ofReal_flat_gram
  · simp [Matrix.transpose_mul]
  · intro u v
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    exact octonionFiveFactor_norm u v

section ProductBound

variable {m n : Type*} [Fintype m] [Fintype n]

private def cprod (x : m → ℂ) (y : n → ℂ) : m × n → ℂ := fun ij => x ij.1 * y ij.2

private def reading (M : Matrix (m × n) (m × n) ℂ) (x : m → ℂ) (y : n → ℂ) : ℂ :=
  star (cprod x y) ⬝ᵥ (M *ᵥ cprod x y)

private def normSquared {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)

private theorem normSquared_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ normSquared v :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

private def swapSecond : ((m × n) × (m × n)) ≃ ((m × n) × (m × n)) where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem reading_partial_transpose (M : Matrix (m × n) (m × n) ℂ)
    (x : m → ℂ) (y : n → ℂ) :
    reading (partialTranspose M) x y = reading M x (star y) := by
  let f : (m × n) × (m × n) → ℂ := fun p =>
    star (cprod x y) p.1 * (partialTranspose M p.1 p.2 * cprod x y p.2)
  let g : (m × n) × (m × n) → ℂ := fun p =>
    star (cprod x (star y)) p.1 * (M p.1 p.2 * cprod x (star y) p.2)
  suffices (∑ p, f p) = ∑ p, g p by
    simpa only [Fintype.sum_prod_type, f, g, reading, mulVec, dotProduct, Finset.mul_sum]
      using this
  apply Fintype.sum_equiv swapSecond
  intro ⟨⟨i, j⟩, ⟨k, l⟩⟩
  simp [f, g, partialTranspose, swapSecond, cprod]
  ring

private theorem star_dot_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = (normSquared v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, normSquared, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]

private theorem normSquared_cprod (x : m → ℂ) (y : n → ℂ) :
    normSquared (cprod x y) = normSquared x * normSquared y := by
  simp only [normSquared, cprod, Fintype.sum_prod_type, Complex.normSq_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]

private theorem reading_complement [DecidableEq m] [DecidableEq n]
    (M : Matrix (m × n) (m × n) ℂ)
    (htranspose : partialTranspose M = (2 : ℂ) • 1 - M)
    (x : m → ℂ) (y : n → ℂ) :
    reading M x y + reading M x (star y) = (2 * (normSquared x * normSquared y) : ℝ) := by
  rw [← reading_partial_transpose, htranspose]
  simp [reading, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_dot_self, normSquared_cprod]

private theorem reading_le [DecidableEq m] [DecidableEq n]
    (M : Matrix (m × n) (m × n) ℂ)
    (hM : M.PosSemidef) (htranspose : partialTranspose M = (2 : ℂ) • 1 - M)
    (x : m → ℂ) (y : n → ℂ) :
    (reading M x y).re ≤ 2 * (normSquared x * normSquared y) := by
  have h := congrArg Complex.re (reading_complement M htranspose x y)
  simp only [Complex.add_re, Complex.ofReal_re] at h
  have hn : 0 ≤ (reading M x (star y)).re :=
    (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (cprod x (star y)))).1
  linarith

end ProductBound

private def left : Matrix Local Qubit ℂ := !![1, 0; I, 0; 0, 1; 0, I; 0, 0]
private def right : Matrix Local Qubit ℂ := !![0, 1; 0, I; 1, 0; -I, 0; 0, 0]

private abbrev embedding : Matrix (Local × Local) (Qubit × Qubit) ℂ := left ⊗ₖ right

private def w (q : Qubit × Qubit) : ℂ := (!![0, 1; -1, 0] : Matrix Qubit Qubit ℂ) q.1 q.2
private def v : Octonion → ℂ := ![1, I, 0, 0, 0, 0, 0, 0]
private def output : Matrix Octonion (Qubit × Qubit) ℂ := fun k q => v k * w q

private def singletSignMatrix : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
  fun p q => w p * w q

private theorem left_orthogonality : leftᴴ * left = (2 : ℂ) • (1 : Matrix Qubit Qubit ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      left, Matrix.one_apply, Complex.I_mul_I]

private theorem right_orthogonality : rightᴴ * right = (2 : ℂ) • (1 : Matrix Qubit Qubit ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      right, Matrix.one_apply, Complex.I_mul_I]

set_option maxHeartbeats 1800000 in
private theorem factor_embedding : factor * embedding = (2 : ℂ) • output := by
  have hcoord (i : Fin 5) : coordinate (Sum.inl i) = (![0, 1, 2, 3, 4] : Fin 5 → Fin 8) i := by
    fin_cases i <;> rfl
  ext k ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      embedding, Matrix.kronecker_apply, left, right, Complex.I_mul_I]
  all_goals
    fin_cases k <;>
      norm_num [factor, octonionFiveFactor, octonionFactor, restrictColumns, octonionCoefficients,
        hcoord, MonsterTwistedOctonionNorm.mul, Pi.single_apply,
        output, v, w, Complex.I_mul_I]
  all_goals ring

private theorem output_gram : outputᴴ * output = (2 : ℂ) • singletSignMatrix := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, output,
      v, w, singletSignMatrix, Complex.I_mul_I]

private noncomputable def normalizedEmbedding : Matrix (Local × Local) (Qubit × Qubit) ℂ :=
  (1 / 2 : ℂ) • embedding

private theorem heralded_singlet :
    normalizedEmbeddingᴴ * ρ * normalizedEmbedding =
      (2 / 25 : ℂ) • singletSignMatrix := by
  have h : factor * normalizedEmbedding = output := by
    rw [normalizedEmbedding, Matrix.mul_smul, factor_embedding, smul_smul]
    norm_num
  calc
    _ = (1 / 25 : ℂ) •
        ((factor * normalizedEmbedding)ᴴ * (factor * normalizedEmbedding)) := by
      simp only [octonion_compression_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    _ = _ := by
      rw [h, output_gram, smul_smul]
      congr 1
      ring

private noncomputable def compress (A B : Matrix Local Qubit ℂ) :
    Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
  (A ⊗ₖ B)ᴴ * ρ * (A ⊗ₖ B)

private theorem compress_diag (A B : Matrix Local Qubit ℂ) (q : Qubit × Qubit) :
    compress A B q q = (1 / 25 : ℂ) *
      reading (factorᴴ * factor) (A.col q.1) (B.col q.2) := by
  have he : compress A B = (1 / 25 : ℂ) •
      ((A ⊗ₖ B)ᴴ * ((factorᴴ * factor) * (A ⊗ₖ B))) := by
    simp only [compress, octonion_compression_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [he]
  simp [reading, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.col_apply,
    cprod, Matrix.conjTranspose_apply]

private theorem compress_diag_le (A B : Matrix Local Qubit ℂ) (q : Qubit × Qubit)
    (hA : normSquared (A.col q.1) ≤ 1) (hB : normSquared (B.col q.2) ≤ 1) :
    (compress A B q q).re ≤ 2 / 25 := by
  have h := reading_le (factorᴴ * factor) (Matrix.posSemidef_conjTranspose_mul_self factor)
    octonion_partial_transpose (A.col q.1) (B.col q.2)
  have hp : normSquared (A.col q.1) * normSquared (B.col q.2) ≤ 1 := by
    simpa using mul_le_mul hA hB (normSquared_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  rw [compress_diag]
  simp [Complex.mul_re]
  linarith

/-- Only the diagonal pattern of a scaled singlet is needed for the sharp obstruction.
In particular, the column assumptions are weaker than contraction of the adjoints. -/
private theorem singlet_herald_le (A B : Matrix Local Qubit ℂ)
    (hA : ∀ j, normSquared (A.col j) ≤ 1)
    (hB : ∀ j, normSquared (B.col j) ≤ 1)
    {t : ℂ} (hs : compress A B = t • singletSignMatrix) :
    (compress A B).trace.re ≤ 4 / 25 := by
  have h := compress_diag_le A B (0, 1) (hA 0) (hB 1)
  rw [hs] at h ⊢
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    singletSignMatrix, w] at h ⊢
  linarith

private theorem column_le_of_contraction (A : Matrix Local Qubit ℂ)
    (hA : (1 - Aᴴ * A).PosSemidef) (j : Qubit) :
    normSquared (A.col j) ≤ 1 := by
  have h := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := j))).1
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
  have he : (Aᴴ * A) j j = (normSquared (A.col j) : ℂ) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, normSquared, Matrix.col_apply,
      Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  rwa [he, Complex.ofReal_re, sub_nonneg] at h

private noncomputable def normalization : ℂ := ↑(Real.sqrt (1 / 2))

private theorem normalization_square : normalization * normalization = 1 / 2 := by
  unfold normalization
  rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private theorem normalized_orthogonality (A : Matrix Local Qubit ℂ)
    (h : Aᴴ * A = (2 : ℂ) • 1) :
    (normalization • A)ᴴ * (normalization • A) = 1 := by
  have hstar : star normalization = normalization := by simp [normalization]
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hstar,
    normalization_square, h, smul_smul]
  norm_num

/-- For the octonion compression, the greatest one-copy singlet herald rate over
one pair of local success contractions is 4/25. -/
theorem optimal_singlet_herald :
    let input := (compression octonionFactor).map Complex.ofReal
    let w := fun q : Fin 2 × Fin 2 => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) q.1 q.2
    IsGreatest {p : ℝ | ∃ (A B : Matrix (Fin 5) (Fin 2) ℂ) (t : ℂ),
      let S := (A ⊗ₖ B)ᴴ * input * (A ⊗ₖ B)
      (1 - Aᴴ * A).PosSemidef ∧ (1 - Bᴴ * B).PosSemidef ∧
        S = t • (fun a b => w a * w b : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∧
        p = S.trace.re} (4 / 25 : ℝ) := by
  change IsGreatest {p : ℝ | ∃ (A B : Matrix Local Qubit ℂ) (t : ℂ),
    (1 - Aᴴ * A).PosSemidef ∧ (1 - Bᴴ * B).PosSemidef ∧
      compress A B = t • singletSignMatrix ∧ p = (compress A B).trace.re} _
  constructor
  · have hW : (normalization • left) ⊗ₖ (normalization • right) =
        normalizedEmbedding := by
      ext p q
      change (normalization * left p.1 q.1) * (normalization * right p.2 q.2) =
        (1 / 2 : ℂ) * (left p.1 q.1 * right p.2 q.2)
      rw [← normalization_square]
      ring
    have hc : compress (normalization • left) (normalization • right) =
        normalizedEmbeddingᴴ * ρ * normalizedEmbedding := by
      rw [compress, hW]
    refine ⟨normalization • left, normalization • right, 2 / 25, ?_, ?_, ?_, ?_⟩
    · rw [normalized_orthogonality left left_orthogonality, sub_self]
      exact Matrix.PosSemidef.zero
    · rw [normalized_orthogonality right right_orthogonality, sub_self]
      exact Matrix.PosSemidef.zero
    · exact hc.trans heralded_singlet
    · rw [hc, heralded_singlet]
      norm_num [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        singletSignMatrix, w]
  · rintro p ⟨A, B, t, hA, hB, hs, rfl⟩
    exact singlet_herald_le A B (column_le_of_contraction A hA)
      (column_le_of_contraction B hB) hs

end SingletHerald

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
