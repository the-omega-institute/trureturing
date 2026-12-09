/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RealCompositionCompression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp five-by-five purity among compressions of square eight-dimensional norm compositions. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.QutritSharpPurity
import D5.S3.VertexAlgebra.MonsterTwistedOctonionNorm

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

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
