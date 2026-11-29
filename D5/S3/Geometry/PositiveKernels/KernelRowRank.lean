/- GID: D5/S3/Geometry/PositiveKernels/KernelRowRank
   generality: G
   mirror-B: D5/B/S3/Geometry/PositiveKernels/KernelRowRank
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Identify sampled Gram ranks with the dimension of the complete kernel-row span. -/

module

import OmegaBuild.Commands
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import D5.S3.Quantum.TensorNetworks.BridgeGraph.QuantumMaxFlowBound
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Omega original.

# Global row span from a finite kernel sample

The sampled left null space gives all global row relations exactly when each outside
column belongs to the sampled matrix column space. Under this condition the matrix rank
equals the dimension of the global row span, including singular and empty samples.

For a rank-deficient sample, positive semidefinite completions of the sampled rows of
each one-point extension certify the column condition. At full rank the column space
is the whole coefficient space.
The positivity field may have nontrivial star.
The universal right-null-vector law holds exactly when the sampled matrix and its
transpose have the same kernel and every outside column is in the sampled range.
-/

compile_only_with_mathlib

public section

open Matrix
open scoped BigOperators

namespace OmegaMath.KernelRowRank

variable {X F E : Type*} [Field F] [Field E]

-- A sampled left relation annihilates the column space, and these relations exhaust
-- its annihilator by the coordinate representation of linear functionals.
private theorem mem_range_mulVecLin_iff {ι : Type*} [Fintype ι] (G : Matrix ι ι F)
    (v : ι → F) :
    v ∈ LinearMap.range G.mulVecLin ↔
      ∀ a : ι → F, a ᵥ* G = 0 → a ⬝ᵥ v = 0 := by
  classical
  constructor
  · rintro ⟨b, rfl⟩ a ha
    rw [Matrix.mulVecLin_apply, dotProduct_mulVec, ha, zero_dotProduct]
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    let a : ι → F := fun i => φ (Pi.single i 1)
    have hrepr (w : ι → F) : φ w = a ⬝ᵥ w := by
      have hs := congrArg (fun g : Module.Dual F (ι → F) => g w)
        ((Pi.basisFun F ι).sum_dual_apply_smul_coord φ)
      simpa [a, dotProduct, LinearMap.sum_apply, LinearMap.smul_apply,
        Module.Basis.coord_apply, Pi.basisFun_apply] using hs.symm
    have ha : a ᵥ* G = 0 := by
      funext j
      have hz := (Submodule.mem_dualAnnihilator φ).mp hφ _
        (LinearMap.mem_range_self G.mulVecLin (Pi.single j 1))
      rw [hrepr, Matrix.mulVecLin_apply, dotProduct_mulVec, dotProduct_single_one] at hz
      exact hz
    exact (hrepr v).trans (h a ha)

/-- One prescribed column `b` and the sample `G` admit a PSD completion exactly when
`G` is PSD and `b` lies in its column range. If `G *ᵥ v = b`, congruence by `[v | I]`
gives a completion with a free new diagonal. -/
theorem exists_posSemidef_completion_iff {E ι : Type*} [Field E] [PartialOrder E]
    [StarRing E] [StarOrderedRing E] [Fintype ι] (G : Matrix ι ι E) (b : ι → E) :
    (∃ A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) E,
      A.PosSemidef ∧ A.toBlocks₂₁.col () = b ∧ A.toBlocks₂₂ = G) ↔
      G.PosSemidef ∧ b ∈ LinearMap.range G.mulVecLin := by
  classical
  constructor
  · rintro ⟨A, hA, hb, hG⟩
    refine ⟨hG ▸ hA.submatrix Sum.inr, (mem_range_mulVecLin_iff G b).mpr fun a ha => ?_⟩
    let w : Unit ⊕ ι → E := Sum.elim 0 a
    have hleft : w ᵥ* A = Sum.elim (a ᵥ* A.toBlocks₂₁) 0 := by
      conv_lhs => rw [← A.fromBlocks_toBlocks]
      simp [vecMul_fromBlocks, show w ∘ Sum.inl = 0 from rfl,
        show w ∘ Sum.inr = a from rfl, hG, ha]
    have hstar : A *ᵥ star w = star (w ᵥ* A) := by
      rw [star_vecMul, hA.isHermitian.eq]
    have hquad : star (star w) ⬝ᵥ (A *ᵥ star w) = 0 := by
      rw [hstar, hleft, star_star]
      simp [w, dotProduct, Fintype.sum_sum_type]
    have hzero : w ᵥ* A = 0 := by
      have hz := hA.dotProduct_mulVec_zero_iff.mp hquad
      rw [hstar] at hz
      simpa using congrArg star hz
    rw [← hb]
    exact congrFun (hleft.symm.trans hzero) (Sum.inl ())
  · rintro ⟨hG, v, hv⟩
    let V := replicateCol Unit v
    have hV : G * V = replicateCol Unit b := by
      ext i j
      exact congrFun hv i
    have h := hG.conjTranspose_mul_mul_same (fromCols V (1 : Matrix ι ι E))
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_one, fromRows_mul,
      one_mul, fromRows_mul_fromCols, mul_one, hV] at h
    exact ⟨_, h, rfl, rfl⟩

/-- All sampled left relations extend to the full rows exactly when every outside column
belongs to the range of the sampled matrix acting on column vectors. -/
theorem outside_columns_mem_range_iff {K : X → X → F} {n : ℕ} (p : Fin n → X) :
    (∀ x ∉ Set.range p, (fun i => K (p i) x) ∈
      LinearMap.range (Matrix.of fun i j => K (p i) (p j)).mulVecLin) ↔
    ∀ a : Fin n → F, a ᵥ* (Matrix.of fun i j => K (p i) (p j)) = 0 ↔
      ∑ i, a i • K (p i) = 0 := by
  constructor
  · intro h a
    constructor
    · intro ha
      funext x
      by_cases hx : x ∈ Set.range p
      · obtain ⟨j, rfl⟩ := hx
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          using congrFun ha j
      · simpa [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          (mem_range_mulVecLin_iff _ _).mp (h x hx) a ha
    · intro ha
      funext j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using congrFun ha (p j)
  · intro h x _
    apply (mem_range_mulVecLin_iff _ _).mpr
    intro a ha
    simpa [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun ((h a).mp ha) x

variable [PartialOrder E] [StarRing E] [StarOrderedRing E]

private theorem outside_columns_of_psd_completion {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) E,
        A.PosSemidef ∧ ∀ i : Fin n, ∀ j : Fin (n + 1), A i.succ j = e (K (p i) (q j))) :
    ∀ x ∉ Set.range p, (fun i => K (p i) x) ∈
      LinearMap.range (Matrix.of fun i j => K (p i) (p j)).mulVecLin := by
  intro x hx
  let G : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => K (p i) (p j)
  by_cases hrank : G.rank < n
  · obtain ⟨A, hA, hrows⟩ := hpsd x hx hrank
    let b : Fin n → F := fun i => K (p i) x
    let index : Unit ⊕ Fin n → Fin (n + 1) := Sum.elim (fun _ => 0) Fin.succ
    have hb : (A.submatrix index index).toBlocks₂₁.col () = e ∘ b :=
      funext fun i => hrows i 0
    have hG : (A.submatrix index index).toBlocks₂₂ = G.map e := by
      ext i j
      exact hrows i j.succ
    have he := ((exists_posSemidef_completion_iff (G.map e) (e ∘ b)).mp
      ⟨A.submatrix index index, hA.submatrix index, hb, hG⟩).2
    obtain ⟨v, hv⟩ := he
    let := e.toAlgebra
    let embedding : F →ₗ[F] E := Algebra.linearMap F E
    obtain ⟨r, hr⟩ := embedding.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr e.injective)
    have hfix (y : F) : r (e y) = y := LinearMap.congr_fun hr y
    refine ⟨r ∘ v, ?_⟩
    ext i
    have hvi := congrArg r (congrFun hv i)
    change r (∑ j, e (G i j) * v j) = r (e (b i)) at hvi
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Function.comp_apply,
      ← RingHom.smul_toAlgebra, map_sum, map_smul, smul_eq_mul, hfix] using hvi
  · have hfull : G.rank = n := le_antisymm
      (by simpa only [Fintype.card_fin] using G.rank_le_height) (Nat.le_of_not_gt hrank)
    have hsurj := G.mulVec_surjective_iff_rank_eq_card.mpr
      (by simpa only [Fintype.card_fin] using hfull)
    exact hsurj _

/-- The left null vectors of the sampled Gram matrix are exactly the relations among the
sampled rows as functions on the full point set. -/
theorem vecMul_eq_zero_iff {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) E,
        A.PosSemidef ∧ ∀ i : Fin n, ∀ j : Fin (n + 1),
          A i.succ j = e (K (p i) (q j))) (a : Fin n → F) :
    a ᵥ* (Matrix.of fun i j => K (p i) (p j)) = 0 ↔
      ∑ i, a i • K (p i) = 0 :=
  (outside_columns_mem_range_iff p).mp (outside_columns_of_psd_completion e p hpsd) a

/-- Right null vectors are the global row relations for every coefficient vector exactly
when the sampled matrix and its transpose have the same kernel and every outside column
belongs to the range of the sampled matrix. -/
theorem mulVec_zero_iff_row_relation_iff_ker_eq {K : X → X → F} {n : ℕ} (p : Fin n → X) :
    (∀ a : Fin n → F, (Matrix.of fun i j => K (p i) (p j)).mulVecLin a = 0 ↔
      ∑ i, a i • K (p i) = 0) ↔
    (LinearMap.ker (Matrix.of fun i j => K (p i) (p j)).mulVecLin =
      LinearMap.ker (Matrix.of fun i j => K (p i) (p j))ᵀ.mulVecLin) ∧
    (∀ x ∉ Set.range p, (fun i => K (p i) x) ∈
      LinearMap.range (Matrix.of fun i j => K (p i) (p j)).mulVecLin) := by
  let G : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => K (p i) (p j)
  have hmul (hker : LinearMap.ker G.mulVecLin = LinearMap.ker Gᵀ.mulVecLin)
      (a : Fin n → F) : G.mulVecLin a = 0 ↔ a ᵥ* G = 0 := by
    rw [← LinearMap.mem_ker, hker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVec_transpose]
  constructor
  · intro hall
    have hle : LinearMap.ker G.mulVecLin ≤ LinearMap.ker Gᵀ.mulVecLin := by
      intro a ha
      have hrow := (hall a).mp (LinearMap.mem_ker.mp ha)
      apply LinearMap.mem_ker.mpr
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      funext j
      simpa [G, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using congrFun hrow (p j)
    have hd := G.mulVecLin.finrank_range_add_finrank_ker.trans
      Gᵀ.mulVecLin.finrank_range_add_finrank_ker.symm
    change G.rank + _ = Gᵀ.rank + _ at hd
    rw [Matrix.rank_transpose] at hd
    have hker := Submodule.eq_of_le_of_finrank_eq hle (Nat.add_left_cancel hd)
    exact ⟨hker, (outside_columns_mem_range_iff p).mpr fun a =>
      (hmul hker a).symm.trans (hall a)⟩
  · rintro ⟨hker, hcols⟩ a
    exact (hmul hker a).trans ((outside_columns_mem_range_iff p).mp hcols a)

-- Equality of ranks detects exactly the same condition, by restricting global relations.
private theorem rank_eq_finrank_span_iff {K : X → X → F} {n : ℕ} (p : Fin n → X) :
    (∀ x ∉ Set.range p, (fun i => K (p i) x) ∈
      LinearMap.range (Matrix.of fun i j => K (p i) (p j)).mulVecLin) ↔
    (Matrix.of fun i j => K (p i) (p j)).rank =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i))) := by
  let G : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => K (p i) (p j)
  let L := Fintype.linearCombination F (fun i => K (p i))
  have hker : LinearMap.ker Gᵀ.mulVecLin = LinearMap.ker L ↔
      ∀ a : Fin n → F, a ᵥ* G = 0 ↔ ∑ i, a i • K (p i) = 0 := by
    rw [Submodule.ext_iff]
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, L,
      Fintype.linearCombination_apply]
  have hle : LinearMap.ker L ≤ LinearMap.ker Gᵀ.mulVecLin := by
    intro a ha
    funext j
    simpa [G, L, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
      Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using congrFun (LinearMap.mem_ker.mp ha) (p j)
  have hd := Gᵀ.mulVecLin.finrank_range_add_finrank_ker.trans
    L.finrank_range_add_finrank_ker.symm
  calc
    _ ↔ LinearMap.ker Gᵀ.mulVecLin = LinearMap.ker L :=
      (outside_columns_mem_range_iff p).trans hker.symm
    _ ↔ _ := by
      change _ ↔ G.rank = _
      rw [← Fintype.range_linearCombination, ← G.rank_transpose]
      change _ ↔ Module.finrank F (LinearMap.range Gᵀ.mulVecLin) =
        Module.finrank F (LinearMap.range L)
      constructor
      · intro h
        rw [h] at hd
        exact Nat.add_right_cancel hd
      · intro h
        rw [h] at hd
        exact (Submodule.eq_of_le_of_finrank_eq hle (Nat.add_left_cancel hd).symm).symm

/-- The rank of a finite Gram matrix equals the dimension of the span of the corresponding
global kernel rows over the coefficient field. -/
theorem rank_eq_finrank_span {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) E,
        A.PosSemidef ∧ ∀ i : Fin n, ∀ j : Fin (n + 1),
          A i.succ j = e (K (p i) (q j))) :
    (Matrix.of fun i j => K (p i) (p j)).rank =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i))) :=
  (rank_eq_finrank_span_iff p).mp (outside_columns_of_psd_completion e p hpsd)

omit [PartialOrder E] [StarRing E] [StarOrderedRing E] in
/-- The rank after a field embedding equals the dimension of the original full-row span
exactly when every outside column lies in the column range of the sampled matrix. -/
theorem outside_columns_mem_range_iff_rank_map_eq_finrank_span {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X) :
    (∀ x ∉ Set.range p, (fun i => K (p i) x) ∈
      LinearMap.range (Matrix.of fun i j => K (p i) (p j)).mulVecLin) ↔
    (Matrix.of fun i j => e (K (p i) (p j))).rank =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i))) := by
  let : Algebra F E := e.toAlgebra
  change _ ↔ ((Matrix.of fun i j => K (p i) (p j)).map (algebraMap F E)).rank = _
  rw [D5.S3.Quantum.TensorNetworks.BridgeGraph.QuantumMaxFlowBound.rank_map_algebraMap,
    rank_eq_finrank_span_iff]

/-- The Gram rank computed after embedding the coefficients into the positivity field equals
the dimension of the original global row span. This includes singular samples. -/
theorem rank_map_eq_finrank_span {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) E,
        A.PosSemidef ∧ ∀ i : Fin n, ∀ j : Fin (n + 1),
          A i.succ j = e (K (p i) (q j))) :
    (Matrix.of fun i j => e (K (p i) (p j))).rank =
      Module.finrank F (Submodule.span F (Set.range fun i => K (p i))) :=
  (outside_columns_mem_range_iff_rank_map_eq_finrank_span e p).mp
    (outside_columns_of_psd_completion e p hpsd)

/-- A finite family of global kernel rows is independent exactly when its Gram matrix has full
rank in the positivity field. -/
theorem linearIndependent_iff_rank_map_eq {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) E,
        A.PosSemidef ∧ ∀ i : Fin n, ∀ j : Fin (n + 1),
          A i.succ j = e (K (p i) (q j))) :
    LinearIndependent F (fun i => K (p i)) ↔
      (Matrix.of fun i j => e (K (p i) (p j))).rank = n := by
  rw [rank_map_eq_finrank_span e p hpsd, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

/-- A finite family of global kernel rows is independent exactly when its Gram matrix has full
rank. -/
theorem linearIndependent_iff_rank_eq {K : X → X → F} (e : F →+* E)
    {n : ℕ} (p : Fin n → X)
    (hpsd : ∀ x ∉ Set.range p, (Matrix.of fun i j => K (p i) (p j)).rank < n →
      let q : Fin (n + 1) → X := Fin.cons x p
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) E,
        A.PosSemidef ∧ ∀ i : Fin n, ∀ j : Fin (n + 1),
          A i.succ j = e (K (p i) (q j))) :
    LinearIndependent F (fun i => K (p i)) ↔
      (Matrix.of fun i j => K (p i) (p j)).rank = n := by
  rw [rank_eq_finrank_span e p hpsd, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, eq_comm]

end OmegaMath.KernelRowRank
