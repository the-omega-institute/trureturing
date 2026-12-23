/- GID: D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/GHZPairMarginalStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted pair disagreement certifies support on constant words. -/

import D5.S3.Quantum.TensorNetworks.OpenBoundaryMPSNoiseInstability
import D5.S3.Quantum.Foundation.FiniteDensityPurification
import D5.S3.Quantum.Divergence.FaithfulConditionalGap
import D5.S3.Quantum.Entanglement.ConicalDesignConcurrenceComparability
import D5.S3.Quantum.Fibers.PhysicalFiber

/-! Weighted disagreement and the constant-word support of finite qubit densities. -/

set_option autoImplicit false

noncomputable section

open scoped Classical

namespace D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder CStarAlgebra NNReal
open PeriodicMPSParentIntersection (Word)
open OpenBoundaryMPSNoiseInstability (reduction)
open Foundation.FiniteStateChannel (DensityState)
open Foundation.FiniteTraceDistance
open Foundation.FiniteDiamondDistance (pureState)
open Information.PartialTraceMutualInformation
open Divergence.FaithfulConditionalGap (positive_trace_contraction)
open Entanglement.ConicalDesignConcurrenceComparability (traceNorm_isometry)

variable {n : ℕ}

/-- Increasing endpoints give one representative of each unordered pair. -/
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- A nonnegative weight on each unordered pair. -/
abbrev Weights (n : ℕ) := Pair n → ℝ≥0

/-- The weight of the cut between the zero and one sites of a word. -/
def cutWeight (w : Weights n) (x : Word n) : ℝ :=
  ∑ p : Pair n, if x p.val.1 ≠ x p.val.2 then (w p : ℝ) else 0

/-- Diagonal probabilities in the computational basis. -/
def population {a : Type*} [Fintype a] [DecidableEq a] (ρ : DensityState a) (x : a) : ℝ :=
  (CStarMatrix.ofMatrix.symm ρ.val x x).re

/-- Weighted expectation of the cut of a measured word. -/
def disagreement (w : Weights n) (ρ : DensityState (Word n)) : ℝ :=
  ∑ x, cutWeight w x * population ρ x

/-- The two computational words having a single letter throughout. -/
def constant (x : Word n) : Prop := ∃ b : Fin 2, x = fun _ => b

/-- Probability outside the constant words. -/
def leakage (ρ : DensityState (Word n)) : ℝ :=
  ∑ x, if constant x then 0 else population ρ x

/-- A density is supported on a set of basis labels when all other rows vanish.
Hermiticity then gives the corresponding column condition. -/
def supported {a : Type*} [Fintype a] [DecidableEq a]
    (s : a → Prop) (ρ : DensityState a) : Prop :=
  ∀ i, ¬ s i → ∀ j, CStarMatrix.ofMatrix.symm ρ.val i j = 0

/-- A distance value is realized by a nearest supported density. -/
def nearestDistance (ρ : DensityState (Word n)) (d : ℝ) : Prop :=
  ∃ σ : DensityState (Word n), supported constant σ ∧ traceDistance ρ σ = d ∧
    ∀ τ : DensityState (Word n), supported constant τ → d ≤ traceDistance ρ τ

private theorem mul_star_self (z : ℂ) : z * star z = (Complex.normSq z : ℂ) :=
  Complex.mul_conj z

private theorem vector_mass {a : Type*} [Fintype a] (v : a → ℂ) :
    star v ⬝ᵥ v = ((∑ x, Complex.normSq (v x) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, mul_comm (star _) _, mul_star_self, Complex.ofReal_sum]

private theorem density_pos {a : Type*} [Fintype a] [DecidableEq a] (ρ : DensityState a) :
    (CStarMatrix.ofMatrix.symm ρ.val).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.property.1)

private theorem population_nonneg {a : Type*} [Fintype a] [DecidableEq a]
    (ρ : DensityState a) (x : a) : 0 ≤ population ρ x :=
  (Complex.nonneg_iff.mp ((density_pos ρ).diag_nonneg (i := x))).1

private theorem population_sum {a : Type*} [Fintype a] [DecidableEq a]
    (ρ : DensityState a) : ∑ x, population ρ x = 1 := by
  have h : (CStarMatrix.ofMatrix.symm ρ.val).trace = 1 := ρ.property.2
  simpa [population, Matrix.trace, Complex.re_sum] using congrArg Complex.re h

private theorem supported_iff_population {a : Type*} [Fintype a] [DecidableEq a]
    (s : a → Prop) (ρ : DensityState a) :
    supported s ρ ↔ ∀ x, ¬ s x → population ρ x = 0 := by
  constructor
  · intro h x hx
    simp [population, h x hx x]
  · intro h x hx y
    let A := CStarMatrix.ofMatrix.symm ρ.val
    let B := CFC.sqrt A
    have hB : Bᴴ = B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
    have hA : Bᴴ * B = A := by
      rw [hB]
      exact CFC.sqrt_mul_sqrt_self _ (density_pos ρ).nonneg
    have hsum : ∑ i, Complex.normSq (B i x) = 0 := by
      unfold population at h
      rw [← show Bᴴ * B = CStarMatrix.ofMatrix.symm ρ.val from hA] at h
      have he : (Bᴴ * B) x x = ((∑ i, Complex.normSq (B i x) : ℝ) : ℂ) := by
        rw [Matrix.mul_apply, Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.conjTranspose_apply, mul_comm]
        exact mul_star_self _
      simpa only [he, Complex.ofReal_re] using h x hx
    have hcol (i : a) : B i x = 0 :=
      Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Complex.normSq_nonneg (B i x))).mp hsum i (Finset.mem_univ i))
    rw [← show Bᴴ * B = CStarMatrix.ofMatrix.symm ρ.val from hA]
    simp [Matrix.mul_apply, hcol]

private theorem cut_nonneg (w : Weights n) (x : Word n) : 0 ≤ cutWeight w x := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs <;> positivity

private theorem cut_constant (w : Weights n) {x : Word n} (hx : constant x) :
    cutWeight w x = 0 := by
  obtain ⟨b, rfl⟩ := hx
  simp [cutWeight]

/-- A word is constant on each component of the graph of positive pair weights. -/
def componentConstant (w : Weights n) (x : Word n) : Prop :=
  ∀ i j, Relation.EqvGen
    (fun a b => ∃ p : Pair n, 0 < w p ∧ a = p.val.1 ∧ b = p.val.2) i j →
    x i = x j

private theorem cut_eq_zero_iff (w : Weights n) (x : Word n) :
    cutWeight w x = 0 ↔ componentConstant w x := by
  constructor
  · intro h i j hij
    induction hij with
    | rel i j hrel =>
        obtain ⟨p, hp, rfl, rfl⟩ := hrel
        by_contra hne
        have hle := Finset.single_le_sum (s := Finset.univ)
          (f := fun p : Pair n => if x p.val.1 ≠ x p.val.2 then (w p : ℝ) else 0)
          (fun p _ => by split_ifs <;> positivity) (Finset.mem_univ p)
        change _ ≤ cutWeight w x at hle
        rw [ite_eq_left hne, h] at hle
        exact (not_le_of_gt (show 0 < (w p : ℝ) from hp)) hle
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : 0 < w p
    · simp [h _ _ (.rel _ _ ⟨p, hp, rfl, rfl⟩)]
    · have hz : w p = 0 := le_antisymm (le_of_not_gt hp) zero_le
      simp [hz]

/-- The zero-disagreement face consists exactly of densities supported on the
words constant on each positive-weight component. -/
theorem disagreement_eq_zero_iff (w : Weights n) (ρ : DensityState (Word n)) :
    disagreement w ρ = 0 ↔ supported (componentConstant w) ρ := by
  rw [supported_iff_population]
  constructor
  · intro he x hx
    have hcut := lt_of_le_of_ne (cut_nonneg w x)
      (Ne.symm fun h => hx ((cut_eq_zero_iff w x).mp h))
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun x => cutWeight w x * population ρ x)
      (fun y _ => mul_nonneg (cut_nonneg w y) (population_nonneg ρ y)) (Finset.mem_univ x)
    change _ ≤ disagreement w ρ at h
    rw [he] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h hcut) (population_nonneg ρ x)
  · intro h
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : componentConstant w x
    · rw [(cut_eq_zero_iff w x).mpr hx, zero_mul]
    · rw [h x hx, mul_zero]


/-- The extremal cut costs are attained on nonconstant words. -/
structure CutExtrema (w : Weights n) (m M : ℝ) : Prop where
  bounds : ∀ x, ¬ constant x → m ≤ cutWeight w x ∧ cutWeight w x ≤ M
  minimum : ∃ x, ¬ constant x ∧ cutWeight w x = m
  maximum : ∃ x, ¬ constant x ∧ cutWeight w x = M

/-- At least two sites admit both cut extrema, including when the costs coincide. -/
theorem exists_cutExtrema (w : Weights n) (hn : 2 ≤ n) : ∃ m M, CutExtrema w m M := by
  classical
  let s := Finset.univ.filter (fun x : Word n => ¬ constant x)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let x : Word n := fun k => if k = i then 0 else 1
  have hx : ¬ constant x := by
    rintro ⟨b, hb⟩
    have hi : x i = 0 := ite_eq_left rfl
    have hj : x j = 1 := ite_eq_right (by intro h; have he : (1 : ℕ) = 0 := congrArg Fin.val h; omega)
    rw [hb] at hi hj
    exact (by decide : (0 : Fin 2) ≠ 1) (hi.symm.trans hj)
  have hs : s.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  obtain ⟨u, hu, hmin⟩ := s.exists_min_image (cutWeight w) hs
  obtain ⟨v, hv, hmax⟩ := s.exists_max_image (cutWeight w) hs
  exact ⟨_, _, fun y hy =>
    ⟨hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩),
      hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)⟩,
    ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩, v, (Finset.mem_filter.mp hv).2, rfl⟩

private theorem leakage_bounds (ρ : DensityState (Word n)) :
    0 ≤ leakage ρ ∧ leakage ρ ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact le_rfl
    · exact population_nonneg ρ x
  · rw [← population_sum ρ]
    apply Finset.sum_le_sum
    intro x _
    split_ifs
    · exact population_nonneg ρ x
    · exact le_rfl

/-- Expected cut cost lies between the two extremal costs times the escaping mass. -/
theorem disagreement_bounds (w : Weights n) {m M : ℝ} (h : CutExtrema w m M)
    (ρ : DensityState (Word n)) :
    m * leakage ρ ≤ disagreement w ρ ∧ disagreement w ρ ≤ M * leakage ρ := by
  unfold leakage disagreement
  simp only [Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro x hx <;> by_cases hc : constant x
  · simp [hc, cut_constant w hc]
  · simpa [hc] using mul_le_mul_of_nonneg_right (h.bounds x hc).1 (population_nonneg ρ x)
  · simp [hc, cut_constant w hc]
  · simpa [hc] using mul_le_mul_of_nonneg_right (h.bounds x hc).2 (population_nonneg ρ x)

private theorem matrix_difference_trace {a : Type*} [Fintype a] [DecidableEq a]
    (ρ σ : DensityState a) :
    (CStarMatrix.ofMatrix.symm ρ.val - CStarMatrix.ofMatrix.symm σ.val).trace = 0 :=
  Matrix.trace_sub _ _ |>.trans (sub_eq_zero.mpr (ρ.property.2.trans σ.property.2.symm))

/-- A supported comparison cannot be closer than the probability of escape. -/
theorem leakage_le_traceDistance (ρ σ : DensityState (Word n)) (hσ : supported constant σ) :
    leakage ρ ≤ traceDistance ρ σ := by
  let X := CStarMatrix.ofMatrix.symm ρ.val - CStarMatrix.ofMatrix.symm σ.val
  have hX : X.IsHermitian := (density_pos ρ).isHermitian.sub (density_pos σ).isHermitian
  have hj := CFC.posPart_sub_negPart X hX
  have hp := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hm := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have ht := congrArg (fun A : Matrix (Word n) (Word n) ℂ => A.trace.re) hj
  simp only [Matrix.trace_sub, Complex.sub_re] at ht
  rw [show X.trace = 0 from matrix_difference_trace ρ σ, Complex.zero_re] at ht
  change _ ≤ traceNorm X / 2
  rw [trace_norm_jordan_mass X hX]
  have hsum : leakage ρ ≤ (posPart X).trace.re := by
    simp only [leakage, Matrix.trace, Complex.re_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : constant x
    · rw [ite_eq_left hx]
      exact (Complex.nonneg_iff.mp (hp.diag_nonneg (i := x))).1
    · rw [ite_eq_right hx]
      have he := congrArg (fun A : Matrix (Word n) (Word n) ℂ => (A x x).re) hj
      change ((posPart X) x x - (negPart X) x x).re =
        (CStarMatrix.ofMatrix.symm ρ.val x x - CStarMatrix.ofMatrix.symm σ.val x x).re at he
      rw [hσ x hx x, sub_zero, Complex.sub_re] at he
      change (CStarMatrix.ofMatrix.symm ρ.val x x).re ≤ ((posPart X) x x).re
      rw [← he]
      exact sub_le_self _ (Complex.nonneg_iff.mp (hm.diag_nonneg (i := x))).1
  linarith


private abbrev Plane := Matrix (Fin 2) (Fin 2) ℂ

private def block (q g : ℝ) : Plane := !![(1 - q : ℝ), g; g, q]

private theorem block_trace (q g : ℝ) : (block q g).trace = 1 := by
  simp [block, Matrix.trace_fin_two]

private theorem block_hermitian (q g : ℝ) : (block q g).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, Matrix.conjTranspose_apply, Complex.star_def]

private theorem block_zero_pos : (block 0 0).PosSemidef := by
  convert Matrix.posSemidef_vecMulVec_self_star (![1, 0] : Fin 2 → ℂ) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, Matrix.vecMulVec_apply]

private theorem block_pos {q g : ℝ} (hq : 0 < q) (hg : g ^ 2 ≤ q * (1 - q)) :
    (block q g).PosSemidef := by
  let t := Real.sqrt q
  let s := Real.sqrt (1 - q - (g / t) ^ 2)
  have ht : t ^ 2 = q := Real.sq_sqrt hq.le
  have ht0 : t ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hgt : (g / t) ^ 2 = g ^ 2 / q := by rw [div_pow, ht]
  have hs : s ^ 2 = 1 - q - (g / t) ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by rw [hgt, div_le_iff₀ hq]; linarith))
  let B : Plane := !![s, 0; (g / t : ℝ), t]
  have he : Bᴴ * B = block q g := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, block, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Complex.star_def, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    · exact_mod_cast (show s * s + g / t * (g / t) = 1 - q by nlinarith)
    · exact_mod_cast (div_mul_cancel₀ g ht0)
    · exact_mod_cast (show t * (g / t) = g by rw [mul_comm, div_mul_cancel₀ g ht0])
    · exact_mod_cast (show t * t = q by nlinarith)
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem block_distance {q g d : ℝ} (hd : 0 ≤ d) (hs : q ^ 2 + g ^ 2 = d ^ 2) :
    traceNorm (block q g - block 0 0) / 2 = d := by
  let B := block q g - block 0 0
  have hB : B.IsHermitian := (block_hermitian q g).sub (block_hermitian 0 0)
  have he : Bᴴ * B = ((d : ℂ) • (1 : Plane)) * ((d : ℂ) • (1 : Plane)) := by
    rw [show Bᴴ = B from hB]
    ext i j
    have hc : (q : ℂ) ^ 2 + (g : ℂ) ^ 2 = (d : ℂ) ^ 2 := by exact_mod_cast hs
    fin_cases i <;> fin_cases j <;>
      simp [B, block, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply] <;>
      first | linear_combination hc | ring
  have hp : (0 : Plane) ≤ (d : ℂ) • 1 := (Matrix.PosSemidef.smul
    (R := ℂ) (x := (1 : Plane)) Matrix.PosSemidef.one hd).nonneg
  unfold traceNorm
  change (CFC.sqrt (Bᴴ * B)).trace.re / 2 = d
  rw [CFC.sqrt_unique he.symm hp]
  simp [Matrix.trace_smul]

section Isometry

variable {a : Type*} [Fintype a] [DecidableEq a]

private def frame (u v : a → ℂ) : Matrix a (Fin 2) ℂ :=
  Matrix.of fun x i => ![u x, v x] i

private theorem frame_isometry (u v : a → ℂ)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0)
    (hvu : star v ⬝ᵥ u = 0) : (frame u v)ᴴ * frame u v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [frame, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hu
  · simpa [frame, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using huv
  · simpa [frame, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hvu
  · simpa [frame, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hv

private def liftMatrix (V : Matrix a (Fin 2) ℂ) (X : Plane) : Matrix a a ℂ := V * X * Vᴴ

private def liftState (V : Matrix a (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    (q g : ℝ) (h : (block q g).PosSemidef) : DensityState a :=
  ⟨CStarMatrix.ofMatrix (liftMatrix V (block q g)),
    map_nonneg CStarMatrix.ofMatrixStarAlgEquiv (h.mul_mul_conjTranspose_same V).nonneg,
    by
      change (V * block q g * Vᴴ).trace = 1
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, block_trace]⟩

private theorem lift_distance (V : Matrix a (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    {q g d : ℝ} (h : (block q g).PosSemidef) (hd : 0 ≤ d) (hs : q ^ 2 + g ^ 2 = d ^ 2) :
    traceDistance (liftState V hV q g h) (liftState V hV 0 0 block_zero_pos) = d := by
  change traceNorm (V * block q g * Vᴴ - V * block 0 0 * Vᴴ) / 2 = d
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, traceNorm_isometry V hV]
  exact block_distance hd hs

private theorem liftMatrix_apply (u v : a → ℂ) (q g : ℝ) (i j : a) :
    liftMatrix (frame u v) (block q g) i j =
      ((1 - q : ℝ) : ℂ) * u i * star (u j) + (q : ℂ) * v i * star (v j) +
        (g : ℂ) * (u i * star (v j) + v i * star (u j)) := by
  simp [liftMatrix, frame, block, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  ring

end Isometry


private def zeroWord (n : ℕ) : Word n := fun _ => 0

private def basisState (x : Word n) : DensityState (Word n) :=
  pureState (Pi.single x 1) (by simp [dotProduct, Pi.single_apply])

private theorem basis_supported {x : Word n} (hx : constant x) :
    supported constant (basisState x) := by
  intro i hi j
  have hne : i ≠ x := fun h => hi (h ▸ hx)
  simp [basisState, pureState, Matrix.vecMulVec_apply, Pi.single_apply, hne]

private theorem leakage_eq_zero_iff (ρ : DensityState (Word n)) :
    leakage ρ = 0 ↔ supported constant ρ := by
  rw [supported_iff_population]
  unfold leakage
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => by split_ifs; exacts [le_rfl, population_nonneg ρ x])]
  constructor
  · intro h x hx
    simpa [hx] using h x (Finset.mem_univ x)
  · intro h x _
    split_ifs with hx
    · rfl
    · exact h x hx

private theorem traceDistance_self {a : Type*} [Fintype a] [DecidableEq a]
    (ρ : DensityState a) : traceDistance ρ ρ = 0 := by
  simp [traceDistance, traceNorm]

private def partialTraceLinear (a b : Type*) [Fintype b] :
    Matrix (a × b) (a × b) ℂ →ₗ[ℂ] Matrix a a ℂ where
  toFun := partialTraceRight
  map_add' := partialTraceRight_add
  map_smul' c X := by
    ext i j
    simp [partialTraceRight, Finset.mul_sum]

private theorem marginal_contract {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ σ : DensityState (a × b)) :
    traceDistance (marginalRight ρ) (marginalRight σ) ≤ traceDistance ρ σ := by
  let f := partialTraceLinear a b
  have hc := positive_trace_contraction f
    (fun X hX => (partialTraceRight_posSemidef (Matrix.nonneg_iff_posSemidef.mp hX)).nonneg)
    (trace_partialTraceRight (A := a) (B := b))
    (CStarMatrix.ofMatrix.symm ρ.val - CStarMatrix.ofMatrix.symm σ.val)
    ((density_pos ρ).isHermitian.sub (density_pos σ).isHermitian)
  rw [map_sub] at hc
  exact div_le_div_of_nonneg_right hc (by norm_num)

private theorem pureFrame (a b : Type*) [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (s : a → Prop) (ψ : a × b → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (q : ℝ)
    (hq : 0 < q) (hq₁ : q < 1)
    (hmass : (∑ x : a × b, if s x.1 then 0 else Complex.normSq (ψ x)) = q) :
    ∃ σ : DensityState (a × b), supported (fun x => s x.1) σ ∧
      traceDistance (pureState ψ hψ) σ = Real.sqrt q := by
  let u : a × b → ℂ := fun x => if s x.1 then ψ x / (Real.sqrt (1 - q) : ℂ) else 0
  let v : a × b → ℂ := fun x => if s x.1 then 0 else ψ x / (Real.sqrt q : ℂ)
  let r := Real.sqrt (1 - q)
  let t := Real.sqrt q
  have hr : r ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have ht : t ^ 2 = q := Real.sq_sqrt hq.le
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hq₁)).ne'
  have ht0 : t ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have htotal : ∑ x, Complex.normSq (ψ x) = 1 := by
    rw [vector_mass] at hψ
    exact_mod_cast hψ
  have hinside : (∑ x, if s x.1 then Complex.normSq (ψ x) else 0) = 1 - q := by
    have he : (∑ x, if s x.1 then Complex.normSq (ψ x) else 0) +
        (∑ x, if s x.1 then 0 else Complex.normSq (ψ x)) =
        ∑ x, Complex.normSq (ψ x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    linarith
  have hm (c : ℝ) : Complex.normSq (c : ℂ) = c ^ 2 := by simp [Complex.normSq_apply, pow_two]
  have hu : star u ⬝ᵥ u = 1 := by
    rw [vector_mass]
    have he (x : a × b) : Complex.normSq (u x) =
        (if s x.1 then Complex.normSq (ψ x) else 0) / r ^ 2 := by
      by_cases hx : s x.1 <;> simp [u, hx, Complex.normSq_div, hm, r]
    simp_rw [he]
    rw [← Finset.sum_div, hinside, ← hr, div_self (pow_ne_zero _ hr0), Complex.ofReal_one]
  have hv : star v ⬝ᵥ v = 1 := by
    rw [vector_mass]
    have he (x : a × b) : Complex.normSq (v x) =
        (if s x.1 then 0 else Complex.normSq (ψ x)) / t ^ 2 := by
      by_cases hx : s x.1 <;> simp [v, hx, Complex.normSq_div, hm, t]
    simp_rw [he]
    rw [← Finset.sum_div, hmass, ← ht, div_self (pow_ne_zero _ ht0), Complex.ofReal_one]
  have huv : star u ⬝ᵥ v = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : s x.1 <;> simp [u, v, hx]
  have hvu : star v ⬝ᵥ u = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : s x.1 <;> simp [u, v, hx]
  let V := frame u v
  have hV : Vᴴ * V = 1 := frame_isometry u v hu hv huv hvu
  have hg : (r * t) ^ 2 = q * (1 - q) := by rw [mul_pow, hr, ht, mul_comm]
  let τ := liftState V hV q (r * t) (block_pos hq hg.le)
  let σ := liftState V hV 0 0 block_zero_pos
  have hσ : supported (fun x : a × b => s x.1) σ := by
    intro i hi j
    change liftMatrix (frame u v) (block 0 0) i j = 0
    rw [liftMatrix_apply]
    simp [u, hi]
  have hdecomp (x : a × b) : ψ x = (r : ℂ) * u x + (t : ℂ) * v x := by
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    by_cases hx : s x.1
    · simp only [u, v, ite_eq_left hx, mul_zero, add_zero]
      change ψ x = (r : ℂ) * (ψ x / (r : ℂ))
      rw [mul_comm, div_mul_cancel₀ _ hrc]
    · simp only [u, v, ite_eq_right hx, mul_zero, zero_add]
      change ψ x = (t : ℂ) * (ψ x / (t : ℂ))
      rw [mul_comm, div_mul_cancel₀ _ htc]
  have heq : pureState ψ hψ = τ := by
    apply Subtype.ext
    apply CStarMatrix.ofMatrix.symm.injective
    ext i j
    change ψ i * star (ψ j) = liftMatrix (frame u v) (block q (r * t)) i j
    rw [liftMatrix_apply, hdecomp i, hdecomp j]
    have hrc : (r : ℂ) ^ 2 = 1 - q := by exact_mod_cast hr
    have htc : (t : ℂ) ^ 2 = q := by exact_mod_cast ht
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination ((u i) * (starRingEnd ℂ (u j))) * hrc +
      ((v i) * (starRingEnd ℂ (v j))) * htc
  refine ⟨σ, hσ, ?_⟩
  rw [heq]
  exact lift_distance V hV _ (Real.sqrt_nonneg q) (by rw [ht, hg] <;> nlinarith [ht])

/-- Projection of a purification supplies a comparison at distance at most the
square root of the escaping mass. -/
theorem exists_supported_traceDistance_le (ρ : DensityState (Word n)) :
    ∃ σ : DensityState (Word n), supported constant σ ∧
      traceDistance ρ σ ≤ Real.sqrt (leakage ρ) := by
  let q := leakage ρ
  obtain ⟨hq, hq₁⟩ := leakage_bounds ρ
  by_cases hz : q = 0
  · exact ⟨ρ, (leakage_eq_zero_iff ρ).mp hz, by rw [traceDistance_self]; positivity⟩
  by_cases hone : q = 1
  · refine ⟨basisState (zeroWord n), basis_supported ⟨0, rfl⟩, ?_⟩
    rw [show leakage ρ = 1 from hone, Real.sqrt_one]
    exact traceDistance_le_one _ _
  let ψ := Foundation.FiniteDensityPurification.purification ρ
  let τ := Foundation.FiniteDensityPurification.toDensity
    (MState.pure ψ.val)
  have hmarg : marginalRight τ = ρ := ψ.property.1
  have hmat := ψ.property.2
  have htr := τ.property.2
  change (CStarMatrix.ofMatrix.symm τ.val).trace = 1 at htr
  rw [hmat, Matrix.trace_vecMulVec, dotProduct_comm] at htr
  have hτ : τ = pureState (fun x => ψ.val x) htr :=
    Subtype.ext (CStarMatrix.ofMatrix.symm.injective hmat)
  have hmass : ∑ x : Word n × Word n,
      (if constant x.1 then 0 else Complex.normSq (ψ.val x)) = q := by
    rw [Fintype.sum_prod_type]
    unfold q leakage
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : constant x
    · simp [hx]
    · simp only [ite_eq_right hx]
      calc
        _ = population (marginalRight τ) x := by
          change _ = (partialTraceRight (CStarMatrix.ofMatrix.symm τ.val) x x).re
          rw [hmat]
          simp [partialTraceRight, Matrix.vecMulVec_apply, Complex.normSq_apply]
        _ = population ρ x := congrArg (fun ρ => population ρ x) hmarg
  obtain ⟨σ, hσ, hd⟩ := pureFrame (Word n) (Word n) constant _ htr q
    (lt_of_le_of_ne hq (Ne.symm hz)) (lt_of_le_of_ne hq₁ hone) hmass
  refine ⟨marginalRight σ, ?_, ?_⟩
  · intro x hx y
    change partialTraceRight (CStarMatrix.ofMatrix.symm σ.val) x y = 0
    exact Finset.sum_eq_zero fun z _ => hσ (x, z) hx (y, z)
  · change traceDistance ρ (marginalRight σ) ≤ Real.sqrt q
    calc
      _ = traceDistance (marginalRight τ) (marginalRight σ) :=
        congrArg (fun ρ => traceDistance ρ (marginalRight σ)) hmarg.symm
      _ ≤ traceDistance τ σ := marginal_contract _ _
      _ = _ := hτ.symm ▸ hd


section Compression

variable {a : Type*} [Fintype a] [DecidableEq a]

private def corner (V : Matrix a (Fin 2) ℂ) : Matrix a a ℂ →ₗ[ℂ] Plane where
  toFun X := Vᴴ * X * V
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

private def compress (V : Matrix a (Fin 2) ℂ) : Matrix a a ℂ →ₗ[ℂ] Plane :=
  corner V +
    (LinearMap.id.smulRight (block 0 0)).comp
      (Matrix.traceLinearMap a ℂ ℂ - (Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp (corner V))

private theorem compress_apply (V : Matrix a (Fin 2) ℂ) (X : Matrix a a ℂ) :
    compress V X = corner V X + (X.trace - (corner V X).trace) • block 0 0 := rfl

private theorem compress_trace (V : Matrix a (Fin 2) ℂ) (X : Matrix a a ℂ) :
    (compress V X).trace = X.trace := by
  rw [compress_apply, Matrix.trace_add, Matrix.trace_smul, block_trace, smul_eq_mul, mul_one]
  ring

private theorem compress_pos (V : Matrix a (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    (X : Matrix a a ℂ) (hX : 0 ≤ X) : 0 ≤ compress V X := by
  let R := 1 - V * Vᴴ
  have hR : Rᴴ = R := by simp [R, Matrix.conjTranspose_mul]
  have hRR : R * R = R := by
    have he : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
      calc
        _ = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by simp [hV]
    simp [R, Matrix.sub_mul, Matrix.mul_sub, he]
  have hp := (Matrix.nonneg_iff_posSemidef.mp hX).conjTranspose_mul_mul_same R
  have ht : (Rᴴ * X * R).trace = X.trace - (corner V X).trace := by
    rw [hR, Matrix.trace_mul_comm (R * X) R, ← Matrix.mul_assoc, hRR]
    change ((1 - V * Vᴴ) * X).trace = X.trace - (Vᴴ * X * V).trace
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.mul_assoc V Vᴴ X, Matrix.trace_mul_comm V]
  have hc := Complex.nonneg_iff.mp (ht ▸ hp.trace_nonneg)
  rw [compress_apply]
  apply add_nonneg ((Matrix.nonneg_iff_posSemidef.mp hX).conjTranspose_mul_mul_same V).nonneg
  have hre : (((X.trace - (corner V X).trace).re : ℝ) : ℂ) =
      X.trace - (corner V X).trace := Complex.ext rfl (by simpa using hc.2)
  rw [← hre]
  exact (block_zero_pos.smul hc.1).nonneg

private theorem corner_lift (V : Matrix a (Fin 2) ℂ) (hV : Vᴴ * V = 1) (X : Plane) :
    corner V (liftMatrix V X) = X := by
  change Vᴴ * (V * X * Vᴴ) * V = X
  calc
    _ = (Vᴴ * V) * X * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [hV]

private theorem compress_lift (V : Matrix a (Fin 2) ℂ) (hV : Vᴴ * V = 1) (q g : ℝ) :
    compress V (liftMatrix V (block q g)) = block q g := by
  rw [compress_apply, corner_lift V hV]
  have ht : (liftMatrix V (block q g)).trace = (block q g).trace := by
    unfold liftMatrix
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [ht, sub_self, zero_smul, add_zero]

private theorem compress_supported (u v : a → ℂ) (s : a → Prop)
    (hv : ∀ x, s x → v x = 0) (ρ : DensityState a) (hρ : supported s ρ) :
    compress (frame u v) (CStarMatrix.ofMatrix.symm ρ.val) = block 0 0 := by
  let X := CStarMatrix.ofMatrix.symm ρ.val
  let V := frame u v
  have hr (j : Fin 2) : corner V X 1 j = 0 := by
    change (Vᴴ * X * V) 1 j = 0
    rw [Matrix.mul_assoc]
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : s x
    · simp [V, frame, Matrix.conjTranspose_apply, hv x h]
    · have hz : (X * V) x j = 0 := by simp [Matrix.mul_apply, X, hρ x h]
      exact mul_eq_zero.mpr (Or.inr hz)
  have hc (i : Fin 2) : corner V X i 1 = 0 := by
    have hh := ((density_pos ρ).conjTranspose_mul_mul_same V).isHermitian.apply i 1
    change star (corner V X 1 i) = corner V X i 1 at hh
    simpa [hr] using hh.symm
  have he : corner V X = (corner V X 0 0) • block 0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, Matrix.smul_apply, hr, hc]
  have ht : (corner V X).trace = corner V X 0 0 := by simp [Matrix.trace_fin_two, hr]
  change compress V X = _
  rw [compress_apply, ht]
  nth_rw 1 [he]
  rw [← add_smul, add_sub_cancel]
  change X.trace • block 0 0 = _
  rw [show X.trace = 1 from ρ.property.2, one_smul]

end Compression

private theorem basis_frame (x : Word n) (v : Word n → ℂ)
    (hx : constant x) (hv : ∀ y, constant y → v y = 0) (hnorm : star v ⬝ᵥ v = 1) :
    (frame (Pi.single x 1) v)ᴴ * frame (Pi.single x 1) v = 1 := by
  refine frame_isometry _ _ ?_ hnorm ?_ ?_
  · simp [dotProduct, Pi.single_apply]
  · simpa [dotProduct, Pi.single_apply] using hv x hx
  · simp [dotProduct, Pi.single_apply, hv x hx]

private theorem lift_nearest (x : Word n) (v : Word n → ℂ)
    (hx : constant x) (hv : ∀ y, constant y → v y = 0) (hv₁ : star v ⬝ᵥ v = 1)
    {q g d : ℝ} (hpsd : (block q g).PosSemidef)
    (hd : 0 ≤ d) (he : q ^ 2 + g ^ 2 = d ^ 2) :
    let V := frame (Pi.single x 1) v
    let hV := basis_frame x v hx hv hv₁
    nearestDistance (liftState V hV q g hpsd) d := by
  dsimp only
  let V := frame (Pi.single x 1) v
  let hV := basis_frame x v hx hv hv₁
  let ρ := liftState V hV q g hpsd
  let σ := liftState V hV 0 0 block_zero_pos
  have hσ : supported constant σ := by
    intro i hi j
    have hne : i ≠ x := fun e => hi (e ▸ hx)
    change liftMatrix (frame (Pi.single x 1) v) (block 0 0) i j = 0
    rw [liftMatrix_apply]
    simp [Pi.single_apply, hne]
  refine ⟨σ, hσ, lift_distance V hV hpsd hd he, ?_⟩
  intro τ hτ
  have hc := positive_trace_contraction (compress V) (compress_pos V hV) (compress_trace V)
    (CStarMatrix.ofMatrix.symm ρ.val - CStarMatrix.ofMatrix.symm τ.val)
    ((density_pos ρ).isHermitian.sub (density_pos τ).isHermitian)
  rw [map_sub, show CStarMatrix.ofMatrix.symm ρ.val = liftMatrix V (block q g) from rfl,
    compress_lift V hV, compress_supported _ _ constant hv τ hτ] at hc
  rw [← block_distance hd he]
  exact div_le_div_of_nonneg_right hc (by norm_num)


private theorem exists_cut_vector (w : Weights n) {m M c : ℝ} (h : CutExtrema w m M)
    (hm : m ≤ c) (hM : c ≤ M) :
    ∃ v : Word n → ℂ, (∀ x, constant x → v x = 0) ∧ star v ⬝ᵥ v = 1 ∧
      ∑ x, cutWeight w x * Complex.normSq (v x) = c := by
  obtain ⟨u, hu, hcu⟩ := h.minimum
  obtain ⟨z, hz, hcz⟩ := h.maximum
  by_cases he : m = M
  · refine ⟨Pi.single u 1, ?_, by simp [dotProduct, Pi.single_apply], ?_⟩
    · intro x hx
      simp [Pi.single_apply, show x ≠ u from fun e => hu (e ▸ hx)]
    · simp [Pi.single_apply, mul_ite, hcu]
      linarith
  let t := (c - m) / (M - m)
  have hd : 0 < M - m := by
    have : m < M := lt_of_le_of_ne (hm.trans hM) he
    linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hm) hd.le
  have ht₁ : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hcost : (1 - t) * m + t * M = c := by
    have hmul : t * (M - m) = c - m := div_mul_cancel₀ _ hd.ne'
    linarith
  have huz : u ≠ z := by intro e; exact he (hcu.symm.trans (e ▸ hcz))
  let v : Word n → ℂ := fun x =>
    if x = u then (Real.sqrt (1 - t) : ℂ) else if x = z then (Real.sqrt t : ℂ) else 0
  have hmass (x : Word n) : Complex.normSq (v x) =
      (if x = u then 1 - t else 0) + (if x = z then t else 0) := by
    by_cases hx : x = u
    · subst x
      simp [v, huz, Complex.normSq_apply, Real.mul_self_sqrt (sub_nonneg.mpr ht₁)]
    · by_cases hx' : x = z
      · simp [v, hx', Ne.symm huz, Complex.normSq_apply, Real.mul_self_sqrt ht]
      · simp [v, hx, hx']
  refine ⟨v, ?_, ?_, ?_⟩
  · intro x hx
    simp [v, show x ≠ u from fun e => hu (e ▸ hx), show x ≠ z from fun e => hz (e ▸ hx)]
  · rw [vector_mass]
    simp [hmass, Finset.sum_add_distrib]
  · simp only [hmass, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
    simpa [hcu, hcz, mul_comm] using hcost

/-- The exact joint region for the measured cut, escaping mass and attained
distance to the constant-word face. -/
theorem exact_joint_region (w : Weights n) {m M : ℝ} (h : CutExtrema w m M) (e q d : ℝ) :
    (∃ ρ : DensityState (Word n), disagreement w ρ = e ∧ leakage ρ = q ∧
      nearestDistance ρ d) ↔
    0 ≤ q ∧ q ≤ 1 ∧ m * q ≤ e ∧ e ≤ M * q ∧ q ≤ d ∧ d ≤ Real.sqrt q := by
  constructor
  · rintro ⟨ρ, rfl, rfl, σ, hσ, rfl, hmin⟩
    obtain ⟨hq, hq₁⟩ := leakage_bounds ρ
    obtain ⟨hl, hu⟩ := disagreement_bounds w h ρ
    obtain ⟨τ, hτ, hd⟩ := exists_supported_traceDistance_le ρ
    exact ⟨hq, hq₁, hl, hu, leakage_le_traceDistance ρ σ hσ, (hmin τ hτ).trans hd⟩
  · rintro ⟨hq, hq₁, he₁, he₂, hqd, hd⟩
    by_cases hq₀ : q = 0
    · subst q
      have he : e = 0 := by linarith
      have hd₀ : d = 0 := le_antisymm (by simpa only [Real.sqrt_zero] using hd) hqd
      subst e
      subst d
      let ρ := basisState (zeroWord n)
      have hρ : supported constant ρ := basis_supported ⟨0, rfl⟩
      have hL := (leakage_eq_zero_iff ρ).mpr hρ
      obtain ⟨hl, hu⟩ := disagreement_bounds w h ρ
      simp only [hL, mul_zero] at hl hu
      exact ⟨ρ, le_antisymm hu hl, hL, ρ, hρ, traceDistance_self ρ,
        fun τ _ => traceDistance_nonneg _ _⟩
    have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hq₀)
    obtain ⟨v, hv, hv₁, hmean⟩ := exists_cut_vector w h
      ((le_div_iff₀ hq').mpr he₁) ((div_le_iff₀ hq').mpr he₂)
    let x := zeroWord n
    have hx : constant x := ⟨0, rfl⟩
    let g := Real.sqrt (d ^ 2 - q ^ 2)
    have hd₀ : 0 ≤ d := hq.trans hqd
    have hg : g ^ 2 = d ^ 2 - q ^ 2 := Real.sq_sqrt (by nlinarith)
    have hd₂ : d ^ 2 ≤ q := by nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg q]
    have hp := block_pos hq' (show g ^ 2 ≤ q * (1 - q) by nlinarith)
    let ρ := liftState (frame (Pi.single x 1) v) (basis_frame x v hx hv hv₁) q g hp
    have hpop (y : Word n) (hy : ¬ constant y) :
        population ρ y = q * Complex.normSq (v y) := by
      have hne : y ≠ x := fun e => hy (e ▸ hx)
      change (liftMatrix (frame (Pi.single x 1) v) (block q g) y y).re = _
      rw [liftMatrix_apply]
      simp [hne, mul_assoc, Complex.normSq_apply]
    have hvmass : ∑ y, Complex.normSq (v y) = 1 := by
      rw [vector_mass] at hv₁
      exact_mod_cast hv₁
    refine ⟨ρ, ?_, ?_, lift_nearest x v hx hv hv₁ hp hd₀ (by linarith)⟩
    · calc
        disagreement w ρ = ∑ y, q * (cutWeight w y * Complex.normSq (v y)) := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : constant y
          · simp [cut_constant w hy]
          · rw [hpop y hy]
            ring
        _ = e := by rw [← Finset.mul_sum, hmean, mul_comm, div_mul_cancel₀ _ hq₀]
    · calc
        leakage ρ = ∑ y, q * Complex.normSq (v y) := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : constant y
          · simp [hy, hv y hy]
          · simp [hy, hpop y hy]
        _ = q := by rw [← Finset.mul_sum, hvmass, mul_one]

/-- The probability of unequal outcomes in the literal partial trace to a pair. -/
def pairDisagreement (ρ : DensityState (Word n)) (p : Pair n) : ℝ :=
  let s : Finset (Fin n) := {p.val.1, p.val.2}
  let i : {i // i ∈ s} := ⟨p.val.1, by simp [s]⟩
  let j : {i // i ∈ s} := ⟨p.val.2, by simp [s]⟩
  ∑ y : {i // i ∈ s} → Fin 2,
    if y i ≠ y j then (reduction s (CStarMatrix.ofMatrix.symm ρ.val) y y).re else 0

private theorem pairDisagreement_eq (ρ : DensityState (Word n)) (p : Pair n) :
    pairDisagreement ρ p =
      ∑ x, if x p.val.1 ≠ x p.val.2 then population ρ x else 0 := by
  let s : Finset (Fin n) := {p.val.1, p.val.2}
  let es := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ s) (fun _ => Fin 2)
  let i : {i // i ∈ s} := ⟨p.val.1, by simp [s]⟩
  let j : {i // i ∈ s} := ⟨p.val.2, by simp [s]⟩
  let f : Word n → ℝ :=
    fun x => if x p.val.1 ≠ x p.val.2 then population ρ x else 0
  change (∑ y, if y i ≠ y j then
    (reduction s (CStarMatrix.ofMatrix.symm ρ.val) y y).re else 0) = ∑ x, f x
  rw [← es.symm.sum_comp f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  have he (z : {i // i ∉ s} → Fin 2) :
      es.symm (y, z) p.val.1 = y i ∧ es.symm (y, z) p.val.2 = y j := by
    simp [es, Equiv.piEquivPiSubtypeProd, i, j, s]
  simp only [f, (he _).1, (he _).2]
  by_cases hy : y i ≠ y j
  · simp only [ite_eq_left hy]
    change (∑ z, CStarMatrix.ofMatrix.symm ρ.val (es.symm (y, z)) (es.symm (y, z))).re = _
    simp [population, Complex.re_sum]
  · simp [hy]

/-- Weighted cut expectation is exactly the sum of the observed pair disagreements. -/
theorem disagreement_eq_pairMarginals (w : Weights n) (ρ : DensityState (Word n)) :
    disagreement w ρ = ∑ p, (w p : ℝ) * pairDisagreement ρ p := by
  simp only [disagreement, cutWeight, pairDisagreement_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

/-- Sharp leakage and distance bounds under a nonnegative budget on the weighted pair readouts.
Both upper bounds are attained by one input. -/
theorem sharp_budget (w : Weights n) {m M : ℝ} (h : CutExtrema w m M)
    (ε : ℝ) (hε : 0 ≤ ε) :
    let p := if m = 0 then 1 else min 1 (ε / m)
    (∀ ρ : DensityState (Word n), (∑ p, (w p : ℝ) * pairDisagreement ρ p) ≤ ε →
      leakage ρ ≤ p ∧
      ∃ σ : DensityState (Word n), supported constant σ ∧
        traceDistance ρ σ ≤ Real.sqrt p) ∧
    ∃ ρ : DensityState (Word n), (∑ p, (w p : ℝ) * pairDisagreement ρ p) ≤ ε ∧ leakage ρ = p ∧
      nearestDistance ρ (Real.sqrt p) := by
  dsimp only
  let p := if m = 0 then 1 else min 1 (ε / m)
  obtain ⟨x, hx, hcut⟩ := h.minimum
  have hm : 0 ≤ m := hcut ▸ cut_nonneg w x
  have hmM : m ≤ M := hcut ▸ (h.bounds x hx).2
  have hp : 0 ≤ p ∧ p ≤ 1 ∧ m * p ≤ ε := by
    by_cases hzero : m = 0
    · simp [p, hzero, hε]
    · have hm' := lt_of_le_of_ne hm (Ne.symm hzero)
      simp only [p, ite_eq_right hzero]
      exact ⟨le_min (by norm_num) (div_nonneg hε hm), min_le_left _ _,
        (mul_le_mul_of_nonneg_left (min_le_right 1 (ε / m)) hm).trans_eq
          (by rw [mul_comm, div_mul_cancel₀ _ hm'.ne'])⟩
  constructor
  · intro ρ hE
    rw [← disagreement_eq_pairMarginals w ρ] at hE
    have hL : leakage ρ ≤ p := by
      by_cases hzero : m = 0
      · simpa [p, hzero] using (leakage_bounds ρ).2
      · have hpos := lt_of_le_of_ne hm (Ne.symm hzero)
        simp only [p, ite_eq_right hzero, le_min_iff]
        exact ⟨(leakage_bounds ρ).2, (le_div_iff₀ hpos).mpr
          (by simpa only [mul_comm] using (disagreement_bounds w h ρ).1.trans hE)⟩
    obtain ⟨σ, hσ, hd⟩ := exists_supported_traceDistance_le ρ
    exact ⟨hL, σ, hσ, hd.trans (Real.sqrt_le_sqrt hL)⟩
  · obtain ⟨ρ, he, hL, hd⟩ := (exact_joint_region w h (m * p) p (Real.sqrt p)).mpr
      ⟨hp.1, hp.2.1, le_rfl, mul_le_mul_of_nonneg_right hmM hp.1,
        by nlinarith [Real.sq_sqrt hp.1, Real.sqrt_nonneg p], le_rfl⟩
    exact ⟨ρ, by rw [← disagreement_eq_pairMarginals w ρ, he]; exact hp.2.2, hL, hd⟩

open scoped Matrix.Norms.L2Operator in
/-- The constant-word face is nonempty and every density has a nearest point on it. -/
theorem exists_nearestDistance (ρ : DensityState (Word n)) : ∃ d, nearestDistance ρ d := by
  let a := Word n
  let τ := basisState (zeroWord n)
  have ht : supported constant τ := basis_supported ⟨0, rfl⟩
  let f : Matrix a a ℂ →ₗ[ℂ] ({x : a // ¬ constant x} × a → ℂ) :=
    { toFun := fun X x => X x.1.val x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf (σ : DensityState a) :
      f (CStarMatrix.ofMatrix.symm σ.val) = f (CStarMatrix.ofMatrix.symm τ.val) ↔
        supported constant σ := by
    constructor
    · intro h i hi j
      exact (congrFun h (⟨i, hi⟩, j)).trans (ht i hi j)
    · intro h
      funext x
      exact (h x.1.val x.1.property x.2).trans (ht x.1.val x.1.property x.2).symm
  let T := Fibers.PhysicalFiber.physicalFiber f (CStarMatrix.ofMatrix.symm τ.val)
  obtain ⟨hT, hc, _⟩ := Fibers.PhysicalFiber.finite_dimensional_physical_fiber f _
    (density_pos τ) τ.property.2
  let X := CStarMatrix.ofMatrix.symm ρ.val
  let obj : Matrix a a ℂ → ℝ := fun Y => traceNorm (X - Y) / 2
  let : CStarAlgebra (Matrix a a ℂ) := {}
  have hcont : Continuous obj := by
    have hsub : Continuous (fun Y : Matrix a a ℂ => X - Y) :=
      continuous_const.sub continuous_id
    have hg : Continuous (fun Y : Matrix a a ℂ => (X - Y)ᴴ * (X - Y)) := by
      change Continuous (fun Y : Matrix a a ℂ => star (X - Y) * (X - Y))
      exact (continuous_star.comp hsub).mul hsub
    have hs := CFC.continuousOn_sqrt.comp_continuous hg
      (fun Y => (Matrix.posSemidef_conjTranspose_mul_self (X - Y)).nonneg)
    exact ((Complex.continuous_re.comp
      ((Matrix.traceLinearMap a ℂ ℂ).continuous_of_finiteDimensional.comp hs))).div_const _
  obtain ⟨Y, hY, hmin⟩ := hc.exists_isMinOn hT hcont.continuousOn
  let σ : DensityState a := ⟨CStarMatrix.ofMatrix Y,
    map_nonneg CStarMatrix.ofMatrixStarAlgEquiv hY.2.1.nonneg, hY.2.2⟩
  refine ⟨obj Y, σ, (hf σ).mp hY.1, rfl, ?_⟩
  intro ξ hξ
  exact hmin (show CStarMatrix.ofMatrix.symm ξ.val ∈ T from
    ⟨(hf ξ).mpr hξ, density_pos ξ, ξ.property.2⟩)

end D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability
