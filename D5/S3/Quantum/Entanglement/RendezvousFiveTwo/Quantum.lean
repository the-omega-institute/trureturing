/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Separation.result; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.floor_le_probability
   digest: The dimension-ten rational projective quantum strategy and its certified winning probability. -/
import D5.S3.Quantum.Entanglement.HypercubeRendezvousQuantumGap
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Certificate
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
open scoped BigOperators symmDiff ComplexOrder Kronecker
open Finset Matrix

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo
open HypercubeRendezvousQuantumGap RendezvousVectorSystemGap Data

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def vertex (r : Slot × Bool) : Vertex 5 :=
  if r.2 then evenVertex r.1 ∆ {2} else evenVertex r.1

private theorem vertex_injective : Function.Injective vertex := by
  decide +kernel

private def vertices : (Slot × Bool) ≃ Vertex 5 :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨vertex_injective, by decide +kernel⟩)

private def label (a : Dim) : Output 5 2 :=
  ⟨output a, (by decide +kernel : ∀ b : Dim, (output b).card = 2) a⟩

private theorem label_injective : Function.Injective label := by
  decide +kernel

private def labels : Dim ≃ Output 5 2 :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨label_injective, by decide +kernel⟩)

private abbrev InputCode := Slot × Fin 5 × Bool

private def inputPair (r : InputCode) : Vertex 5 × Vertex 5 :=
  (vertex (r.1, r.2.2), vertex (neighbor r.1 r.2.1, r.2.2))

private theorem inputPair_injective : Function.Injective inputPair := by
  have h : ∀ x : Slot, Function.Injective (neighbor x) := by decide +kernel
  rintro ⟨x,k,p⟩ ⟨y,l,q⟩ e
  have e₁ : (x,p) = (y,q) := vertex_injective (congrArg Prod.fst e)
  have e₂ : (neighbor x k,p) = (neighbor y l,q) :=
    vertex_injective (congrArg Prod.snd e)
  obtain rfl : x = y := congrArg Prod.fst e₁
  obtain rfl : p = q := congrArg Prod.snd e₁
  obtain rfl : k = l := h x (congrArg Prod.fst e₂)
  rfl

private theorem relative_set (r : InputCode) :
    (inputPair r).1 ∆ (inputPair r).2 = difference r.2.1 := by
  have h : ∀ x k, evenVertex x ∆ evenVertex (neighbor x k) = difference k := by
    decide +kernel
  rcases r with ⟨x,k,p⟩
  cases p
  · exact h x k
  · change (evenVertex x ∆ {2}) ∆ (evenVertex (neighbor x k) ∆ {2}) = difference k
    rw [← symmDiff_assoc, symmDiff_right_comm (evenVertex x) {2},
      symmDiff_symmDiff_cancel_right, h]

private def promisedPairs : Finset (Vertex 5 × Vertex 5) :=
  Finset.univ.filter (fun p => (p.1 ∆ p.2).card = 4)

private theorem inputs_eq : Inputs 5 2 = Finset.univ.map ⟨inputPair, inputPair_injective⟩ := by
  have hp : Inputs 5 2 = promisedPairs := by
    ext p
    unfold Inputs Promised promisedPairs
    simp only [Finset.mem_filter, Nat.reduceMul]
  rw [hp]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    rcases Finset.mem_map.mp hp with ⟨r, _, rfl⟩
    have hc : ∀ k, (difference k).card = 4 := by decide +kernel
    simpa [promisedPairs, relative_set] using hc r.2.1
  · rw [Finset.card_map]
    decide +kernel

private def branch (k : Fin 5) (j : Fin 6) : Output 5 2 × Output 5 2 :=
  (label (winningLabels k j).1, label (winningLabels k j).2)

private theorem branch_injective (k : Fin 5) : Function.Injective (branch k) := by
  fin_cases k <;> decide +kernel

private def winningPairs (k : Fin 5) : Finset (Output 5 2 × Output 5 2) :=
  Finset.univ.filter (fun a => Disjoint a.1.val a.2.val ∧ a.1.val ∪ a.2.val = difference k)

private theorem winningPairs_eq (k : Fin 5) :
    winningPairs k = Finset.univ.map ⟨branch k, branch_injective k⟩ := by
  fin_cases k <;> decide +kernel

private def realEntry (D : BasisData) (x : Slot) (i a : Dim) : ℝ :=
  (D.entry x i a : ℝ) / D.scale x

private def basis (D : BasisData) (x : Slot) : Matrix Dim Dim ℂ :=
  Matrix.of (fun i a => Complex.ofReal (realEntry D x i a))

private def proj {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v (star v)

private theorem proj_psd {ι : Type*} [Finite ι] (v : ι → ℂ) : (proj v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

private theorem gram_complex (D : BasisData) (x : Slot) (h : orthogonalAt D x)
    (a b : Dim) :
    (∑ i : Dim, (basis D x i a) * (basis D x i b)) = if a = b then 1 else 0 := by
  have hs : (D.scale x : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hgram := h.2 a b
  change (∑ i, D.entry x i a * D.entry x i b) = _ at hgram
  simp only [basis, Matrix.of_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    realEntry, div_mul_div_comm, ← Finset.sum_div]
  have hc : (∑ i : Dim, (D.entry x i a : ℝ) * (D.entry x i b : ℝ)) =
      if a = b then (D.scale x : ℝ)^2 else 0 := by
    split_ifs at hgram ⊢ <;> exact_mod_cast hgram
  rw [hc]
  split_ifs <;> simp [pow_two, hs]

private theorem basis_orthogonal (D : BasisData) (x : Slot) (h : orthogonalAt D x) :
    (basis D x)ᴴ * basis D x = 1 := by
  ext a b
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, basis, Matrix.of_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.one_apply] using gram_complex D x h a b

private theorem proj_complete (D : BasisData) (x : Slot) (h : orthogonalAt D x) :
    (∑ a : Output 5 2, proj (fun i => basis D x i (labels.symm a))) = 1 := by
  have hb : basis D x * (basis D x)ᴴ = 1 := mul_eq_one_comm.mp (basis_orthogonal D x h)
  rw [← labels.sum_comp (fun a : Output 5 2 => proj (fun i => basis D x i (labels.symm a)))]
  simp only [Equiv.symm_apply_apply]
  rw [← hb]
  ext i j
  simp only [proj, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]

private def diagonalVector (p : Dim × Dim) : ℂ :=
  if p.1 = p.2 then 1 else 0

/-- The density of the maximally entangled vector in the computational bases. -/
def bellDensity : Matrix (Dim × Dim) (Dim × Dim) ℂ :=
  (1 / 10 : ℝ) • proj diagonalVector

private theorem bell_entry (i j : Dim × Dim) :
    bellDensity i j = if i.1 = i.2 ∧ j.1 = j.2 then (1 / 10 : ℂ) else 0 := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [bellDensity, proj, Matrix.vecMulVec_apply, diagonalVector, hi, hj, Algebra.smul_def]

private theorem bell_trace : bellDensity.trace = 1 := by
  simp [Matrix.trace, bell_entry, Fintype.sum_prod_type]

/-- On an odd input, both players use the basis of its translate by coordinate 2. -/
def strategy : QStrategy 5 2 Dim Dim where
  ρ := bellDensity
  rho_psd := (proj_psd diagonalVector).smul (by norm_num : 0 ≤ (1 / 10 : ℝ))
  rho_trace := bell_trace
  E x a := proj (fun i => basis alice (vertices.symm x).1 i (labels.symm a))
  F y b := proj (fun i => basis bob (vertices.symm y).1 i (labels.symm b))
  E_psd _ _ := proj_psd _
  F_psd _ _ := proj_psd _
  E_sum x := proj_complete alice _ ((by intro x; fin_cases x <;> decide +kernel : ∀ x : Slot, orthogonalAt alice x) (vertices.symm x).1)
  F_sum y := proj_complete bob _ ((by intro x; fin_cases x <;> decide +kernel : ∀ x : Slot, orthogonalAt bob x) (vertices.symm y).1)

private theorem proj_rank_one (v : Dim → ℂ) (hv : star v ⬝ᵥ v = 1) :
    (proj v).rank = 1 ∧ proj v * proj v = proj v := by
  constructor
  · apply le_antisymm (Matrix.rank_vecMulVec_le v (star v))
    refine Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero ?_)
    intro hz
    have hb : LinearMap.range (proj v).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hz
    have hm := LinearMap.mem_range_self (proj v).mulVecLin v
    rw [hb, Submodule.mem_bot] at hm
    have hvzero : v = 0 := by
      simpa [Matrix.mulVecLin_apply, proj, Matrix.vecMulVec_mulVec, hv] using hm
    simp [hvzero] at hv
  · simp [proj, Matrix.vecMulVec_mul_vecMulVec, hv]

private theorem basis_projector (D : BasisData) (x : Slot) (h : orthogonalAt D x) (a : Dim) :
    let P := proj (fun i => basis D x i a)
    P.rank = 1 ∧ P * P = P := by
  apply proj_rank_one
  simpa [dotProduct, Pi.star_apply, basis, Complex.star_def, Complex.conj_ofReal] using gram_complex D x h a a

/-- The effects are the rank-one orthogonal projections onto the basis columns. -/
theorem rank_one_projectors :
    (∀ x a, (strategy.E x a).rank = 1 ∧ strategy.E x a * strategy.E x a = strategy.E x a) ∧
    (∀ y b, (strategy.F y b).rank = 1 ∧ strategy.F y b * strategy.F y b = strategy.F y b) :=
  ⟨fun x a => basis_projector alice _ ((by intro x; fin_cases x <;> decide +kernel : ∀ x : Slot, orthogonalAt alice x) (vertices.symm x).1) (labels.symm a),
    fun y b => basis_projector bob _ ((by intro x; fin_cases x <;> decide +kernel : ∀ x : Slot, orthogonalAt bob x) (vertices.symm y).1) (labels.symm b)⟩

private theorem bell_trace_mul (T : Matrix (Dim × Dim) (Dim × Dim) ℂ) :
    (bellDensity * T).trace = ∑ i : Dim, ∑ j : Dim, (1 / 10 : ℂ) * T (j,j) (i,i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, bell_entry]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private theorem bell_contract (u v : Dim → ℝ) :
    (Matrix.trace (bellDensity *
      Matrix.kronecker (proj (fun i => Complex.ofReal (u i)))
        (proj (fun i => Complex.ofReal (v i))))).re =
      (∑ i, u i * v i)^2 / 10 := by
  rw [bell_trace_mul]
  change (∑ i : Dim, ∑ j : Dim, (1 / 10 : ℂ) *
    ((proj (fun i => Complex.ofReal (u i))) ⊗ₖ
     (proj (fun i => Complex.ofReal (v i)))) (j,j) (i,i)).re = _
  have hten : (1 / 10 : ℂ) = Complex.ofReal (1 / 10 : ℝ) := by norm_num
  simp only [Matrix.kronecker_apply, proj, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, hten, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [pow_two, Finset.sum_mul_sum]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem branch_probability (r : InputCode) (a b : Dim) :
    strategy.prob (inputPair r).1 (inputPair r).2 (label a) (label b) =
      (numerator r.1 (neighbor r.1 r.2.1) a b : ℝ) /
        denominator r.1 (neighbor r.1 r.2.1) := by
  have hv₁ : vertices.symm (inputPair r).1 = (r.1, r.2.2) :=
    vertices.symm_apply_apply _
  have hv₂ : vertices.symm (inputPair r).2 = (neighbor r.1 r.2.1, r.2.2) :=
    vertices.symm_apply_apply _
  have hl (a : Dim) : labels.symm (label a) = a := labels.symm_apply_apply _
  simp only [QStrategy.prob, strategy, hv₁, hv₂, hl, basis, Matrix.of_apply, bell_contract,
    realEntry, div_mul_div_comm, ← Finset.sum_div, numerator, denominator, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hn : 0 ≤ intDot r.1 (neighbor r.1 r.2.1) a b ^ 2 := sq_nonneg _
  have hc : (((intDot r.1 (neighbor r.1 r.2.1) a b ^ 2).toNat : ℕ) : ℝ) =
      (intDot r.1 (neighbor r.1 r.2.1) a b ^ 2 : ℤ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hn)
  rw [hc]
  simp only [intDot, Int.cast_pow, Int.cast_sum, Int.cast_mul, div_pow, div_div]
  ring

private theorem denominator_pos (x y : Slot) : 0 < denominator x y := by
  have ha := ((by intro x; fin_cases x <;> decide +kernel : ∀ x : Slot, orthogonalAt alice x) x).1
  have hb := ((by intro x; fin_cases x <;> decide +kernel : ∀ x : Slot, orthogonalAt bob x) y).1
  unfold denominator
  positivity

private theorem floor_le_probability (r : InputCode) (a b : Dim) :
    (floorWeight r.1 (neighbor r.1 r.2.1) a b : ℝ) / precision ≤
      strategy.prob (inputPair r).1 (inputPair r).2 (label a) (label b) := by
  rw [branch_probability, div_le_div_iff₀ (by norm_num [precision])
    (by exact_mod_cast denominator_pos r.1 (neighbor r.1 r.2.1))]
  rw [mul_comm (numerator _ _ _ _ : ℝ)]
  exact_mod_cast Nat.div_mul_le_self (precision * numerator r.1 (neighbor r.1 r.2.1) a b)
    (denominator r.1 (neighbor r.1 r.2.1))

open scoped Classical

private theorem input_score (r : InputCode) :
    (∑ j : Fin 6,
      (floorWeight r.1 (neighbor r.1 r.2.1) (winningLabels r.2.1 j).1
        (winningLabels r.2.1 j).2 : ℝ) / precision) ≤
      ∑ A : Output 5 2, ∑ B : Output 5 2,
        if Wins (inputPair r).1 (inputPair r).2 A B then
          strategy.prob (inputPair r).1 (inputPair r).2 A B else 0 := by
  classical
  rw [← Fintype.sum_prod_type']
  change _ ≤ ∑ a : Output 5 2 × Output 5 2,
    if Wins (inputPair r).1 (inputPair r).2 a.1 a.2 then
      strategy.prob (inputPair r).1 (inputPair r).2 a.1 a.2 else 0
  simp only [Wins, relative_set]
  rw [← Finset.sum_filter]
  change _ ≤ ∑ a ∈ winningPairs r.2.1,
    strategy.prob (inputPair r).1 (inputPair r).2 a.1 a.2
  rw [winningPairs_eq, Finset.sum_map]
  exact Finset.sum_le_sum fun j _ => floor_le_probability r _ _

theorem result : (469735133247 / 10^12 : ℝ) < value strategy.prob := by
  classical
  have h : (∑ r : InputCode, ∑ j : Fin 6,
      (floorWeight r.1 (neighbor r.1 r.2.1) (winningLabels r.2.1 j).1
        (winningLabels r.2.1 j).2 : ℝ) / precision) ≤
      ∑ p ∈ Inputs 5 2, ∑ A : Output 5 2, ∑ B : Output 5 2,
        if Wins p.1 p.2 A B then strategy.prob p.1 p.2 A B else 0 := by
    rw [inputs_eq, Finset.sum_map]
    exact Finset.sum_le_sum fun r _ => input_score r
  have hleft : (∑ r : InputCode, ∑ j : Fin 6,
      (floorWeight r.1 (neighbor r.1 r.2.1) (winningLabels r.2.1 j).1
        (winningLabels r.2.1 j).2 : ℝ) / precision) =
      2 * ((∑ x : Slot, rowBound x : ℕ) : ℝ) / precision := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [rowBound, Nat.cast_sum, ← two_mul, ← Finset.sum_div, ← mul_div_assoc,
      ← Finset.mul_sum]
  rw [hleft] at h
  have hm : (80 * 469735133247 * 10000 : ℝ) < ((∑ x : Slot, rowBound x : ℕ) : ℝ) := by
    let rowTotals : Slot → ℕ :=
      ![23291731740476467, 23446770950923068, 23424203731418446, 23501859447042413, 23491166731695074, 23564754920416959, 23351585603878903, 23597206844644690, 23536149317659621, 23577331348594103, 23406211077191109, 23477680290289135, 23405315281913519, 23616633400596058, 23524021608797258, 23575484302702155]
    have rowBound_eq (x : Slot) : rowBound x = rowTotals x := by
      fin_cases x <;> decide +kernel
    have margin : 80 * 469735133247 * 10000 < ∑ x : Slot, rowBound x := by
      simp_rw [rowBound_eq]
      decide +kernel
    exact_mod_cast margin
  unfold value
  have hc : (Inputs 5 2).card = 160 := by rw [inputs_eq, Finset.card_map]; decide +kernel
  rw [hc]
  have hscaled : (469735133247 / 10^12 : ℝ) * 160 <
      2 * ((∑ x : Slot, rowBound x : ℕ) : ℝ) / precision := by
    norm_num [precision] at hm ⊢
    linarith
  exact (lt_div_iff₀ (by norm_num : 0 < (160 : ℝ))).2 (hscaled.trans_le h)


end D5.S3.Quantum.Entanglement.RendezvousFiveTwo
