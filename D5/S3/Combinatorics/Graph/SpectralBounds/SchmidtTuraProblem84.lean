/- GID: D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The order bound controls positive distance eigenvalues of every connected threshold graph. -/
/- proof_shape: content
   escape_witness: Graph inertia is transported to the concrete dual and bounded by separated cuts.
   admission_basis: open-problem-resolution
   Direct frozen dependencies: [] -/
import D5.S3.Combinatorics.Graph.SpectralBounds.ThresholdDualDeficit
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.OfFn

open Matrix QuadraticForm QuadraticMap
open scoped BigOperators

namespace ThresholdDistance

noncomputable def positiveCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card

private theorem quadratic_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    A.toQuadraticForm' x = x ⬝ᵥ (A *ᵥ x) := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', dotProduct_mulVec]

private theorem sigPos_eq_positiveCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    sigPos A.toQuadraticForm' = positiveCount hA := by
  classical
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℝ := star U
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { V.mulVecLin with
      invFun := U.mulVecLin
      left_inv := by
        intro x
        change U *ᵥ (V *ᵥ x) = x
        rw [mulVec_mulVec, hUV, one_mulVec]
      right_inv := by
        intro x
        change V *ᵥ (U *ᵥ x) = x
        rw [mulVec_mulVec, hVU, one_mulVec] }
  have he : QuadraticMap.Equivalent A.toQuadraticForm'
      (weightedSumSquares ℝ hA.eigenvalues) := by
    refine ⟨⟨e, ?_⟩⟩
    intro x
    change weightedSumSquares ℝ hA.eigenvalues (V *ᵥ x) = A.toQuadraticForm' x
    have htranspose : Uᵀ = V := by ext i j; simp [V, Matrix.star_eq_conjTranspose]
    have hA' : A = U * diagonal hA.eigenvalues * V := by
      conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rfl
    rw [quadratic_apply]
    conv_rhs => rw [hA']
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, htranspose]
    simp only [weightedSumSquares_apply, smul_eq_mul, dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [sigPos_of_equiv_weightedSumSquares he, Set.ncard_eq_toFinset_card]
  congr 1
  ext i
  simp

private noncomputable def formSum {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (q : QuadraticForm ℝ X) (r : QuadraticForm ℝ Y) :
    QuadraticForm ℝ (X × Y) :=
  q.comp (LinearMap.fst ℝ X Y) + r.comp (LinearMap.snd ℝ X Y)

private theorem formSum_apply {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (q : QuadraticForm ℝ X) (r : QuadraticForm ℝ Y)
    (p : X × Y) : formSum q r p = q p.1 + r p.2 := rfl

private theorem sigPos_formSum {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (q : QuadraticForm ℝ X) (r : QuadraticForm ℝ Y) :
    sigPos (formSum q r) = sigPos q + sigPos r := by
  classical
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨w, ⟨e⟩⟩ := q.equivalent_weightedSumSquares
  obtain ⟨v, ⟨f⟩⟩ := r.equivalent_weightedSumSquares
  let s := LinearEquiv.sumArrowLequivProdArrow
    (Fin (Module.finrank ℝ X)) (Fin (Module.finrank ℝ Y)) ℝ ℝ
  have h : QuadraticMap.Equivalent (formSum q r)
      (weightedSumSquares ℝ (Sum.elim w v)) := by
    refine ⟨⟨(e.toLinearEquiv.prodCongr f.toLinearEquiv).trans s.symm, ?_⟩⟩
    intro x
    change (weightedSumSquares ℝ (Sum.elim w v)) (s.symm (e x.1, f x.2)) = _
    calc
      _ = (weightedSumSquares ℝ w) (e x.1) + (weightedSumSquares ℝ v) (f x.2) := by
        simp only [weightedSumSquares_apply, Fintype.sum_sum_type, s, Sum.elim_inl, Sum.elim_inr,
          LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr]
      _ = _ := congrArg₂ (· + ·) (e.map_app' x.1) (f.map_app' x.2)
  rw [sigPos_of_equiv_weightedSumSquares h, sigPos_of_equiv_weightedSumSquares ⟨e⟩,
    sigPos_of_equiv_weightedSumSquares ⟨f⟩]
  have hc {α : Type} [Fintype α] (u : α → ℝ) :
      {i | 0 < u i}.ncard = (Finset.univ.filter fun i => 0 < u i).card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext i
    simp
  rw [hc (Sum.elim w v), hc w, hc v]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  rfl

private def shearLeft {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (s : Y →ₗ[ℝ] X) : (X × Y) ≃ₗ[ℝ] (X × Y) where
  toFun z := (z.1 - s z.2, z.2)
  invFun z := (z.1 + s z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by ext <;> simp [sub_eq_add_neg, add_add_add_comm] ; ac_rfl
  map_smul' a x := by ext <;> simp [smul_sub]

private def shearRight {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (t : X →ₗ[ℝ] Y) : (X × Y) ≃ₗ[ℝ] (X × Y) where
  toFun z := (z.1, z.2 - t z.1)
  invFun z := (z.1, z.2 + t z.1)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by ext <;> simp [sub_eq_add_neg, add_add_add_comm] ; ac_rfl
  map_smul' a x := by ext <;> simp [smul_sub]

private theorem weighted_sub_sub {ι : Type*} [Fintype ι]
    (a x y : ι → ℝ) :
    weightedSumSquares ℝ a (x - y) - weightedSumSquares ℝ a y =
    weightedSumSquares ℝ a x - 2 * ∑ i, a i * x i * y i := by
  simp only [weightedSumSquares_apply, smul_eq_mul, Pi.sub_apply]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Equality of the positive indices obtained by completing the two sets of squares
in a quadratic form with two blocks. -/
private theorem schur_signature {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ)
    (s : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (t : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))
    (adj : ∀ x y, (∑ i, a i * x i * s y i) = ∑ j, b j * y j * t x j) :
    sigPos (-weightedSumSquares ℝ a) +
        sigPos ((weightedSumSquares ℝ a).comp s - weightedSumSquares ℝ b) =
      sigPos ((weightedSumSquares ℝ b).comp t - weightedSumSquares ℝ a) +
        sigPos (-weightedSumSquares ℝ b) := by
  let q := weightedSumSquares ℝ a
  let r := weightedSumSquares ℝ b
  let L := formSum (-q) (q.comp s - r)
  let R := formSum (r.comp t - q) (-r)
  have he : Equivalent L R := by
    refine ⟨⟨(shearLeft s).symm.trans (shearRight t), ?_⟩⟩
    intro z
    change R (shearRight t ((shearLeft s).symm z)) = L z
    let y := (shearLeft s).symm z
    have hz : z = shearLeft s y := ((shearLeft s).apply_symm_apply z).symm
    change R (shearRight t y) = L z
    rw [hz]
    change (r (t y.1) - q y.1) + -r (y.2 - t y.1) =
      -q (y.1 - s y.2) + (q (s y.2) - r y.2)
    have hleft := weighted_sub_sub a y.1 (s y.2)
    have hright := weighted_sub_sub b y.2 (t y.1)
    rw [← adj] at hright
    change q (y.1 - s y.2) - q (s y.2) = _ at hleft
    change r (y.2 - t y.1) - r (t y.1) = _ at hright
    linarith only [hleft, hright]
  simpa only [L, R, sigPos_formSum] using he.sigPos_eq

variable {V : Type*}

def IsThreshold (G : SimpleGraph V) : Prop :=
  Subsingleton V ∨ ∃ h : ℕ, ∃ cell : V → Fin (2 * (h + 1)),
    Function.Surjective cell ∧
    ∀ u v, G.Adj u v ↔ u ≠ v ∧ (max (cell u) (cell v)).val % 2 = 1

noncomputable def graphDistance (G : SimpleGraph V) : Matrix V V ℝ :=
  fun u v => G.dist u v

theorem graphDistance_hermitian (G : SimpleGraph V) : (graphDistance G).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, graphDistance]; exact congrArg (fun n : ℕ => (n : ℝ)) SimpleGraph.dist_comm

private def cellCost {n : ℕ} (i : Fin n) : ℝ := if i.val % 2 = 1 then 1 else 2

private theorem graphDistance_eq [DecidableEq V] {G : SimpleGraph V} {h : ℕ} {cell : V → Fin (2 * (h + 1))}
    (surj : Function.Surjective cell)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (max (cell u) (cell v)).val % 2 = 1)
    (u v : V) :
    graphDistance G u v = if u = v then 0 else cellCost (max (cell u) (cell v)) := by
  classical
  by_cases he : u = v
  · subst v
    simp [graphDistance]
  simp only [he, ite_false, graphDistance, cellCost]
  by_cases ho : (max (cell u) (cell v)).val % 2 = 1
  · have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr ((adj u v).mpr ⟨he, ho⟩)
    rw [h1, ite_eq_left ho]; norm_num
  · let last : Fin (2 * (h + 1)) := ⟨2 * (h + 1) - 1, by omega⟩
    obtain ⟨w, hw⟩ := surj last
    have hmax (i : Fin (2 * (h + 1))) : max i last = last := by
      apply max_eq_right
      change i.val ≤ 2 * (h + 1) - 1
      omega
    have hl : last.val % 2 = 1 := by dsimp [last]; omega
    have hu : u ≠ w := by
      intro e
      subst u
      apply ho
      rw [hw, max_comm, hmax]
      exact hl
    have hv : v ≠ w := by
      intro e
      subst v
      apply ho
      rwa [hw, hmax]
    have huw : G.Adj u w := (adj u w).mpr ⟨hu, by rw [hw, hmax, hl]⟩
    have hvw : G.Adj v w := (adj v w).mpr ⟨hv, by rw [hw, hmax, hl]⟩
    have hh := SimpleGraph.edist_eq_two_iff.mpr
      ⟨he, fun hc => ho ((adj u v).mp hc).2, ⟨w, huw, hvw⟩⟩
    have h2 : G.dist u v = 2 := by simp [SimpleGraph.dist, hh]
    rw [h2, ite_eq_right ho]; norm_num

private theorem subsingleton_positiveCount {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V]
    (G : SimpleGraph V) : positiveCount (graphDistance_hermitian G) = 0 := by
  rw [← sigPos_eq_positiveCount]
  have h : graphDistance G = 0 := by
    ext u v
    rw [Subsingleton.elim v u]
    simp [graphDistance]
  rw [h]
  have hz : (0 : Matrix V V ℝ).toQuadraticForm' =
      QuadraticMap.weightedSumSquares ℝ (fun _ : V => (0 : ℝ)) := by
    ext x
    simp [quadratic_apply, QuadraticMap.weightedSumSquares_apply]
  rw [hz, QuadraticForm.sigPos_weightedSumSquares]
  simp

private def cost (n i : ℕ) : ℝ := if i < n then if i % 2 = 1 then 1 else 2 else 0

private def sigma {n : ℕ} (i : Fin n) : ℝ := cost n i.val - cost n (i.val + 1)

private theorem cost_cell {n : ℕ} (i : Fin n) : cost n i.val = cellCost i := by
  simp [cost, cellCost, i.isLt]

private theorem sigma_sum {n : ℕ} (k : Fin n) :
    (∑ i : Fin n, if k ≤ i then sigma i else 0) = cellCost k := by
  have h1 : (∑ i : Fin n, if k ≤ i then sigma i else 0) =
      ∑ j ∈ Finset.Ico k.val n, (cost n j - cost n (j + 1)) := by
    change (∑ i : Fin n, if k.val ≤ i.val then cost n i.val - cost n (i.val + 1) else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => if k.val ≤ j then cost n j - cost n (j + 1) else 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [and_comm]
  have ht (m : ℕ) : (∑ j ∈ Finset.range m, (cost n j - cost n (j + 1))) =
      cost n 0 - cost n m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h1, Finset.sum_Ico_eq_sub _ k.isLt.le, ht, ht, ← cost_cell]
  have hz : cost n n = 0 := by simp [cost]
  rw [hz]
  ring

private def incidence {V : Type*} {n : ℕ} (cell : V → Fin n) : Matrix (Fin n) V ℝ :=
  fun i v => if cell v ≤ i then 1 else 0

private theorem dist_matrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h : ℕ} {cell : V → Fin (2 * (h + 1))}
    (surj : Function.Surjective cell)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (max (cell u) (cell v)).val % 2 = 1) :
    graphDistance G =
      (incidence cell)ᵀ * diagonal sigma * incidence cell - diagonal (cellCost ∘ cell) := by
  classical
  ext u v
  rw [graphDistance_eq surj adj]
  have hm (i : Fin (2 * (h + 1))) :
      (if cell u ≤ i then 1 else (0 : ℝ)) * sigma i * (if cell v ≤ i then 1 else 0) =
        if max (cell u) (cell v) ≤ i then sigma i else 0 := by
    by_cases hu : cell u ≤ i <;> by_cases hv : cell v ≤ i <;> simp [hu, hv]
  rw [Matrix.sub_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_apply,
    Matrix.transpose_apply, incidence, Function.comp_apply]
  simp_rw [hm]
  rw [sigma_sum]
  by_cases he : u = v
  · subst v
    simp
  · simp [he]

private theorem q_diag {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → ℝ) (x : V → ℝ) :
    x ⬝ᵥ ((diagonal a) *ᵥ x) = weightedSumSquares ℝ a x := by
  simp only [weightedSumSquares_apply, smul_eq_mul, dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem q_congr_mul {V W : Type*} [Fintype V] [Fintype W]
    (A : Matrix W W ℝ) (B : Matrix W V ℝ) (x : V → ℝ) :
    x ⬝ᵥ ((Bᵀ * A * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  rw [dotProduct_comm]

private theorem graph_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h : ℕ} {cell : V → Fin (2 * (h + 1))}
    (surj : Function.Surjective cell)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (max (cell u) (cell v)).val % 2 = 1) :
    (graphDistance G).toQuadraticForm' =
      (weightedSumSquares ℝ sigma).comp (incidence cell).mulVecLin -
        weightedSumSquares ℝ (cellCost ∘ cell) := by
  ext x
  rw [quadratic_apply, dist_matrix surj adj, Matrix.sub_mulVec, dotProduct_sub,
    q_congr_mul, q_diag, q_diag]
  rfl

private theorem sigma_formula {h : ℕ} (i : Fin (2 * (h + 1))) :
    sigma i = if i.val % 2 = 1 ∧ i.val + 1 < 2 * (h + 1) then -1 else 1 := by
  unfold sigma cost
  simp only [i.isLt, ite_true]
  by_cases ht : i.val + 1 < 2 * (h + 1)
  · rw [ite_eq_left ht]
    by_cases ho : i.val % 2 = 1
    · have he : ¬ (i.val + 1) % 2 = 1 := by omega
      norm_num [ho, he, ht]
    · have he : (i.val + 1) % 2 = 1 := by omega
      norm_num [ho, he]
  · have ho : i.val % 2 = 1 := by omega
    simp [ht, ho]

private theorem sigma_sq {h : ℕ} (i : Fin (2 * (h + 1))) : sigma i ^ 2 = 1 := by
  rw [sigma_formula]
  split <;> norm_num

private theorem sigma_sigPos (h : ℕ) :
    sigPos (-weightedSumSquares ℝ (sigma (n := 2 * (h + 1)))) = h := by
  classical
  rw [show -weightedSumSquares ℝ (sigma (n := 2 * (h + 1))) =
      weightedSumSquares ℝ (fun i : Fin (2 * (h + 1)) => -sigma i) by
    ext x
    simp [weightedSumSquares_apply]]
  rw [sigPos_weightedSumSquares, ← Set.fintypeCard_eq_ncard]
  let e : {i : Fin (2 * (h + 1)) // 0 < -sigma i} ≃ Fin h :=
    { toFun := fun i => ⟨i.val.val / 2, by
        have hh := i.property
        rw [sigma_formula] at hh
        split at hh <;> rename_i H
        · omega
        · norm_num at hh⟩
      invFun := fun j => ⟨⟨2 * j.val + 1, by omega⟩, by
        rw [sigma_formula]
        have H : (2 * j.val + 1) % 2 = 1 ∧ 2 * j.val + 1 + 1 < 2 * (h + 1) := by omega
        norm_num [H]⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply Fin.ext
        have hh := i.property
        rw [sigma_formula] at hh
        split at hh <;> rename_i H
        · change 2 * (i.val.val / 2) + 1 = i.val.val
          omega
        · norm_num at hh
      right_inv := by intro j; apply Fin.ext; change (2 * j.val + 1) / 2 = j.val; omega }
  exact (Fintype.card_congr e).trans (Fintype.card_fin h)

private theorem cellCost_ne {n : ℕ} (i : Fin n) : cellCost i ≠ 0 := by
  unfold cellCost
  split <;> norm_num

private noncomputable def schurMap {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (cell : V → Fin n) :
    (Fin n → ℝ) →ₗ[ℝ] V → ℝ :=
  (diagonal (fun v => (cellCost (cell v))⁻¹) * (incidence cell)ᵀ *
    diagonal sigma).mulVecLin

private noncomputable def cellSchur {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (cell : V → Fin n) : QuadraticForm ℝ (Fin n → ℝ) :=
  (weightedSumSquares ℝ (cellCost ∘ cell)).comp (schurMap cell) - weightedSumSquares ℝ sigma

private theorem graph_schur_positiveCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h : ℕ} {cell : V → Fin (2 * (h + 1))}
    (surj : Function.Surjective cell)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (max (cell u) (cell v)).val % 2 = 1) :
    h + positiveCount (graphDistance_hermitian G) = sigPos (cellSchur cell) := by
  have hadj (x : Fin (2 * (h + 1)) → ℝ) (y : V → ℝ) :
      (∑ i, sigma i * x i * (incidence cell).mulVecLin y i) =
      ∑ v, (cellCost ∘ cell) v * y v * schurMap cell x v := by
    have hl : (∑ i, sigma i * x i * (incidence cell).mulVecLin y i) =
        (diagonal sigma *ᵥ x) ⬝ᵥ (incidence cell *ᵥ y) := by
      simp [dotProduct, mulVec_diagonal]
    rw [hl, ← dotProduct_transpose_mulVec]
    unfold dotProduct schurMap
    simp only [Matrix.mulVecLin_apply, ← mulVec_mulVec, mulVec_diagonal, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro v _
    field_simp [cellCost_ne]
  have hz : sigPos (-weightedSumSquares ℝ (cellCost ∘ cell)) = 0 := by
    rw [show -weightedSumSquares ℝ (cellCost ∘ cell) =
        weightedSumSquares ℝ (fun v => -cellCost (cell v)) by
      ext x; simp [weightedSumSquares_apply, Function.comp_apply]]
    rw [sigPos_weightedSumSquares]
    have hs : {v | 0 < -cellCost (cell v)} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      unfold cellCost
      split <;> norm_num
    rw [hs, Set.ncard_empty]
  have hh := schur_signature sigma (cellCost ∘ cell)
    (incidence cell).mulVecLin (schurMap cell) hadj
  rw [sigma_sigPos, ← graph_quadratic surj adj, sigPos_eq_positiveCount
    (graphDistance_hermitian G), hz, add_zero] at hh
  exact hh

private def difference (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = j then 1 else 0) - if i.val + 1 = j.val then 1 else 0

private theorem difference_trans_mulVec {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    ((difference n)ᵀ *ᵥ x) j =
      x j - if hj : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0 := by
  classical
  have h1 : (∑ i : Fin n, (if i = j then (1 : ℝ) else 0) * x i) = x j := by
    simp [ite_mul]
  have h2 : (∑ i : Fin n, (if i.val + 1 = j.val then (1 : ℝ) else 0) * x i) =
      if hj : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0 := by
    by_cases hj : 0 < j.val
    · rw [dite_eq_left hj]
      let p : Fin n := ⟨j.val - 1, by omega⟩
      have he (i : Fin n) : i.val + 1 = j.val ↔ i = p := by
        rw [Fin.ext_iff]
        dsimp [p]
        omega
      simp [he, ite_mul, p]
    · rw [dite_eq_right hj]
      have he (i : Fin n) : ¬ i.val + 1 = j.val := by omega
      simp [he]
  simp only [mulVec, dotProduct, transpose_apply, difference, sub_mul, Finset.sum_sub_distrib]
  rw [h1, h2]

private theorem difference_mulVec {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (difference n *ᵥ x) i =
      x i - if hi : i.val + 1 < n then x ⟨i.val + 1, hi⟩ else 0 := by
  classical
  have h1 : (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * x j) = x i := by
    simp [ite_mul]
  have h2 : (∑ j : Fin n, (if i.val + 1 = j.val then (1 : ℝ) else 0) * x j) =
      if hi : i.val + 1 < n then x ⟨i.val + 1, hi⟩ else 0 := by
    by_cases hi : i.val + 1 < n
    · rw [dite_eq_left hi]
      let s : Fin n := ⟨i.val + 1, hi⟩
      have he (j : Fin n) : i.val + 1 = j.val ↔ s = j := by rw [Fin.ext_iff]
      simp [he, ite_mul, s]
    · rw [dite_eq_right hi]
      have he (j : Fin n) : ¬ i.val + 1 = j.val := by omega
      simp [he]
  simp only [mulVec, dotProduct, difference, sub_mul, Finset.sum_sub_distrib]
  rw [h1, h2]

private theorem difference_injective (n : ℕ) : Function.Injective (difference n).mulVecLin := by
  apply (injective_iff_map_eq_zero (difference n).mulVecLin.toAddMonoidHom).mpr
  intro x hx
  funext i
  have hz : ∀ k (j : Fin n), n - j.val = k → x j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      have hv : (difference n *ᵥ x) j = 0 := congrFun hx j
      rw [difference_mulVec] at hv
      by_cases hn : j.val + 1 < n
      · rw [dite_eq_left hn] at hv
        have hs : x ⟨j.val + 1, hn⟩ = 0 := ih (n - (j.val + 1)) (by omega) _ rfl
        rwa [hs, sub_zero] at hv
      · rwa [dite_eq_right hn, sub_zero] at hv
  exact hz _ i rfl

private def membershipMatrix {V : Type*} {n : ℕ} (cell : V → Fin n) : Matrix (Fin n) V ℝ :=
  fun i v => if cell v = i then 1 else 0

private theorem difference_incidence {V : Type*} {n : ℕ} (cell : V → Fin n) :
    (difference n)ᵀ * incidence cell = membershipMatrix cell := by
  ext i v
  change ((difference n)ᵀ *ᵥ (fun j => incidence cell j v)) i = membershipMatrix cell i v
  rw [difference_trans_mulVec]
  by_cases h : 0 < i.val
  · rw [dite_eq_left h]
    change (if (cell v).val ≤ i.val then (1 : ℝ) else 0) -
      (if (cell v).val ≤ i.val - 1 then 1 else 0) = if cell v = i then 1 else 0
    by_cases he : cell v = i
    · subst i
      have hh : ¬ (cell v).val ≤ (cell v).val - 1 := by omega
      simp [hh]
    · have hn : (cell v).val ≠ i.val := fun hh => he (Fin.ext hh)
      by_cases hv : (cell v).val ≤ i.val
      · simp [hv, show (cell v).val ≤ i.val - 1 by omega, he]
      · simp [hv, show ¬ (cell v).val ≤ i.val - 1 by omega, he]
  · rw [dite_eq_right h]
    have he : cell v ≤ i ↔ cell v = i := by
      change (cell v).val ≤ i.val ↔ cell v = i
      rw [Fin.ext_iff]
      omega
    simp [incidence, membershipMatrix, he]

private def cellSize {V : Type*} [Fintype V] {n : ℕ} (cell : V → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun v => cell v = i)).card

private noncomputable def signedDual {V : Type*} [Fintype V] {n : ℕ} (cell : V → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => (cellSize cell i : ℝ) / cellCost i) -
    (difference n)ᵀ * diagonal sigma * difference n

private theorem sigma_inv {h : ℕ} :
    diagonal (sigma (n := 2 * (h + 1))) * diagonal sigma = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  simpa only [pow_two] using sigma_sq i

private theorem membership_apply {V : Type*} {n : ℕ} (cell : V → Fin n)
    (x : Fin n → ℝ) (v : V) : ((membershipMatrix cell)ᵀ *ᵥ x) v = x (cell v) := by
  classical
  simp [mulVec, dotProduct, transpose_apply, membershipMatrix, ite_mul]

private theorem sum_cells {V : Type*} [Fintype V] {n : ℕ}
    (cell : V → Fin n) (f : Fin n → ℝ) :
    (∑ v, f (cell v)) = ∑ i, (cellSize cell i : ℝ) * f i := by
  classical
  have he := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin n)))
    (g := cell) (fun _ _ => Finset.mem_univ _) (fun v => f (cell v))
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  unfold cellSize
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro v hv
  rw [(Finset.mem_filter.mp hv).2]

private theorem cellSchur_equiv_signedDual {V : Type*} [Fintype V] [DecidableEq V] {h : ℕ}
    (cell : V → Fin (2 * (h + 1))) :
    Equivalent (signedDual cell).toQuadraticForm' (cellSchur cell) := by
  let n := 2 * (h + 1)
  let T : Matrix (Fin n) (Fin n) ℝ := diagonal sigma * difference n
  have hdiag : Function.Injective (diagonal (sigma (n := n))).mulVec := by
    intro x y he
    have he' := congrArg (fun w => diagonal sigma *ᵥ w) he
    simpa only [mulVec_mulVec, sigma_inv (h := h), one_mulVec] using he'
  have hT : Function.Injective T.mulVecLin := by
    intro x y he
    apply difference_injective n
    apply hdiag
    simpa only [Matrix.mulVecLin_apply, T, mulVec_mulVec] using he
  let e := LinearEquiv.ofInjectiveEndo T.mulVecLin hT
  refine ⟨⟨e, ?_⟩⟩
  intro x
  change cellSchur cell (T *ᵥ x) = (signedDual cell).toQuadraticForm' x
  have hM : (incidence cell)ᵀ * difference n = (membershipMatrix cell)ᵀ := by
    have hh := congrArg Matrix.transpose (difference_incidence cell)
    simpa only [transpose_mul, transpose_transpose] using hh
  have ht (v : V) :
      schurMap cell (T *ᵥ x) v = (cellCost (cell v))⁻¹ * x (cell v) := by
    unfold schurMap
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec, T]
    rw [show diagonal (fun v : V => (cellCost (cell v))⁻¹) * (incidence cell)ᵀ *
            diagonal sigma * (diagonal sigma * difference n) =
        diagonal (fun v : V => (cellCost (cell v))⁻¹) * (membershipMatrix cell)ᵀ by
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (_ * _) (diagonal sigma) (diagonal sigma),
        sigma_inv, Matrix.mul_one, Matrix.mul_assoc, hM]]
    rw [← mulVec_mulVec, mulVec_diagonal, membership_apply]
  have hfirst :
      weightedSumSquares ℝ (cellCost ∘ cell) (schurMap cell (T *ᵥ x)) =
        weightedSumSquares ℝ (fun i => (cellSize cell i : ℝ) / cellCost i) x := by
    simp only [weightedSumSquares_apply, smul_eq_mul, Function.comp_apply, ht]
    calc
      _ = ∑ v, (x (cell v) * x (cell v)) / cellCost (cell v) := by
        apply Finset.sum_congr rfl
        intro v _
        have hne : cellCost (cell v) ≠ 0 := by unfold cellCost; split <;> norm_num
        field_simp
      _ = _ := by
        rw [sum_cells cell (fun i => (x i * x i) / cellCost i)]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hsecond :
      weightedSumSquares ℝ sigma (T *ᵥ x) =
        weightedSumSquares ℝ sigma (difference n *ᵥ x) := by
    simp only [weightedSumSquares_apply, smul_eq_mul, T, ← mulVec_mulVec, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    have hsq := sigma_sq i
    linear_combination (sigma i * (difference n *ᵥ x) i ^ 2) * hsq
  change weightedSumSquares ℝ (cellCost ∘ cell) (schurMap cell (T *ᵥ x)) -
    weightedSumSquares ℝ sigma (T *ᵥ x) = (signedDual cell).toQuadraticForm' x
  rw [hfirst, hsecond, quadratic_apply, signedDual, sub_mulVec, dotProduct_sub,
    q_diag, q_congr_mul, q_diag]

private theorem graph_signedDual_positiveCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h : ℕ} {cell : V → Fin (2 * (h + 1))}
    (surj : Function.Surjective cell)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (max (cell u) (cell v)).val % 2 = 1) :
    h + positiveCount (graphDistance_hermitian G) =
      sigPos (signedDual cell).toQuadraticForm' := by
  rw [(cellSchur_equiv_signedDual cell).sigPos_eq]
  exact graph_schur_positiveCount surj adj

private def discount {n : ℕ} (i : Fin n) : ℤ := if i.val = 0 ∨ i.val + 1 = n then 2 else 0

private def dualDiagonal {V : Type*} [Fintype V] {n : ℕ} (cell : V → Fin n) (i : Fin n) : ℤ :=
  (cellSize cell i : ℤ) - discount i

private noncomputable def scale {n : ℕ} (i : Fin n) : ℝ :=
  (if i.val % 4 < 2 then 1 else -1) * (if i.val % 2 = 1 then 1 else Real.sqrt 2)

private theorem scale_sq {n : ℕ} (i : Fin n) : scale i ^ 2 = cellCost i := by
  unfold scale cellCost
  split <;> split <;> norm_num [Real.sq_sqrt]

private theorem scale_adj {h : ℕ} (i j : Fin (2 * (h + 1))) (hij : i.val + 1 = j.val) :
    scale i * sigma i * scale j = Real.sqrt 2 := by
  unfold scale
  rw [sigma_formula]
  have ht : i.val + 1 < 2 * (h + 1) := by omega
  have cases : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
  rcases cases with ha | ha | ha | ha
  · have hb : j.val % 4 = 1 := by omega
    have hc : ¬i.val % 2 = 1 := by omega
    have hd : j.val % 2 = 1 := by omega
    simp [ha, hb, hc, hd]
  · have hb : j.val % 4 = 2 := by omega
    have hc : i.val % 2 = 1 := by omega
    have hd : ¬j.val % 2 = 1 := by omega
    simp [ha, hb, hc, hd, ht]
  · have hb : j.val % 4 = 3 := by omega
    have hc : ¬i.val % 2 = 1 := by omega
    have hd : j.val % 2 = 1 := by omega
    simp [ha, hb, hc, hd]
  · have hb : j.val % 4 = 0 := by omega
    have hc : i.val % 2 = 1 := by omega
    have hd : ¬j.val % 2 = 1 := by omega
    simp [ha, hb, hc, hd, ht]

private theorem discount_sigma {h : ℕ} (i : Fin (2 * (h + 1))) :
    cellCost i * (sigma i +
      if _hi : 0 < i.val then sigma (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩ : Fin (2 * (h + 1))) else 0) = (discount i : ℝ) := by
  unfold discount cellCost
  by_cases hz : i.val = 0
  · have ht : i.val + 1 < 2 * (h + 1) := by omega
    rw [sigma_formula]
    simp [hz]
  · have hp : 0 < i.val := by omega
    rw [dite_eq_left hp, sigma_formula, sigma_formula]
    have ht : i.val - 1 + 1 < 2 * (h + 1) := by omega
    have hs : i.val - 1 < 2 * (h + 1) := by omega
    by_cases he : i.val + 1 = 2 * (h + 1)
    · have ho : i.val % 2 = 1 := by omega
      have hn : ¬ (i.val - 1) % 2 = 1 := by omega
      norm_num [hz, he, ho, hn]
    · have hn : i.val + 1 < 2 * (h + 1) := by omega
      by_cases ho : i.val % 2 = 1
      · have hh : ¬ (i.val - 1) % 2 = 1 := by omega
        norm_num [hz, he, ho, hh, hn, ht]
      · have hh : (i.val - 1) % 2 = 1 := by omega
        norm_num [hz, he, ho, hh, hn, ht]

private theorem difference_kernel {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    ((difference n)ᵀ * diagonal a * difference n) i j =
      a i * difference n i j -
        if hi : 0 < i.val then a ⟨i.val - 1, by omega⟩ * difference n ⟨i.val - 1, by omega⟩ j
        else 0 := by
  rw [Matrix.mul_assoc]
  change ((difference n)ᵀ *ᵥ fun k => (diagonal a * difference n) k j) i = _
  rw [difference_trans_mulVec]
  simp only [Matrix.diagonal_mul]

private theorem difference_kernel_diag {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    ((difference n)ᵀ * diagonal a * difference n) i i =
      a i + if hi : 0 < i.val then a ⟨i.val - 1, by omega⟩ else 0 := by
  rw [difference_kernel]
  by_cases hi : 0 < i.val
  · let p : Fin n := ⟨i.val - 1, by omega⟩
    have hp : p ≠ i := by
      intro h
      have := congrArg Fin.val h
      dsimp [p] at this
      omega
    have hm : p.val + 1 = i.val := by dsimp [p]; omega
    rw [dite_eq_left hi, dite_eq_left hi]
    change a i * difference n i i - a p * difference n p i = a i + a p
    simp [difference, hp, hm]
  · simp [hi, difference]

private theorem difference_kernel_off {n : ℕ} (a : Fin n → ℝ) (i j : Fin n)
    (hne : i ≠ j) :
    ((difference n)ᵀ * diagonal a * difference n) i j =
      if i.val + 1 = j.val then -a i else if j.val + 1 = i.val then -a j else 0 := by
  rw [difference_kernel]
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  by_cases hi : 0 < i.val
  · rw [dite_eq_left hi]
    let p : Fin n := ⟨i.val - 1, by omega⟩
    have hn : ¬p.val + 1 = j.val := by dsimp [p]; omega
    have hp : p = j ↔ j.val + 1 = i.val := by
      rw [Fin.ext_iff]
      dsimp [p]
      omega
    change a i * difference n i j - a p * difference n p j = _
    by_cases hh : j.val + 1 = i.val
    · have he := hp.mpr hh
      subst j
      simp [difference, hne, hv, hh, show ¬i.val + 1 = p.val by dsimp [p]; omega]
    · by_cases hs : i.val + 1 = j.val
      all_goals simp [difference, hne, hn, hs, hh, mt hp.mp hh]
  · rw [dite_eq_right hi]
    by_cases hh : i.val + 1 = j.val
    all_goals simp [difference, hne, hh, show ¬j.val + 1 = i.val by omega]

private noncomputable def normalizedDual {V : Type*} [Fintype V] {n : ℕ} (cell : V → Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then (dualDiagonal cell i : ℝ)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then Real.sqrt 2 else 0

private theorem normalize_signedDual {V : Type*} [Fintype V] {h : ℕ}
    (cell : V → Fin (2 * (h + 1))) :
    normalizedDual cell = diagonal scale * signedDual cell * diagonal scale := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, signedDual, Matrix.sub_apply]
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, difference_kernel_diag]
    have hs := scale_sq i
    have hd := discount_sigma i
    have hne : cellCost i ≠ 0 := by unfold cellCost; split <;> norm_num
    simp only [normalizedDual, ite_true, dualDiagonal, Int.cast_sub, Int.cast_natCast]
    let z := sigma i +
      if _hi : 0 < i.val then sigma (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩ :
        Fin (2 * (h + 1))) else 0
    change cellCost i * z = _ at hd
    change (cellSize cell i : ℝ) - (discount i : ℝ) =
      scale i * ((cellSize cell i : ℝ) / cellCost i - z) * scale i
    calc
      _ = cellCost i * ((cellSize cell i : ℝ) / cellCost i - z) := by
        rw [mul_sub, mul_div_cancel₀ _ hne, hd]
      _ = _ := by rw [← hs]; ring

  · rw [Matrix.diagonal_apply_ne _ he, difference_kernel_off _ _ _ he]
    by_cases hij : i.val + 1 = j.val
    · simp [normalizedDual, he, hij, scale_adj i j hij]
    · by_cases hji : j.val + 1 = i.val
      · simp [normalizedDual, he, hij, hji]
        rw [show scale i * sigma j * scale j = scale j * sigma j * scale i by ring,
          scale_adj j i hji]
      · simp [normalizedDual, he, hij, hji]

private theorem normalizedDual_equiv {V : Type*} [Fintype V] {h : ℕ}
    (cell : V → Fin (2 * (h + 1))) :
    Equivalent (normalizedDual cell).toQuadraticForm' (signedDual cell).toQuadraticForm' := by
  have hinj : Function.Injective (diagonal (scale (n := 2 * (h + 1)))).mulVecLin := by
    intro x y hxy
    funext i
    have h := congrFun hxy i
    simp only [Matrix.mulVecLin_apply, mulVec_diagonal] at h
    have hn : scale i ≠ 0 := by
      intro hz
      have hh := scale_sq i
      rw [hz, zero_pow (by decide)] at hh
      unfold cellCost at hh
      split at hh <;> norm_num at hh
    exact mul_left_cancel₀ hn h
  refine ⟨⟨LinearEquiv.ofInjectiveEndo _ hinj, ?_⟩⟩
  intro x
  change (signedDual cell).toQuadraticForm' (diagonal scale *ᵥ x) = _
  rw [quadratic_apply, quadratic_apply, normalize_signedDual]
  have ht : (diagonal (scale (n := 2 * (h + 1))))ᵀ = diagonal scale := by simp
  simpa only [ht] using (q_congr_mul (signedDual cell) (diagonal scale) x).symm

private def dualEntries {V : Type*} [Fintype V] {n : ℕ} (cell : V → Fin n) : List ℤ :=
  List.ofFn (dualDiagonal cell)

private theorem dualEntries_equiv {V : Type*} [Fintype V] {n : ℕ} (cell : V → Fin n) :
    Equivalent (tridiagonal (Real.sqrt 2) (dualEntries cell)).toQuadraticForm'
      (normalizedDual cell).toQuadraticForm' := by
  let e : Fin (dualEntries cell).length ≃ Fin n := finCongr List.length_ofFn
  have hmat (i j : Fin (dualEntries cell).length) :
      tridiagonal (Real.sqrt 2) (dualEntries cell) i j = normalizedDual cell (e i) (e j) := by
    have hget : (dualEntries cell).get i = dualDiagonal cell (e i) :=
      List.getElem_ofFn _
    have he (k : Fin (dualEntries cell).length) : (e k).val = k.val := rfl
    simp only [tridiagonal, normalizedDual, he, e.injective.eq_iff, hget]
  refine ⟨⟨LinearEquiv.funCongrLeft ℝ ℝ e.symm, ?_⟩⟩
  intro x
  change (normalizedDual cell).toQuadraticForm' (x ∘ e.symm) = _
  simp only [quadratic_apply, dotProduct, mulVec]
  symm
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  simp only [Function.comp_apply, e.symm_apply_apply]
  congr 1
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  simp [hmat]

private theorem cellSize_pos {V : Type*} [Fintype V] {n : ℕ}
    {cell : V → Fin n} (hc : Function.Surjective cell) (i : Fin n) : 0 < cellSize cell i := by
  obtain ⟨v, hv⟩ := hc i
  exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩

private theorem dualEntries_bound {V : Type*} [Fintype V] {n : ℕ}
    {cell : V → Fin n} (hc : Function.Surjective cell) :
    ∀ a ∈ dualEntries cell, -1 ≤ a := by
  rw [dualEntries, List.forall_mem_ofFn_iff]
  intro i
  have hp := cellSize_pos hc i
  unfold dualDiagonal discount
  split <;> omega

private theorem dualEntries_boundary {V : Type*} [Fintype V] {n : ℕ}
    {cell : V → Fin n} (hc : Function.Surjective cell) :
    RightBoundary (dualEntries cell).tail := by
  refine ⟨fun a ha => dualEntries_bound hc a (List.mem_of_mem_tail ha), ?_⟩
  intro pre a post hpost he
  have hl : pre.length + 1 < n := by
    have hs := congrArg List.length he
    simp only [dualEntries, List.length_tail, List.length_ofFn, List.length_append, List.length_cons] at hs
    have hp : 0 < post.length := List.length_pos_iff.mpr hpost
    omega
  have hlook : (dualEntries cell)[pre.length + 1]? = some a := by
    rw [← List.getElem?_tail, he, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have hh : pre.length + 1 < (dualEntries cell).length := by simpa [dualEntries] using hl
  have hv : (dualEntries cell)[pre.length + 1]'hh = a := by
    rw [List.getElem?_eq_getElem hh, Option.some.injEq] at hlook
    exact hlook
  have hf : a = dualDiagonal cell ⟨pre.length + 1, hl⟩ := hv.symm.trans (List.getElem_ofFn _)
  rw [hf, dualDiagonal, discount]
  have hh : ¬(pre.length + 1 = 0 ∨ (pre.length + 1) + 1 = n) := by
    have hs := congrArg List.length he
    simp only [dualEntries, List.length_tail, List.length_ofFn, List.length_append, List.length_cons] at hs
    have hp : 0 < post.length := List.length_pos_iff.mpr hpost
    omega
  have hp := cellSize_pos hc (⟨pre.length + 1, hl⟩ : Fin n)
  simp only [hh, ite_false, sub_zero]
  omega

private theorem deficit_eq (entries : List ℤ) : deficit entries = 3 * (entries.length : ℤ) - entries.sum := by
  induction entries with
  | nil => norm_num [deficit]
  | cons a xs ih => simp [deficit, ih]; ring

private theorem dualEntries_sum {V : Type*} [Fintype V] {h : ℕ}
    (cell : V → Fin (2 * (h + 1))) : (dualEntries cell).sum = (Fintype.card V : ℤ) - 4 := by
  have hc : ∑ i, cellSize cell i = Fintype.card V := by
    symm
    simpa only [Finset.card_univ, cellSize] using Finset.card_eq_sum_card_fiberwise
      (f := cell) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  let first : Fin (2 * (h + 1)) := ⟨0, by omega⟩
  let last : Fin (2 * (h + 1)) := ⟨2 * (h + 1) - 1, by omega⟩
  have hne : first ≠ last := by intro he; have hh := congrArg Fin.val he; dsimp [first, last] at hh; omega
  have hd (i : Fin (2 * (h + 1))) :
      discount i = (if i = first then 2 else 0) + (if i = last then 2 else 0) := by
    have hf : i.val = 0 ↔ i = first := by rw [Fin.ext_iff]
    have hl : i.val + 1 = 2 * (h + 1) ↔ i = last := by
      rw [Fin.ext_iff]
      dsimp [last]
      omega
    unfold discount
    simp only [hf, hl]
    by_cases h1 : i = first
    · subst i
      have hzero : (0 : Fin (2 * (h + 1))) ≠ last := hne
      simp [hzero, first]
    · by_cases h2 : i = last
      · subst i
        simp [Ne.symm hne, last]
      · simp [h1, h2]
  simp only [dualEntries, List.sum_ofFn, dualDiagonal, Finset.sum_sub_distrib, hd,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Nat.cast_sum, hc]
  norm_num

/-- The positive part of the paper's inertia reduction at zero, with both sides counting
eigenvalues with multiplicity. An (h+1)-level graph contributes the shift (h). -/
private theorem graph_dual_positiveCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h : ℕ} {cell : V → Fin (2 * (h + 1))}
    (surj : Function.Surjective cell)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (max (cell u) (cell v)).val % 2 = 1) :
    h + positiveCount (graphDistance_hermitian G) =
      positiveCount (tridiagonal_hermitian (Real.sqrt 2) (dualEntries cell)) := by
  rw [graph_signedDual_positiveCount surj adj, ← sigPos_eq_positiveCount,
    (dualEntries_equiv cell).sigPos_eq, (normalizedDual_equiv cell).sigPos_eq]

/-- Schmidt–Tura Problem 8.4. A finite connected threshold graph has at most
`(n + 4) / 6` strictly positive distance eigenvalues, counted with multiplicity. -/
theorem problem84 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ht : IsThreshold G) :
    positiveCount (graphDistance_hermitian G) ≤ (Fintype.card V + 4) / 6 := by
  rcases ht with hsub | ⟨h, cell, hs, ha⟩
  · let : Subsingleton V := hsub
    rw [subsingleton_positiveCount]
    exact Nat.zero_le _
  · have hid := graph_dual_positiveCount hs ha
    have hb := concrete_spectral_deficit (dualEntries cell) (dualEntries_bound hs)
      (dualEntries_boundary hs)
    change deficit (dualEntries cell) ≤ 6 * (((dualEntries cell).length -
      positiveCount (tridiagonal_hermitian (Real.sqrt 2) (dualEntries cell)) : ℕ) : ℤ) + 2 at hb
    have hle : positiveCount (tridiagonal_hermitian (Real.sqrt 2) (dualEntries cell)) ≤
        (dualEntries cell).length := by
      have he := Finset.card_le_univ
        (Finset.univ.filter fun i => 0 < (tridiagonal_hermitian (Real.sqrt 2) (dualEntries cell)).eigenvalues i)
      simpa only [Fintype.card_fin, positiveCount] using he
    rw [deficit_eq, dualEntries_sum] at hb
    have hlen : (dualEntries cell).length = 2 * (h + 1) := List.length_ofFn
    omega

end ThresholdDistance
