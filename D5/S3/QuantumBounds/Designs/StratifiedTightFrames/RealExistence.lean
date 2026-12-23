/- GID: D5/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/StratifiedTightFrames/RealExistence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Givens balancing and normalization construct real unit norm tight frames. -/

import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace Matrix

namespace D5.S3.QuantumBounds.Designs.StratifiedTightFrames

section RealRows

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def normalizedColumns (rows : A → EuclideanSpace ℝ B) (a : ℝ) :
    B → EuclideanSpace ℝ A :=
  fun j => WithLp.toLp 2 (fun i => (Real.sqrt a)⁻¹ * rows i j)

/-- Orthonormal rows with constant positive column energy give a real UNTF. -/
theorem isUNTF_normalizedColumns {rows : A → EuclideanSpace ℝ B}
    (hrows : Orthonormal ℝ rows) {a : ℝ} (ha : 0 < a)
    (hd : ∀ j, ∑ i, (rows i j) ^ 2 = a) :
    IsVectorUNTF (normalizedColumns rows a) := by
  have hscale : ((Real.sqrt a)⁻¹) ^ 2 = a⁻¹ := by
    rw [inv_pow, Real.sq_sqrt ha.le]
  refine ⟨?_, a⁻¹, inv_pos.mpr ha, fun z => ?_⟩
  · intro j
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i, ((Real.sqrt a)⁻¹ * rows i j) ^ 2) = 1 ^ 2
    simp_rw [mul_pow, hscale, ← Finset.mul_sum, hd]
    simp [ha.ne']
  · let y : EuclideanSpace ℝ B := ∑ i, z i • rows i
    have hin (j : B) : ⟪normalizedColumns rows a j, z⟫_ℝ = (Real.sqrt a)⁻¹ * y j := by
      rw [PiLp.inner_apply]
      simp only [normalizedColumns, y, RCLike.inner_apply, RCLike.conj_to_real,
        WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [hin, mul_pow, hscale, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    congr 1
    rw [← real_inner_self_eq_norm_sq y, ← real_inner_self_eq_norm_sq z]
    rw [hrows.inner_sum]
    simp only [RCLike.conj_to_real, PiLp.inner_apply, RCLike.inner_apply]

end RealRows

section Balancing

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

private def columnEnergy (rows : A → EuclideanSpace ℝ B) (i : B) : ℝ :=
  ∑ k, (rows k i) ^ 2

omit [DecidableEq B] in
private theorem sum_columnEnergy (rows : A → EuclideanSpace ℝ B)
    (hrows : Orthonormal ℝ rows) :
    ∑ i, columnEnergy rows i = (Fintype.card A : ℝ) := by
  simp only [columnEnergy]
  rw [Finset.sum_comm]
  simp_rw [← EuclideanSpace.real_norm_sq_eq, hrows.norm_eq_one, one_pow]
  simp

private noncomputable def givens (rows : A → EuclideanSpace ℝ B) (i j : B)
    (θ : ℝ) : A → EuclideanSpace ℝ B :=
  fun k => WithLp.toLp 2 fun p =>
    if p = i then Real.cos θ * rows k i + Real.sin θ * rows k j
    else if p = j then -Real.sin θ * rows k i + Real.cos θ * rows k j
    else rows k p

private theorem sum_pair (i j : B) (hij : i ≠ j) (f : B → ℝ) :
    (∑ k, f k) = (∑ k ∈ (Finset.univ.erase i).erase j, f k) + f j + f i := by
  rw [Finset.sum_erase_add _ _ (by simp [hij.symm]), Finset.sum_erase_add _ _ (by simp)]

omit [Fintype A] in
private theorem orthonormal_givens (rows : A → EuclideanSpace ℝ B)
    (hrows : Orthonormal ℝ rows) (i j : B) (hij : i ≠ j) (θ : ℝ) :
    Orthonormal ℝ (givens rows i j θ) := by
  classical
  rw [orthonormal_iff_ite] at hrows ⊢
  intro k l
  rw [← hrows k l]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  rw [sum_pair i j hij, sum_pair i j hij (fun p => rows l p * rows k p)]
  have hrest : (∑ p ∈ (Finset.univ.erase i).erase j,
      givens rows i j θ l p * givens rows i j θ k p) =
      ∑ p ∈ (Finset.univ.erase i).erase j, rows l p * rows k p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp
    simp [givens, hp.1, hp.2]
  rw [hrest]
  simp only [givens, WithLp.ofLp_toLp, ite_eq_right hij.symm, eq_self, ite_true]
  linear_combination
    (rows l i * rows k i + rows l j * rows k j) * Real.sin_sq_add_cos_sq θ

private theorem balance_pair (rows : A → EuclideanSpace ℝ B)
    (hrows : Orthonormal ℝ rows) {i j : B} (hij : i ≠ j) {a : ℝ}
    (hi : a < columnEnergy rows i) (hj : columnEnergy rows j < a) :
    ∃ next : A → EuclideanSpace ℝ B, Orthonormal ℝ next ∧
      columnEnergy next i = a ∧
      ∀ p, p ≠ i → p ≠ j → columnEnergy next p = columnEnergy rows p := by
  let f : ℝ → ℝ := fun θ => columnEnergy (givens rows i j θ) i
  have hformula (θ : ℝ) : f θ =
      ∑ k, (Real.cos θ * rows k i + Real.sin θ * rows k j) ^ 2 := by
    simp [f, columnEnergy, givens]
  have hf : Continuous f := by
    rw [funext hformula]
    fun_prop
  have hstart : f 0 = columnEnergy rows i := by
    simp [hformula, columnEnergy]
  have hend : f (Real.pi / 2) = columnEnergy rows j := by
    simp [hformula, columnEnergy]
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' (show 0 ≤ Real.pi / 2 by positivity)
    hf.continuousOn (show a ∈ Set.Icc (f (Real.pi / 2)) (f 0) from
      ⟨hend ▸ hj.le, hstart ▸ hi.le⟩)
  refine ⟨givens rows i j θ, orthonormal_givens rows hrows i j hij θ, hθ, ?_⟩
  intro p hpi hpj
  simp [columnEnergy, givens, hpi, hpj]

private theorem exists_balancedRows_of_orthonormal [Nonempty B]
    (rows : A → EuclideanSpace ℝ B) (hrows : Orthonormal ℝ rows) :
    ∃ balanced : A → EuclideanSpace ℝ B, Orthonormal ℝ balanced ∧
      ∀ i, columnEnergy balanced i = (Fintype.card A : ℝ) / Fintype.card B := by
  classical
  let a : ℝ := (Fintype.card A : ℝ) / Fintype.card B
  let bad := fun u : A → EuclideanSpace ℝ B =>
    Finset.univ.filter (fun i => columnEnergy u i ≠ a)
  suffices ∀ n : ℕ, ∀ u : A → EuclideanSpace ℝ B, Orthonormal ℝ u → (bad u).card = n →
      ∃ balanced : A → EuclideanSpace ℝ B,
        Orthonormal ℝ balanced ∧ ∀ i, columnEnergy balanced i = a by
    exact this _ rows hrows rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu hcount
    by_cases h : ∀ i, columnEnergy u i = a
    · exact ⟨u, hu, h⟩
    -- The mean energy forces a column on each side of the target.
    have hsum : (∑ i, columnEnergy u i) = ∑ _ : B, a := by
      rw [sum_columnEnergy u hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)).symm
    have hhigh : ∃ i, a < columnEnergy u i := by
      by_contra! hle
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact (Finset.sum_lt_sum (fun p _ => hle p)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hi⟩).ne hsum
    have hlow : ∃ j, columnEnergy u j < a := by
      by_contra! hle
      obtain ⟨j, hj⟩ := not_forall.mp h
      exact (Finset.sum_lt_sum (fun p _ => hle p)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) (Ne.symm hj)⟩).ne hsum.symm
    obtain ⟨i, hi⟩ := hhigh
    obtain ⟨j, hj⟩ := hlow
    have hij : i ≠ j := by
      intro h
      subst j
      exact (hi.trans hj).false
    obtain ⟨next, hnext, hfixed, hrest⟩ := balance_pair u hu hij hi hj
    -- The rotation fixes i and changes only i and j, which were both unbalanced.
    have hsubset : bad next ⊆ bad u := by
      intro p hp
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hpi : p ≠ i := by
        rintro rfl
        exact hp hfixed
      by_cases hpj : p = j
      · subst p
        exact hj.ne
      · rwa [← hrest p hpi hpj]
    have hiOld : i ∈ bad u := by simp [bad, hi.ne']
    have hiNew : i ∉ bad next := by simp [bad, hfixed]
    have hlt : (bad next).card < n := by
      rw [← hcount]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsubset, fun he => hiNew (he ▸ hiOld)⟩)
    exact ih _ hlt next hnext rfl

end Balancing

/-- A rectangular real matrix with orthonormal rows and constant column energy. -/
theorem exists_balancedOrthonormalRows {d m : ℕ} (hd : 0 < d) (hdm : d ≤ m) :
    ∃ rows : Fin d → EuclideanSpace ℝ (Fin m), Orthonormal ℝ rows ∧
      ∀ j, ∑ i, (rows i j) ^ 2 = (d : ℝ) / m := by
  let : Nonempty (Fin m) := ⟨⟨0, hd.trans_le hdm⟩⟩
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  obtain ⟨rows, hrows, hdiag⟩ :=
    exists_balancedRows_of_orthonormal (b ∘ Fin.castLE hdm) (b.orthonormal.comp _ (Fin.castLE_injective hdm))
  exact ⟨rows, hrows, by simpa only [columnEnergy, Fintype.card_fin] using hdiag⟩

/-- Every positive dimension admits a real UNTF with any size at least that dimension. -/
theorem exists_realUNTF {d m : ℕ} (hd : 0 < d) (hdm : d ≤ m) :
    ∃ f : Fin m → EuclideanSpace ℝ (Fin d), IsVectorUNTF f := by
  obtain ⟨rows, hrows, hdiag⟩ := exists_balancedOrthonormalRows hd hdm
  have ha : 0 < (d : ℝ) / m := by
    exact div_pos (by exact_mod_cast hd) (by exact_mod_cast hd.trans_le hdm)
  exact ⟨normalizedColumns rows _, isUNTF_normalizedColumns hrows ha hdiag⟩


variable {D N : ℕ}

/-- Positive-dimensional real synthesis matrices exist at every admissible size. -/
theorem exists_realFrame (hD : 0 < D) (hDN : D ≤ N) :
    ∃ A : Frames ℝ D N, IsUNTF A := by
  obtain ⟨f, hf⟩ := exists_realUNTF hD hDN
  exact ⟨synthesis f, isUNTF_synthesis hD hf⟩

end D5.S3.QuantumBounds.Designs.StratifiedTightFrames
