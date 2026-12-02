/- GID: D5/S3/Quantum/Information/MultiEntropy/WeightedGHZReplica
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Evaluate tripartite and merged replica moments of a finite weighted GHZ state. -/

import D5.S3.Quantum.Information.MultiEntropy.ReplicaTorusTransfer

/-!
The generalized GHZ formulas of Gadde, Jain, Krishna, Kulkarni and Sharma
(arXiv:2308.16247v1, §1.3.3, Eqs. (1.25)–(1.26)) for three parties.
Their squared amplitude `|λᵢ|²` is the weight `p i` below.
-/

open scoped BigOperators

namespace D5.S3.Quantum.Information.MultiEntropyPositivityRefutation.WeightedGHZReplica

open CQReplica (stateEquiv densityAB densityA densityB blocks IsBlockDiagonalOnA
  E_eq_trace_tensor_sum_pow mergeAB mergeBC mergeAC)
open CQReplicaRegroupingSupplier (tensorOp cqTensorSum)
open ReplicaTorusTransfer (E_merge_trace_moments)
open private densityAB_apply
  from D5.S3.Quantum.Information.MultiEntropy.CQReplicaCoarseGraining

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The GHZ amplitude has coefficient `√(p a)` on the string with all three labels `a`. -/
def weightedGHZ (p : ι → ℝ) (x : Fin 3 → ι) : ℂ :=
  if x = (fun _ => x 0) then (Real.sqrt (p (x 0)) : ℂ) else 0

private theorem weightedGHZ_stateEquiv_symm (p : ι → ℝ) (a b c : ι) :
    weightedGHZ p ((stateEquiv (L := fun _ : Fin 3 => ι)).symm ((a, b), c)) =
      if b = a ∧ c = a then (Real.sqrt (p a) : ℂ) else 0 := by
  let x := (stateEquiv (L := fun _ : Fin 3 => ι)).symm ((a, b), c)
  have hx : x = (fun _ => a) ↔ b = a ∧ c = a := by
    constructor
    · intro h
      exact ⟨congrFun h 1, congrFun h 2⟩
    · rintro ⟨hb, hc⟩
      funext j
      fin_cases j
      · rfl
      · exact hb
      · exact hc
  change (if x = (fun _ => a) then (Real.sqrt (p a) : ℂ) else 0) = _
  simp only [hx]

variable [Fintype ι]

private theorem sum_constant_strings {J R : Type*} [Fintype J] [DecidableEq J]
    [AddCommMonoid R]
    (j₀ : J) (f : ι → R) :
    (∑ w : J → ι, if w = (fun _ => w j₀) then f (w j₀) else 0) = ∑ a, f a := by
  let s : Finset (J → ι) := Finset.univ.filter (fun w => w = (fun _ => w j₀))
  calc
    _ = ∑ w ∈ s, f (w j₀) := by simp only [s, Finset.sum_filter]
    _ = _ := by
      refine Finset.sum_bij (fun w _ => w j₀) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro w hw v hv h
        have hw' : w = (fun _ => w j₀) := (Finset.mem_filter.mp hw).2
        have hv' : v = (fun _ => v j₀) := (Finset.mem_filter.mp hv).2
        exact hw'.trans ((congrArg (fun a : ι => fun _ : J => a) h).trans hv'.symm)
      · intro a _
        exact ⟨fun _ => a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro w _
        rfl

/-- Nonnegative weights summing to one give a normalized pure state. -/
theorem isUnitState_weightedGHZ (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    IsUnitState (L := fun _ : Fin 3 => ι) (weightedGHZ p) := by
  change (∑ x : Fin 3 → ι, Complex.normSq (weightedGHZ p x)) = 1
  calc
    _ = ∑ x : Fin 3 → ι, if x = (fun _ => x 0) then p (x 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      unfold weightedGHZ
      by_cases hx : x = (fun _ => x 0)
      · simp only [ite_eq_left hx, Complex.normSq_ofReal, Real.mul_self_sqrt (hp (x 0))]
      · simp only [ite_eq_right hx, Complex.normSq_zero]
    _ = ∑ a, p a := sum_constant_strings (0 : Fin 3) p
    _ = 1 := hsum

/-- The AB marginal is diagonal with weight `p a` at the basis pair `(a,a)`. -/
theorem densityAB_weightedGHZ (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) :
    densityAB (L := fun _ : Fin 3 => ι) (weightedGHZ p) =
      Matrix.diagonal (fun ab : ι × ι => if ab.1 = ab.2 then (p ab.1 : ℂ) else 0) := by
  apply Matrix.ext
  intro x y
  by_cases hxy : x = y
  · subst y
    rcases x with ⟨a, b⟩
    rw [Matrix.diagonal_apply_eq, densityAB_apply]
    simp only [weightedGHZ_stateEquiv_symm]
    by_cases hab : a = b
    · subst b
      calc
        _ = ∑ k : ι, if k = a then (p a : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k = a
          · subst k
            simp only [eq_self, and_self, ite_true]
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hp a)]
          · simp [hk]
        _ = _ := by simp
    · simp [hab, Ne.symm hab]
  · rw [Matrix.diagonal_apply_ne _ hxy, densityAB_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    simp only [weightedGHZ_stateEquiv_symm]
    by_cases ha : b = a ∧ k = a
    · have hc : ¬ (d = c ∧ k = c) := by
        intro hc
        have hac : a = c := ha.2.symm.trans hc.2
        exact hxy (Prod.ext hac (ha.1.trans (hac.trans hc.1.symm)))
      rw [ite_eq_left ha, ite_eq_right hc, star_zero, mul_zero]
    · rw [ite_eq_right ha, zero_mul]

private theorem densityAB_weightedGHZ_isBlockDiagonal (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) :
    IsBlockDiagonalOnA (densityAB (L := fun _ : Fin 3 => ι) (weightedGHZ p)) := by
  intro a c b d h
  rw [densityAB_weightedGHZ p hp]
  exact Matrix.diagonal_apply_ne _ (fun he => h (congrArg Prod.fst he))

private theorem blocks_weightedGHZ_apply (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) (a b d : ι) :
    blocks (densityAB (L := fun _ : Fin 3 => ι) (weightedGHZ p)) a b d =
      if b = a ∧ d = a then (p a : ℂ) else 0 := by
  unfold blocks
  rw [densityAB_weightedGHZ p hp, Matrix.diagonal_apply]
  change (if (a, b) = (a, d) then (if a = b then (p a : ℂ) else 0) else 0) = _
  by_cases hb : b = a
  · subst b
    by_cases hd : d = a
    · subst d
      simp
    · have hpair : (a, a) ≠ (a, d) := fun h => hd (congrArg Prod.snd h).symm
      simp [hpair, hd]
  · simp [hb, Ne.symm hb]

private theorem tensorOp_weightedGHZ_blocks_apply (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a)
    (n : ℕ) (a : ι) (w v : Fin n → ι) :
    tensorOp (fun _ : Fin n => blocks (densityAB (L := fun _ : Fin 3 => ι)
      (weightedGHZ p)) a) w v =
      if w = (fun _ => a) ∧ v = (fun _ => a) then (p a : ℂ) ^ n else 0 := by
  simp only [tensorOp, Matrix.of_apply, blocks_weightedGHZ_apply p hp]
  by_cases h : w = (fun _ => a) ∧ v = (fun _ => a)
  · rw [ite_eq_left h]
    obtain ⟨hw, hv⟩ := h
    subst w
    subst v
    simp only [eq_self, and_self, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right h]
    have hex : ∃ j : Fin n, ¬ (w j = a ∧ v j = a) := by
      by_contra hall
      have hpoint (j : Fin n) : w j = a ∧ v j = a := by
        by_contra hj
        exact hall ⟨j, hj⟩
      exact h ⟨funext fun j => (hpoint j).1, funext fun j => (hpoint j).2⟩
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem cqTensorSum_weightedGHZ (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) (n : ℕ) [NeZero n] :
    cqTensorSum (blocks (densityAB (L := fun _ : Fin 3 => ι) (weightedGHZ p))) n =
      Matrix.diagonal (fun w : Fin n → ι =>
        if w = (fun _ => w 0) then (p (w 0) : ℂ) ^ n else 0) := by
  apply Matrix.ext
  intro w v
  simp only [cqTensorSum, Matrix.sum_apply, tensorOp_weightedGHZ_blocks_apply p hp]
  by_cases hwv : w = v
  · subst v
    rw [Matrix.diagonal_apply_eq]
    by_cases hw : w = (fun _ => w 0)
    · rw [ite_eq_left hw]
      calc
        _ = ∑ a : ι, if w 0 = a then (p a : ℂ) ^ n else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          have hconst : w = (fun _ => a) ↔ w 0 = a :=
            ⟨fun h => congrFun h 0,
              fun h => hw.trans (congrArg (fun b : ι => fun _ : Fin n => b) h)⟩
          simp only [and_self, hconst]
        _ = _ := Fintype.sum_ite_eq (w 0) (fun a => (p a : ℂ) ^ n)
    · rw [ite_eq_right hw]
      apply Finset.sum_eq_zero
      intro a _
      apply ite_eq_right
      intro h
      exact hw (h.1.trans (congrArg (fun b : ι => fun _ : Fin n => b) (congrFun h.1 0).symm))
  · rw [Matrix.diagonal_apply_ne _ hwv]
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (fun h => hwv (h.1.trans h.2.symm))

/-- The tripartite moment has one term `(p a)^(n*n)` per constant label. -/
theorem E_three_weightedGHZ (n : ℕ) [NeZero n] (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) :
    E (L := fun _ : Fin 3 => ι) n 3 (weightedGHZ p) = ∑ a, (p a : ℂ) ^ (n * n) := by
  rw [E_eq_trace_tensor_sum_pow n _ (densityAB_weightedGHZ_isBlockDiagonal p hp),
    cqTensorSum_weightedGHZ p hp n, Matrix.diagonal_pow, Matrix.trace_diagonal]
  calc
    _ = ∑ w : Fin n → ι, if w = (fun _ => w 0) then (p (w 0) : ℂ) ^ (n * n) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Pi.pow_apply]
      by_cases hw : w = (fun _ => w 0)
      · simp only [ite_eq_left hw, pow_mul]
      · simp only [ite_eq_right hw, zero_pow (NeZero.ne n)]
    _ = _ := sum_constant_strings (0 : Fin n) (fun a => (p a : ℂ) ^ (n * n))

private theorem densityA_weightedGHZ (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) :
    densityA (L := fun _ : Fin 3 => ι) (weightedGHZ p) =
      Matrix.diagonal (fun a : ι => (p a : ℂ)) := by
  apply Matrix.ext
  intro a c
  by_cases h : a = c
  · subst c
    rw [Matrix.diagonal_apply_eq]
    change (∑ b : ι, blocks (densityAB (L := fun _ : Fin 3 => ι) (weightedGHZ p)) a b b) = _
    simp only [blocks_weightedGHZ_apply p hp, and_self, Fintype.sum_ite_eq']
  · rw [Matrix.diagonal_apply_ne _ h]
    change (∑ b : ι, densityAB (L := fun _ : Fin 3 => ι) (weightedGHZ p) (a, b) (c, b)) = _
    exact Finset.sum_eq_zero (fun b _ => densityAB_weightedGHZ_isBlockDiagonal p hp a c b b h)

private theorem densityB_weightedGHZ (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) :
    densityB (L := fun _ : Fin 3 => ι) (weightedGHZ p) =
      Matrix.diagonal (fun a : ι => (p a : ℂ)) := by
  apply Matrix.ext
  intro b d
  rw [densityB, Matrix.sum_apply]
  simp only [blocks_weightedGHZ_apply p hp]
  by_cases h : b = d
  · subst d
    simp only [and_self, Matrix.diagonal_apply_eq, Fintype.sum_ite_eq]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right (fun ha => h (ha.1.trans ha.2.symm))

/-- All three merged replica moments are the same power sum of the weights. -/
theorem E_two_all_mergers_weightedGHZ (n : ℕ) [NeZero n] (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) :
    E n 2 (mergeAB (L := fun _ : Fin 3 => ι) (weightedGHZ p)) = (∑ a, (p a : ℂ) ^ n) ∧
    E n 2 (mergeBC (L := fun _ : Fin 3 => ι) (weightedGHZ p)) = (∑ a, (p a : ℂ) ^ n) ∧
    E n 2 (mergeAC (L := fun _ : Fin 3 => ι) (weightedGHZ p)) = (∑ a, (p a : ℂ) ^ n) := by
  obtain ⟨hAB, hBC, hAC⟩ := E_merge_trace_moments (L := fun _ : Fin 3 => ι) n (weightedGHZ p)
  refine ⟨hAB.trans ?_, hBC.trans ?_, hAC.trans ?_⟩
  · rw [densityAB_weightedGHZ p hp, Matrix.diagonal_pow, Matrix.trace_diagonal,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = ∑ b : ι, if b = a then (p a : ℂ) ^ n else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Pi.pow_apply]
        by_cases hab : b = a
        · subst b
          simp
        · simp [hab, Ne.symm hab, zero_pow (NeZero.ne n)]
      _ = _ := Fintype.sum_ite_eq' a (fun _ => (p a : ℂ) ^ n)
  · simp only [densityA_weightedGHZ p hp, Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply]
  · simp only [densityB_weightedGHZ p hp, Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply]


end

end D5.S3.Quantum.Information.MultiEntropyPositivityRefutation.WeightedGHZReplica
