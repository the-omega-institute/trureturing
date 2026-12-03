/- GID: D5/S3/Quantum/SpinChains/FerydouniNachtergaele/SingletGap
   generality: I
   mirror-B: D5/B/S3/Quantum/SpinChains/FerydouniNachtergaele/SingletGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact open singlet-chain gap and its ordered endpoints. -/

import D5.S3.Quantum.SpinChains.FerydouniNachtergaele.OpenHamiltonian

section

open scoped BigOperators InnerProductSpace ComplexConjugate
open Finset

namespace FN27269
noncomputable section

theorem singlet_pairing_symm (i : Fin (n+1)) (u v : State (n+2)) :
    pairing (singlet i u) v = pairing u (singlet i v) := by
  have h : pairing u (singlet i v) = (1/3 : ℂ) * pairing (cap i u) (cap i v) := by
    rw [singlet, pair_scale, pair_flip u (insert i (cap i v)), pairing_insert, ← pair_flip]
  rw [h, pair_flip (singlet i u) v, singlet, pair_scale,
    pair_flip v (insert i (cap i u)), pairing_insert, ← pair_flip, map_mul, ← pair_flip]
  rw [show conj (1/3 : ℂ) = 1/3 by simp only [map_div₀, map_one, map_ofNat]]

theorem singlet_idempotent (i : Fin (n+1)) (v : State (n+2)) :
    singlet i (singlet i v) = singlet i v := by
  have h : cap i ((1/3 : ℂ) • insert i (cap i v)) =
      (1/3 : ℂ) • cap i (insert i (cap i v)) := by
    exact congrArg WithLp.ofLp ((capLinear i).map_smul (1/3 : ℂ) (WithLp.toLp 2 (insert i (cap i v))))
  unfold singlet
  rw [h, cap_insert_same, smul_smul]
  norm_num

/-- The disjoint mixed term is the squared norm of the common projection. -/
theorem singlet_disjoint_pairing (i j : Fin (n+1)) (v : State (n+2))
    (h : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val) :
    (pairing (singlet i v) (singlet j v)).re =
      l2 (singlet i (singlet j v)) ^ 2 := by
  rw [l2_sq]
  congr 1
  symm
  calc
    _ = pairing (singlet j v) (singlet i (singlet j v)) := by
      rw [singlet_pairing_symm, singlet_idempotent]
    _ = pairing (singlet j v) (singlet j (singlet i v)) := by rw [singlet_commute i j v h]
    _ = pairing v (singlet j (singlet i v)) := by rw [singlet_pairing_symm, singlet_idempotent]
    _ = pairing (singlet i v) (singlet j v) := by
      rw [← singlet_commute i j v h, ← singlet_pairing_symm]

theorem singlet_diagonal_pairing (i : Fin (n+1)) (v : State (n+2)) :
    (pairing v (singlet i v)).re = l2 (singlet i v)^2 := by
  rw [l2_sq, singlet_pairing_symm, singlet_idempotent]

private theorem cap_insert_adjacent_full (i j : Fin (n+1)) (v : State n)
    (h : i.val+1 = j.val ∨ j.val+1 = i.val) : cap i (insert j v) = v := by
  cases n with
  | zero => have := i.isLt; have := j.isLt; omega
  | succ n =>
    rcases h with h | h
    · let a : Fin (n+1) := ⟨i.val, by have := j.isLt; omega⟩
      have hi : a.castSucc = i := Fin.ext rfl
      have hj : a.succ = j := Fin.ext h
      rw [← hi, ← hj, cap_insert_next]
    · let a : Fin (n+1) := ⟨j.val, by have := i.isLt; omega⟩
      have hi : a.succ = i := Fin.ext h
      have hj : a.castSucc = j := Fin.ext rfl
      rw [← hi, ← hj, cap_insert_prev]

private theorem insertion_l2 (i : Fin (n+1)) (v : State n) :
    l2 (insert i v) = Real.sqrt 3 * l2 v := by
  have h : l2 (insert i v)^2 = 3 * l2 v^2 := by
    rw [l2_sq, l2_sq, pairing_insert, cap_insert_same, pair_scale]
    simp
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  change l2 (insert i v)^2 = (Real.sqrt 3 * l2 v)^2
  rw [h, mul_pow, Real.sq_sqrt (by norm_num)]

theorem adjacent_singlet_pairing_bound (i j : Fin (n+1)) (v : State (n+2))
    (h : i.val+1 = j.val ∨ j.val+1 = i.val) :
    ‖pairing (singlet i v) (singlet j v)‖ ≤ l2 (singlet i v) * l2 (singlet j v) / 3 := by
  have hs (a b : State n) : pairing ((1/3 : ℂ) • insert i a) ((1/3 : ℂ) • insert j b) =
      (1/9 : ℂ) * pairing a b := by
    rw [pair_scale, pair_flip ((1/3 : ℂ) • insert i a), pair_scale, map_mul, ← pair_flip,
      pairing_insert, cap_insert_adjacent_full i j b h]
    rw [show conj (1/3 : ℂ) = 1/3 by simp only [map_div₀, map_one, map_ofNat]]
    ring
  have hn (k : Fin (n+1)) : l2 (singlet k v) = (1/3 : ℝ) * (Real.sqrt 3 * l2 (cap k v)) := by
    unfold singlet
    change ‖(WithLp.toLp 2 ((1/3 : ℂ) • insert k (cap k v)) : Hilbert (n+2))‖ = _
    rw [WithLp.toLp_smul, norm_smul]
    change ‖(1/3 : ℂ)‖ * l2 (insert k (cap k v)) = _
    rw [insertion_l2]
    norm_num [Complex.norm_div]
  rw [hn i, hn j]
  change ‖pairing ((1/3 : ℂ) • insert i (cap i v)) ((1/3 : ℂ) • insert j (cap j v))‖ ≤ _
  rw [hs, norm_mul]
  have hb : ‖pairing (cap i v) (cap j v)‖ ≤ l2 (cap i v) * l2 (cap j v) := by
    rw [pairing_inner]
    exact norm_inner_le_norm _ _
  norm_num [Complex.norm_div]
  calc
    _ ≤ (1/9 : ℝ) * (l2 (cap i v) * l2 (cap j v)) := by gcongr
    _ = _ := by
      have hsq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
      calc
        _ = (l2 (cap i v) * l2 (cap j v)) * (Real.sqrt 3)^2 / 27 := by rw [hsq]; ring
        _ = _ := by ring


end
end FN27269

end

section

open scoped BigOperators InnerProductSpace ComplexConjugate
open Finset

namespace FN27269
noncomputable section

def adjacent {m : ℕ} (i j : Fin m) : Prop := i.val+1=j.val ∨ j.val+1=i.val

instance {m : ℕ} (i j : Fin m) : Decidable (adjacent i j) := inferInstanceAs (Decidable (_ ∨ _))

private theorem adjacent_symm (i j : Fin m) : adjacent i j ↔ adjacent j i := or_comm

private theorem pair_sum_left {α : Type*} (s : Finset α) (u : α → State n) (v : State n) :
    pairing (∑ i ∈ s, u i) v = ∑ i ∈ s, pairing (u i) v := by
  rw [pair_flip (∑ i ∈ s, u i) v, pair_sum, map_sum]
  exact sum_congr rfl fun _ _ => (pair_flip _ _).symm

/-- Weighted lower form bound, keeping the finite path's row weights explicit. -/
theorem singlet_coercivity_weighted (v : State (n+2)) (p : Fin (n+1) → ℝ) (r : ℝ)
    (hp : ∀ i, 0 < p i)
    (hr : ∀ i, (∑ j, if adjacent i j then p j else 0) ≤ r * p i) :
    (1-r/3) * (pairing v (hamiltonian v)).re ≤ l2 (hamiltonian v)^2 := by
  let x (i : Fin (n+1)) := l2 (singlet i v)
  let w (i j : Fin (n+1)) := if adjacent i j then p j / p i * x i^2 else 0
  have hrow (i : Fin (n+1)) : (∑ j, w i j) ≤ r * x i^2 := by
    have he : (∑ j, w i j) = (∑ j, if adjacent i j then p j else 0) * (x i^2 / p i) := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by by_cases h : adjacent i j <;> simp [w,h] <;> ring
    rw [he]
    calc
      _ ≤ (r * p i) * (x i^2 / p i) := mul_le_mul_of_nonneg_right (hr i) (div_nonneg (sq_nonneg _) (hp i).le)
      _ = _ := by field_simp [(hp i).ne']
  have hterm (i j : Fin (n+1)) :
      (if i = j then x i^2 else 0) - (w i j + w j i)/6 ≤
        (pairing (singlet i v) (singlet j v)).re := by
    by_cases h : i = j
    · subst j
      have ha : ¬ adjacent i i := by unfold adjacent; omega
      simp [w, ha, x, l2_sq]
    by_cases ha : adjacent i j
    · have hb : adjacent j i := (adjacent_symm _ _).mp ha
      have hc := adjacent_singlet_pairing_bound i j v ha
      have hd := (abs_le.mp ((Complex.abs_re_le_norm _).trans hc)).1
      change -(x i*x j/3) ≤ _ at hd
      have hsq := sq_nonneg (p j*x i-p i*x j)
      have hweight : 2*x i*x j ≤ p j / p i * x i^2 + p i / p j * x j^2 := by
        have he : (p j / p i * x i^2 + p i / p j * x j^2) * (p i*p j) =
            (p j*x i)^2 + (p i*x j)^2 := by field_simp [(hp i).ne', (hp j).ne']
        apply le_of_mul_le_mul_right _ (mul_pos (hp i) (hp j))
        rw [he]
        nlinarith only [hsq]
      simp only [h, ite_false, w, ha, hb, ite_true]
      linarith
    · have hb : ¬adjacent j i := fun hh => ha ((adjacent_symm _ _).mp hh)
      have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
      have hc : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val := by unfold adjacent at ha; omega
      simp [h,w,ha,hb,singlet_disjoint_pairing i j v hc, sq_nonneg]
  have hH : (pairing v (hamiltonian v)).re = ∑ i, x i^2 := by
    rw [hamiltonian, pair_sum]
    change Complex.reCLM (∑ j, pairing v (singlet j v)) = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => singlet_diagonal_pairing i v
  have hH2 : l2 (hamiltonian v)^2 =
      ∑ i, ∑ j, (pairing (singlet i v) (singlet j v)).re := by
    simp only [l2_sq, hamiltonian, pair_sum, pair_sum_left]
    change Complex.reCLM (∑ j, ∑ i, pairing (singlet i v) (singlet j v)) = _
    simp only [map_sum, Complex.reCLM_apply]
    exact sum_comm
  rw [hH,hH2]
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (n+1)))) =>
    sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin (n+1)))) => hterm i j))
  have hw : (∑ i, ∑ j, w i j) ≤ r * ∑ i, x i^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => hrow i
  have hswap : (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j := sum_comm
  simp only [sum_sub_distrib, div_eq_mul_inv, ← sum_mul, sum_add_distrib, hswap] at hs
  have hdiag : (∑ i : Fin (n+1), ∑ j : Fin (n+1), if i = j then x i^2 else 0) = ∑ i, x i^2 := by simp
  rw [hdiag] at hs
  linarith


end
end FN27269

end

section

open scoped BigOperators InnerProductSpace ComplexConjugate
open Finset

namespace FN27269
noncomputable section

def positiveSine (n : ℕ) (i : Fin (n+1)) : ℝ :=
    Real.sin ((i.val+1 : ℕ) * (Real.pi / (n+2 : ℕ)))

theorem positiveSine_pos (i : Fin (n+1)) : 0 < positiveSine n i := by
  unfold positiveSine
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have h : ((i.val+1 : ℕ) : ℝ) < ((n+2 : ℕ) : ℝ) := by
      exact_mod_cast (show i.val+1 < n+2 by have := i.isLt; omega)
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < ((n+2 : ℕ) : ℝ))).2
    nlinarith only [mul_lt_mul_of_pos_right h Real.pi_pos]

theorem positiveSine_row (i : Fin (n+1)) :
    (∑ j, if adjacent i j then positiveSine n j else 0) =
      2 * Real.cos (Real.pi / (n+2 : ℕ)) * positiveSine n i := by
  let t : ℝ := Real.pi / (n+2 : ℕ)
  have hl : (∑ j : Fin (n+1), if j.val+1=i.val then positiveSine n j else 0) =
      Real.sin (i.val * t) := by
    by_cases h : i.val = 0
    · simp [h]
    · let a : Fin (n+1) := ⟨i.val-1, by have := i.isLt; omega⟩
      have ha (j : Fin (n+1)) : j.val+1=i.val ↔ j=a := by
        rw [Fin.ext_iff]
        change j.val+1=i.val ↔ j.val=i.val-1
        omega
      simp only [ha]
      rw [sum_eq_single a]
      · simp [positiveSine, t, show a.val+1=i.val by change i.val-1+1=i.val; omega]
      · intro j _ hj
        simp [hj]
      · simp
  have hr : (∑ j : Fin (n+1), if j.val=i.val+1 then positiveSine n j else 0) =
      Real.sin ((i.val+2 : ℕ) * t) := by
    by_cases h : i.val+1 < n+1
    · let a : Fin (n+1) := ⟨i.val+1,h⟩
      have ha (j : Fin (n+1)) : j.val=i.val+1 ↔ j=a := by
        change j.val=a.val ↔ j=a
        exact Fin.ext_iff.symm
      simp only [ha]
      rw [sum_eq_single a]
      · simp [positiveSine, t, show a.val+1=i.val+2 by rfl]
      · intro j _ hj
        simp [hj]
      · simp
    · have he : i.val+2=n+2 := by have := i.isLt; omega
      have hn (j : Fin (n+1)) : j.val ≠ i.val+1 := by have := j.isLt; omega
      simp only [hn, ite_false, sum_const_zero, he]
      have ht : ((n+2 : ℕ) : ℝ) * t = Real.pi := by
        dsimp [t]
        field_simp
      rw [ht, Real.sin_pi]
  have hsplit (j : Fin (n+1)) :
      (if adjacent i j then positiveSine n j else 0) =
      (if j.val+1=i.val then positiveSine n j else 0) +
      (if j.val=i.val+1 then positiveSine n j else 0) := by
    by_cases h₁ : j.val+1=i.val <;> by_cases h₂ : j.val=i.val+1
    · omega
    · have ha : adjacent i j := Or.inr h₁
      rw [if_pos ha, if_pos h₁, if_neg h₂, add_zero]
    · have ha : adjacent i j := Or.inl h₂.symm
      rw [if_pos ha, if_neg h₁, if_pos h₂, zero_add]
    · have ha : ¬adjacent i j := by unfold adjacent; omega
      rw [if_neg ha, if_neg h₁, if_neg h₂, add_zero]
  simp_rw [hsplit]
  rw [sum_add_distrib, hl, hr]
  let x : ℝ := ((i.val+1 : ℕ) : ℝ) * t
  have h₁ : (i.val : ℝ) * t = x-t := by dsimp [x]; push_cast; ring
  have h₂ : ((i.val+2 : ℕ) : ℝ) * t = x+t := by dsimp [x]; push_cast; ring
  change Real.sin ((i.val : ℝ) * t) + Real.sin (((i.val+2 : ℕ) : ℝ)*t) =
    2 * Real.cos t * Real.sin x
  rw [h₁,h₂, Real.sin_sub, Real.sin_add]
  ring

/-- Sharp coercivity for the actual open-chain singlet Hamiltonian. -/
theorem singlet_coercivity (v : State (n+2)) :
    gap (n+2) * (pairing v (hamiltonian v)).re ≤ l2 (hamiltonian v)^2 := by
  have h := singlet_coercivity_weighted v (positiveSine n)
    (2 * Real.cos (Real.pi / (n+2 : ℕ))) positiveSine_pos
    (fun i => (positiveSine_row i).le)
  unfold gap
  convert h using 1 <;> ring


end
end FN27269

end

section

open scoped BigOperators InnerProductSpace
open Finset

namespace FN27269
noncomputable section

/-- Every positive eigenvalue of the actual open-chain Hamiltonian is at least the sine value. -/
theorem positive_eigenvalue_ge_gap (v : State (n+2)) (eigen : ℝ)
    (hv : v ≠ 0) (heigen : 0 < eigen)
    (he : hamiltonian v = (eigen : ℂ) • v) : gap (n+2) ≤ eigen := by
  have h := singlet_coercivity v
  rw [he, pair_scale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← l2_sq] at h
  have hn : l2 ((eigen : ℂ) • v) = eigen * l2 v := by
    change ‖(WithLp.toLp 2 ((eigen : ℂ) • v) : Hilbert (n+2))‖ = _
    rw [WithLp.toLp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heigen]
    rfl
  rw [hn, mul_pow] at h
  have hp : 0 < l2 v := by
    apply norm_pos_iff.mpr
    intro hz
    exact hv (congrArg WithLp.ofLp hz)
  apply le_of_mul_le_mul_right _ (mul_pos heigen (sq_pos_of_pos hp))
  nlinarith only [h]

/-- Attainment and the lower bound identify the least positive eigenvalue. -/
theorem gap_is_least_positive (n : ℕ) :
    IsLeast {eigen : ℝ | 0 < eigen ∧ ∃ v : State (n+2), v ≠ 0 ∧ hamiltonian v = (eigen : ℂ) • v}
      (gap (n+2)) := by
  constructor
  · refine ⟨by have := gap_lower (n+2); linarith, ?_⟩
    have hp : polarized n ≠ 0 := by
      have he : polarized n (fun _ => 2) = 1 := by
        induction n with
        | zero => rfl
        | succ n ih =>
          have ht : Fin.tail (fun _ : Fin (n+1) => (2 : Spin)) = fun _ => 2 := by funext i; rfl
          rw [polarized, ht]
          simpa using ih
      intro hz
      rw [hz] at he
      exact zero_ne_one he
    exact ⟨wave n (polarized n), exact_insertion_eigen _ (polarized_ground n) hp⟩
  · intro eigen heigen
    obtain ⟨hp,v,hv,he⟩ := heigen
    exact positive_eigenvalue_ge_gap v eigen hv hp he

/-- Existing local insertion band, applied to the actual normalized compressed maps. -/
theorem actual_gap_band (n : ℕ) :
    IsLeast {eigen : ℝ | 0 < eigen ∧ ∃ v : State (n+2), v ≠ 0 ∧ hamiltonian v = (eigen : ℂ) • v}
      (gap (n+2)) ∧ ‖insertedTriplet n - groundTriplet n‖ ≤ 36 :=
  ⟨gap_is_least_positive n, insertion_perturbation_opNorm n⟩


end
end FN27269

end

section

open scoped BigOperators InnerProductSpace

namespace FN27269
noncomputable section

private theorem state_count (n : ℕ) :
    Module.finrank ℂ (Hilbert (n+2)) = 3 ^ (n+2) := by simp [Hilbert]

@[simp] theorem openPerturbed_zero (n : ℕ) :
    openPerturbed n 0 = singletHamiltonian n := by simp [openPerturbed]

theorem eigenvalueIncreasing_monotone (n : ℕ) (t : ℝ) :
    Monotone (eigenvalueIncreasing n t) := by
  intro i j hij
  exact (openPerturbed_symmetric n t).eigenvalues_antitone (state_count n)
    (Fin.rev_le_rev.mpr hij)

theorem singletHamiltonian_expectation (n : ℕ) (v : Hilbert (n+2)) :
    (⟪v, singletHamiltonian n v⟫_ℂ).re =
      ∑ i : Fin (n+1), l2 (singlet i (WithLp.ofLp v)) ^ 2 := by
  change (⟪v, WithLp.toLp 2 (hamiltonian (WithLp.ofLp v))⟫_ℂ).re = _
  rw [← WithLp.toLp_ofLp 2 v, ← pairing_inner, WithLp.ofLp_toLp]
  simp only [hamiltonian, pair_sum, Complex.re_sum, singlet_diagonal_pairing]

theorem eigenvalueIncreasing_zero_nonneg (n : ℕ) (i : Fin (3 ^ (n+2))) :
    0 ≤ eigenvalueIncreasing n 0 i := by
  apply eigenvalue_nonneg_of_nonneg
    ((openPerturbed_symmetric n 0).hasEigenvalue_eigenvalues (state_count n) i.rev)
  intro v
  change 0 ≤ (⟪v, openPerturbed n 0 v⟫_ℂ).re
  rw [openPerturbed_zero, singletHamiltonian_expectation]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eigenvalueIncreasing_zero_card (n : ℕ) :
    (Finset.univ.filter fun i => eigenvalueIncreasing n 0 i = 0).card = groundDimension n := by
  classical
  let h := openPerturbed_symmetric n 0
  calc
    _ = (Finset.univ.filter fun j => h.eigenvalues (state_count n) j = (0 : ℂ)).card := by
      apply Finset.card_equiv Fin.revPerm
      intro i
      simp [eigenvalueIncreasing]
    _ = Module.finrank ℂ (Module.End.eigenspace (openPerturbed n 0) 0) :=
      h.card_filter_eigenvalues_eq (state_count n) 0
    _ = groundDimension n := by
      rw [openPerturbed_zero,
        Module.End.eigenspace_zero, singletHamiltonian_ker, groundDimension]

/-- The Hilbert-space eigenvalue condition transported to the original state functions. -/
theorem singletHamiltonian_hasEigenvalue_iff (n : ℕ) (e : ℝ) :
    Module.End.HasEigenvalue (singletHamiltonian n) (e : ℂ) ↔
      ∃ v : State (n+2), v ≠ 0 ∧ hamiltonian v = (e : ℂ) • v := by
  constructor
  · intro he
    obtain ⟨v, hv, hne⟩ := he.exists_hasEigenvector
    have happly := Module.End.mem_eigenspace_iff.mp hv
    exact ⟨WithLp.ofLp v, by simpa using hne, congrArg WithLp.ofLp happly⟩
  · rintro ⟨v, hne, hv⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, by simpa using hne⟩
    exact (congrArg (WithLp.toLp 2) hv).trans (WithLp.toLp_smul _ _ _)

theorem eigenvalueIncreasing_zero_attains_iff (n : ℕ) (e : ℝ) :
    (∃ i, eigenvalueIncreasing n 0 i = e) ↔
      ∃ v : State (n+2), v ≠ 0 ∧ hamiltonian v = (e : ℂ) • v := by
  rw [← singletHamiltonian_hasEigenvalue_iff, ← openPerturbed_zero]
  let h := openPerturbed_symmetric n 0
  constructor
  · rintro ⟨i, rfl⟩
    exact h.hasEigenvalue_eigenvalues (state_count n) i.rev
  · intro he
    obtain ⟨i, hi⟩ := h.exists_eigenvalues_eq (state_count n) he
    refine ⟨i.rev, ?_⟩
    exact_mod_cast (show h.eigenvalues (state_count n) i.rev.rev = (e : ℂ) by simpa using hi)

/-- In increasing order, the kernel occupies exactly the initial segment. -/
theorem eigenvalueIncreasing_zero_eq_zero_iff (n : ℕ) (i : Fin (3 ^ (n+2))) :
    eigenvalueIncreasing n 0 i = 0 ↔ i.val < groundDimension n := by
  classical
  have hmono := eigenvalueIncreasing_monotone n 0
  have hcard := eigenvalueIncreasing_zero_card n
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆
        Finset.univ.filter (fun j => eigenvalueIncreasing n 0 j = 0) := by
      intro j hj
      have hle := hmono (Finset.mem_Iic.mp hj)
      rw [hi] at hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hle (eigenvalueIncreasing_zero_nonneg n j)⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic, hcard] at hc
    omega
  · intro hi
    by_contra hz
    have hpos := lt_of_le_of_ne (eigenvalueIncreasing_zero_nonneg n i) (Ne.symm hz)
    have hsub : Finset.univ.filter (fun j => eigenvalueIncreasing n 0 j = 0) ⊆
        Finset.Iio i := by
      intro j hj
      have hjz := (Finset.mem_filter.mp hj).2
      apply Finset.mem_Iio.mpr
      by_contra! hle
      have hleEigen := hmono hle
      rw [hjz] at hleEigen
      exact hpos.not_ge hleEigen
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iio, hcard] at hc
    omega

theorem lowerEndpoint_zero (n : ℕ) : lowerEndpoint n 0 = 0 := by
  have hv := groundDimension_valid n
  have hlt : groundDimension n - 1 < 3 ^ (n+2) := by omega
  rw [lowerEndpoint, eigenvalueAt, dite_eq_left hlt]
  exact (eigenvalueIncreasing_zero_eq_zero_iff n ⟨_, hlt⟩).mpr (by dsimp; omega)

theorem upperEndpoint_zero (n : ℕ) : upperEndpoint n 0 = gap (n+2) := by
  let i : Fin (3 ^ (n+2)) := ⟨groundDimension n, (groundDimension_valid n).2⟩
  have hi : upperEndpoint n 0 = eigenvalueIncreasing n 0 i := by
    rw [upperEndpoint, eigenvalueAt, dite_eq_left i.isLt]
  rw [hi]
  have hpos : 0 < eigenvalueIncreasing n 0 i := by
    apply lt_of_le_of_ne (eigenvalueIncreasing_zero_nonneg n i)
    exact Ne.symm (fun h => (Nat.lt_irrefl _)
      ((eigenvalueIncreasing_zero_eq_zero_iff n i).mp h))
  have hleast := gap_is_least_positive n
  refine le_antisymm ?_ (hleast.2 ⟨hpos, (eigenvalueIncreasing_zero_attains_iff n _).mp ⟨i, rfl⟩⟩)
  obtain ⟨j, hj⟩ := (eigenvalueIncreasing_zero_attains_iff n _).mpr hleast.1.2
  have hij : i ≤ j := by
    by_contra! hji
    have hjz := (eigenvalueIncreasing_zero_eq_zero_iff n j).mpr hji
    exact hleast.1.1.ne' (hj.symm.trans hjz)
  rw [← hj]
  exact eigenvalueIncreasing_monotone n 0 hij

theorem sourceSlopeQuotient_eq (n : ℕ) (t : ℝ) :
    sourceSlopeQuotient n t = (upperEndpoint n t - lowerEndpoint n t - gap (n+2)) / t := by
  simp [sourceSlopeQuotient, gapSlopeQuotient, upperEndpoint_zero, lowerEndpoint_zero]


end
end FN27269

end

section

open scoped BigOperators InnerProductSpace ComplexConjugate
open Finset

namespace FN27269
noncomputable section

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {N : ℕ} {A : E →ₗ[ℂ] E}

def sortedBasis (hA : A.IsSymmetric) (hd : Module.finrank ℂ E = N) :
    OrthonormalBasis (Fin N) ℂ E :=
  (hA.eigenvectorBasis hd).reindex Fin.revPerm

def sortedValue (hA : A.IsSymmetric) (hd : Module.finrank ℂ E = N) (i : Fin N) : ℝ :=
  hA.eigenvalues hd i.rev

theorem sortedValue_monotone (hA : A.IsSymmetric) (hd : Module.finrank ℂ E = N) :
    Monotone (sortedValue hA hd) :=
  fun _ _ hij => hA.eigenvalues_antitone hd (Fin.rev_le_rev.mpr hij)

theorem sortedBasis_apply (hA : A.IsSymmetric) (hd : Module.finrank ℂ E = N) (i : Fin N) :
    A (sortedBasis hA hd i) = (sortedValue hA hd i : ℂ) • sortedBasis hA hd i := by
  simp [sortedBasis, sortedValue, OrthonormalBasis.reindex_apply]

theorem sorted_form_eq_sum (hA : A.IsSymmetric) (hd : Module.finrank ℂ E = N) (v : E) :
    (⟪v, A v⟫_ℂ).re = ∑ i, sortedValue hA hd i * ‖(sortedBasis hA hd).repr v i‖ ^ 2 := by
  let b := sortedBasis hA hd
  have hv : (⟪v, A v⟫_ℂ).re = (⟪v, A (∑ i, b.repr v i • b i)⟫_ℂ).re := by
    rw [b.sum_repr]
  rw [hv, map_sum, inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : A (b i) = (sortedValue hA hd i : ℂ) • b i := sortedBasis_apply hA hd i
  rw [map_smul, he, inner_smul_right, inner_smul_right,
    ← inner_conj_symm (𝕜 := ℂ) v (b i), ← b.repr_apply_apply]
  rw [← mul_assoc, mul_comm (b.repr v i), mul_assoc, Complex.mul_conj]
  rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private def basisSpan (b : OrthonormalBasis (Fin N) ℂ E) (s : Finset (Fin N)) :
    Submodule ℂ E := Submodule.span ℂ (b '' (s : Set (Fin N)))

omit [FiniteDimensional ℂ E] in
private theorem basisSpan_finrank (b : OrthonormalBasis (Fin N) ℂ E) (s : Finset (Fin N)) :
    Module.finrank ℂ (basisSpan b s) = s.card := by
  have hr : Set.range (fun i : s => b i) = b '' (s : Set (Fin N)) := by
    ext v
    simp
  rw [basisSpan, ← hr, finrank_span_eq_card]
  · exact Fintype.card_coe s
  · exact b.toBasis.linearIndependent.comp _ Subtype.val_injective

omit [FiniteDimensional ℂ E] in
private theorem basisSpan_repr_zero (b : OrthonormalBasis (Fin N) ℂ E) (s : Finset (Fin N))
    {v : E} (hv : v ∈ basisSpan b s) {i : Fin N} (hi : i ∉ s) : b.repr v i = 0 := by
  have h := b.toBasis.mem_span_image.mp (show v ∈ Submodule.span ℂ (b.toBasis '' (s : Set (Fin N))) from hv)
  rw [← b.coe_toBasis_repr_apply]
  by_contra hne
  exact hi (h (Finsupp.mem_support_iff.mpr hne))

omit [FiniteDimensional ℂ E] in
private theorem norm_sq_sum (b : OrthonormalBasis (Fin N) ℂ E) (v : E) :
    ‖v‖ ^ 2 = ∑ i, ‖b.repr v i‖ ^ 2 := by
  rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]

private theorem exists_common_nonzero (S T : Submodule ℂ E)
    (h : Module.finrank ℂ E < Module.finrank ℂ S + Module.finrank ℂ T) :
    ∃ v : E, v ∈ S ∧ v ∈ T ∧ v ≠ 0 := by
  have hdim := S.finrank_sup_add_finrank_inf_eq T
  have hle := Submodule.finrank_le (S ⊔ T)
  have hp : 0 < Module.finrank ℂ (S ⊓ T : Submodule ℂ E) := by omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  exact ⟨v.val, v.property.1, v.property.2, fun hz => hv (Subtype.ext hz)⟩

/-- A Rayleigh upper bound on a subspace of dimension at least i+1 bounds the i-th increasing eigenvalue. -/
theorem sortedValue_le_of_subspace (hA : A.IsSymmetric) (hd : Module.finrank ℂ E = N)
    (i : Fin N) (S : Submodule ℂ E) (hS : i.val < Module.finrank ℂ S) (c : ℝ)
    (hbound : ∀ v ∈ S, (⟪v, A v⟫_ℂ).re ≤ c * ‖v‖ ^ 2) :
    sortedValue hA hd i ≤ c := by
  let b := sortedBasis hA hd
  let T := basisSpan b (Ici i)
  have hT : Module.finrank ℂ T = N - i.val := by
    change Module.finrank ℂ (basisSpan b (Ici i)) = _
    rw [basisSpan_finrank, Fin.card_Ici]
  obtain ⟨v, hvS, hvT, hne⟩ := exists_common_nonzero S T (by rw [hd, hT]; have := i.isLt; omega)
  have hv := hbound v hvS
  have hv' : sortedValue hA hd i * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re := by
    rw [norm_sq_sum b v, sorted_form_eq_sum hA hd, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ Ici i
    · exact mul_le_mul_of_nonneg_right (sortedValue_monotone hA hd (mem_Ici.mp hj)) (sq_nonneg _)
    · have hz := basisSpan_repr_zero b (Ici i) hvT hj
      change sortedValue hA hd i * ‖b.repr v j‖ ^ 2 ≤ sortedValue hA hd j * ‖b.repr v j‖ ^ 2
      simp [hz]
  exact le_of_mul_le_mul_right (hv'.trans hv) (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- A Rayleigh lower bound on a subspace of dimension at least N-i bounds the i-th increasing eigenvalue. -/
theorem le_sortedValue_of_subspace (hA : A.IsSymmetric) (hd : Module.finrank ℂ E = N)
    (i : Fin N) (S : Submodule ℂ E) (hS : N - i.val ≤ Module.finrank ℂ S) (c : ℝ)
    (hbound : ∀ v ∈ S, c * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re) :
    c ≤ sortedValue hA hd i := by
  let b := sortedBasis hA hd
  let T := basisSpan b (Iic i)
  have hT : Module.finrank ℂ T = i.val + 1 := by
    change Module.finrank ℂ (basisSpan b (Iic i)) = _
    rw [basisSpan_finrank, Fin.card_Iic]
  obtain ⟨v, hvS, hvT, hne⟩ := exists_common_nonzero S T (by rw [hd, hT]; omega)
  have hv := hbound v hvS
  have hv' : (⟪v, A v⟫_ℂ).re ≤ sortedValue hA hd i * ‖v‖ ^ 2 := by
    rw [norm_sq_sum b v, sorted_form_eq_sum hA hd, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ Iic i
    · exact mul_le_mul_of_nonneg_right (sortedValue_monotone hA hd (mem_Iic.mp hj)) (sq_nonneg _)
    · have hz := basisSpan_repr_zero b (Iic i) hvT hj
      change sortedValue hA hd j * ‖b.repr v j‖ ^ 2 ≤ sortedValue hA hd i * ‖b.repr v j‖ ^ 2
      simp [hz]
  exact le_of_mul_le_mul_right (hv.trans hv') (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- A uniform additive Rayleigh comparison gives the same ordered eigenvalue comparison. -/
theorem sortedValue_le_add_of_form_le {B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hd : Module.finrank ℂ E = N)
    (i : Fin N) (c : ℝ)
    (hbound : ∀ v, (⟪v, A v⟫_ℂ).re ≤ (⟪v, B v⟫_ℂ).re + c * ‖v‖ ^ 2) :
    sortedValue hA hd i ≤ sortedValue hB hd i + c := by
  let b := sortedBasis hB hd
  let S := basisSpan b (Iic i)
  have hS : i.val < Module.finrank ℂ S := by
    change i.val < Module.finrank ℂ (basisSpan b (Iic i))
    rw [basisSpan_finrank, Fin.card_Iic]
    omega
  apply sortedValue_le_of_subspace hA hd i S hS
  intro v hv
  have hRayleigh : (⟪v, B v⟫_ℂ).re ≤ sortedValue hB hd i * ‖v‖ ^ 2 := by
    rw [norm_sq_sum b v, sorted_form_eq_sum hB hd, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ Iic i
    · exact mul_le_mul_of_nonneg_right (sortedValue_monotone hB hd (mem_Iic.mp hj)) (sq_nonneg _)
    · have hz := basisSpan_repr_zero b (Iic i) hv hj
      change sortedValue hB hd j * ‖b.repr v j‖ ^ 2 ≤ sortedValue hB hd i * ‖b.repr v j‖ ^ 2
      simp [hz]
  rw [add_mul]
  exact (hbound v).trans (by linarith only [hRayleigh])

end


end
end FN27269

end

section

open scoped BigOperators InnerProductSpace
open Filter Set Topology Asymptotics

namespace FN27269
noncomputable section

private theorem triplet_pairing_bounds (i : Fin (n+1)) (v : State (n+2)) :
    0 ≤ (pairing v (triplet i v)).re ∧ (pairing v (triplet i v)).re ≤ l2 v ^ 2 := by
  have hswap : swap i (swap i v) = v := by
    funext w
    simp [swap, swapWord_involutive]
  have hsq : l2 (swap i v)^2 = l2 v^2 := by
    rw [l2_sq, l2_sq, pairing_swap, hswap]
  have hnorm : l2 (swap i v) = l2 v :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hpair : ‖pairing v (swap i v)‖ ≤ l2 v ^ 2 := by
    rw [pairing_inner]
    calc
      _ ≤ l2 v * l2 (swap i v) := norm_inner_le_norm _ _
      _ = _ := by rw [hnorm, pow_two]
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hpair))
  have hform : (pairing v (triplet i v)).re =
      (l2 v ^ 2 - (pairing v (swap i v)).re) / 2 := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [triplet, pair_scale, pair_sub, hhalf, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, ← l2_sq]
    ring
  constructor <;> linarith only [hform, hre.1, hre.2]

theorem tripletMap_expectation_bounds (n : ℕ) (v : Hilbert (n+2)) :
    0 ≤ (⟪v, tripletMap (n+2) v⟫_ℂ).re ∧
    (⟪v, tripletMap (n+2) v⟫_ℂ).re ≤ (n+1 : ℝ) * ‖v‖ ^ 2 := by
  obtain ⟨w, rfl⟩ := (WithLp.equiv 2 (State (n+2))).symm.surjective v
  change 0 ≤ (⟪WithLp.toLp 2 w, WithLp.toLp 2 (tripletSum (n+2) w)⟫_ℂ).re ∧
    (⟪WithLp.toLp 2 w, WithLp.toLp 2 (tripletSum (n+2) w)⟫_ℂ).re ≤ (n+1 : ℝ) * l2 w ^ 2
  simp only [← pairing_inner, tripletSum, pair_sum, Complex.re_sum]
  refine ⟨Finset.sum_nonneg (fun i _ => (triplet_pairing_bounds i w).1), ?_⟩
  calc
    _ ≤ ∑ _i : Fin (n+1), l2 w ^ 2 :=
      Finset.sum_le_sum (fun i _ => (triplet_pairing_bounds i w).2)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem polarized_indicator (m : ℕ) (w : Word m) :
    polarized m w = if w = (fun _ => 2) then 1 else 0 := by
  classical
  induction m with
  | zero =>
    have hw : w = (fun _ => 2) := Subsingleton.elim _ _
    simp [polarized, hw]
  | succ m ih =>
    have he : w = (fun _ => 2) ↔ w 0 = 2 ∧ Fin.tail w = (fun _ => 2) := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases h0 (fun j => congrFun ht j) i
    simp only [polarized, ih, he]
    split_ifs <;> simp_all

private theorem swapWord_polarized (i : Fin (n+1)) :
    swapWord i (fun _ => 2) = fun _ => 2 := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [swapWord_zero]
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    exact Fin.cases rfl (fun _ => rfl) j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [swapWord_zero]
      funext k
      refine Fin.cases rfl (fun j => ?_) k
      exact Fin.cases rfl (fun _ => rfl) j
    · simp only [swapWord_succ, show Fin.tail (fun _ : Fin (n+3) => (2 : Spin)) =
          (fun _ => 2) from rfl, ih]
      funext k
      exact Fin.cases rfl (fun _ => rfl) k

private theorem triplet_polarized (i : Fin (n+1)) : triplet i (polarized (n+2)) = 0 := by
  classical
  have he : swap i (polarized (n+2)) = polarized (n+2) := by
    funext w
    have hword : swapWord i w = (fun _ => 2) ↔ w = (fun _ => 2) := by
      constructor
      · intro hw
        have h := congrArg (swapWord i) hw
        rw [swapWord_involutive, swapWord_polarized] at h
        exact h
      · rintro rfl
        exact swapWord_polarized i
    rw [show swap i (polarized (n+2)) w = polarized (n+2) (swapWord i w) from rfl,
      polarized_indicator, polarized_indicator]
    simp only [hword]
  simp [triplet, he]

theorem openPerturbed_hasEigenvalue_zero (n : ℕ) (t : ℝ) :
    Module.End.HasEigenvalue (openPerturbed n t) (0 : ℂ) := by
  let v : Hilbert (n+2) := WithLp.toLp 2 (polarized (n+2))
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · have hvH : singletHamiltonian n v = 0 :=
      LinearMap.mem_ker.mp (by
        rw [singletHamiltonian_ker, mem_groundSpace_iff]
        exact polarized_ground _)
    have hvT : tripletMap (n+2) v = 0 := by
      change WithLp.toLp 2 (tripletSum (n+2) (polarized (n+2))) = 0
      simp [tripletSum, triplet_polarized]
    simp [openPerturbed, hvH, hvT]
  · intro hv
    have h := congrArg (fun x : Hilbert (n+2) => WithLp.ofLp x (fun _ => 2)) hv
    change polarized (n+2) (fun _ => 2) = 0 at h
    simp [polarized_indicator] at h

private theorem expectation_openPerturbed (n : ℕ) (t : ℝ) (v : Hilbert (n+2)) :
    (⟪v, openPerturbed n t v⟫_ℂ).re =
      (⟪v, singletHamiltonian n v⟫_ℂ).re - t * (⟪v, tripletMap (n+2) v⟫_ℂ).re := by
  change (⟪v, singletHamiltonian n v - (t : ℂ) • tripletMap (n+2) v⟫_ℂ).re = _
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem lowerEndpoint_eq_zero_of_nonneg_of_lt (n : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (hsmall : t * (n+1 : ℝ) < gap (n+2)) : lowerEndpoint n t = 0 := by
  let N := 3 ^ (n+2)
  have hd : Module.finrank ℂ (Hilbert (n+2)) = N := by simp [N, Hilbert]
  have hdim := groundDimension_valid n
  let lo : Fin N := ⟨groundDimension n - 1, by dsimp [N]; omega⟩
  let hi : Fin N := ⟨groundDimension n, hdim.2⟩
  have hlo (s : ℝ) : lowerEndpoint n s = sortedValue (openPerturbed_symmetric n s) hd lo := by
    rw [lowerEndpoint, eigenvalueAt, dite_eq_left lo.isLt]
    rfl
  have hhi (s : ℝ) : upperEndpoint n s = sortedValue (openPerturbed_symmetric n s) hd hi := by
    rw [upperEndpoint, eigenvalueAt, dite_eq_left hi.isLt]
    rfl
  have hlow := sortedValue_le_add_of_form_le (openPerturbed_symmetric n t)
    (openPerturbed_symmetric n 0) hd lo 0 (by
      intro v
      rw [expectation_openPerturbed, openPerturbed_zero, zero_mul, add_zero]
      exact sub_le_self _ (mul_nonneg ht (tripletMap_expectation_bounds n v).1))
  rw [← hlo, ← hlo, lowerEndpoint_zero, add_zero] at hlow
  have hupp := sortedValue_le_add_of_form_le (openPerturbed_symmetric n 0)
    (openPerturbed_symmetric n t) hd hi (t * (n+1 : ℝ)) (by
      intro v
      rw [openPerturbed_zero, expectation_openPerturbed, mul_assoc]
      linarith only [mul_le_mul_of_nonneg_left (tripletMap_expectation_bounds n v).2 ht])
  rw [← hhi, ← hhi, upperEndpoint_zero] at hupp
  have hpos : 0 < upperEndpoint n t := by linarith only [hupp, hsmall]
  obtain ⟨j, hj⟩ := (openPerturbed_symmetric n t).exists_eigenvalues_eq hd
    (openPerturbed_hasEigenvalue_zero n t)
  have hz : sortedValue (openPerturbed_symmetric n t) hd j.rev = 0 := by
    unfold sortedValue
    rw [Fin.rev_rev]
    have hc : ((openPerturbed_symmetric n t).eigenvalues hd j : ℂ) = 0 := hj
    simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re hc
  have hjhi : j.rev < hi := by
    by_contra! hh
    have hle := sortedValue_monotone (openPerturbed_symmetric n t) hd hh
    rw [← hhi, hz] at hle
    exact hpos.not_ge hle
  have hjlo : j.rev ≤ lo := by
    change j.rev.val < groundDimension n at hjhi
    change j.rev.val ≤ groundDimension n - 1
    omega
  have hle := sortedValue_monotone (openPerturbed_symmetric n t) hd hjlo
  rw [hz, ← hlo] at hle
  exact le_antisymm hlow hle

theorem lowerEndpoint_right_expansion (n : ℕ) :
    (fun t => lowerEndpoint n t - lowerEndpoint n 0) =o[𝓝[>] (0:ℝ)] fun t => t := by
  have hg := (gap_is_least_positive n).1.1
  have hn : 0 < (n+1 : ℝ) := by positivity
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, t < gap (n+2) / (n+1 : ℝ) :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (div_pos hg hn))
  have heq : (fun t => lowerEndpoint n t - lowerEndpoint n 0) =ᶠ[𝓝[>] (0:ℝ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0), hnear] with t ht hlt
    rw [lowerEndpoint_zero, lowerEndpoint_eq_zero_of_nonneg_of_lt n t ht.le ((lt_div_iff₀ hn).mp hlt),
      sub_zero]
  exact (isLittleO_zero _ _).congr' heq.symm EventuallyEq.rfl


end
end FN27269

end
