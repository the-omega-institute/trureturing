/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/ProjectorMixing
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/ProjectorMixing
   mirror-E: none(waiver:symbolic-identities-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Algebra.MatrixExponential]
   utility: none
   digest: Cosine moments suffice for entrywise uniform average mixing on paths. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.Projectors
import D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse
import D5.S3.Quantum.Dynamics.EnergyEigenstateStationarity
import D5.S3.QuantumBounds.ReferenceFrame.TopEigenspace
import Mathlib.Tactic

/-! Finite-law sufficiency in Viren, arXiv:2612.12347v1, Proposition 2.5. -/

set_option autoImplicit false

open Matrix NormedSpace
open scoped BigOperators Matrix

namespace D5.S3.Quantum.Dynamics.PathUniformMixing

open PrimePowerRelations (PathIndex frequency)
open D5.S3.QuantumBounds.ReferenceFrame.TopEigenspace
open D5.S3.Quantum.Dynamics.EnergyEigenstateStationarity (exp_mulVec_of_eigenvector)

noncomputable section

variable {N : ℕ}

/-- The eigenvalue at zero-based mode index `r`, with one-based label `r.val + 1`. -/
def eigenvalue (r : Fin N) : ℝ :=
  2 * Real.cos (((r.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1))

/-- The positive-sign continuous-time propagator of the actual path adjacency. -/
def walk (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  exp (((t : ℂ) * Complex.I) • (SimpleGraph.pathGraph N).adjMatrix ℂ)

/-- The entrywise squared modulus of the path propagator. -/
def mixingMatrix (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun u v => Complex.normSq (walk N t u v)

private theorem sine_eq_mode (r u : Fin N) : sine r u = sineMode N (r.val + 1) u := by
  unfold sine sineMode modeAngle pathLabel
  push_cast
  congr 1
  ring

private theorem path_left_sum (f : Fin N → ℂ) (u : Fin N) :
    (∑ j : Fin N, if j.val + 1 = u.val then f j else 0) =
      if _h : 0 < u.val then f ⟨u.val - 1, lt_of_le_of_lt (Nat.sub_le ..) u.isLt⟩ else 0 := by
  by_cases h : 0 < u.val
  · let v : Fin N := ⟨u.val - 1, lt_of_le_of_lt (Nat.sub_le ..) u.isLt⟩
    have hv (j : Fin N) : j.val + 1 = u.val ↔ j = v := by
      rw [Fin.ext_iff]
      dsimp [v]
      omega
    simp [h, hv, v]
  · have hv (j : Fin N) : j.val + 1 ≠ u.val := by omega
    simp [h, hv]

private theorem path_right_sum (f : Fin N → ℂ) (u : Fin N) :
    (∑ j : Fin N, if u.val + 1 = j.val then f j else 0) =
      if h : u.val + 1 < N then f ⟨u.val + 1, h⟩ else 0 := by
  by_cases h : u.val + 1 < N
  · let v : Fin N := ⟨u.val + 1, h⟩
    have hv (j : Fin N) : u.val + 1 = j.val ↔ j = v := by
      rw [Fin.ext_iff]
      exact eq_comm
    simp [h, hv, v]
  · have hv (j : Fin N) : u.val + 1 ≠ j.val := by have := j.isLt; omega
    simp [h, hv]

private theorem path_adj_apply (f : Fin N → ℂ) (u : Fin N) :
    ((SimpleGraph.pathGraph N).adjMatrix ℂ *ᵥ f) u =
      (if _h : 0 < u.val then f ⟨u.val - 1, lt_of_le_of_lt (Nat.sub_le ..) u.isLt⟩ else 0) +
      (if h : u.val + 1 < N then f ⟨u.val + 1, h⟩ else 0) := by
  rw [← path_left_sum, ← path_right_sum, ← Finset.sum_add_distrib]
  simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hl : j.val + 1 = u.val <;> by_cases hr : u.val + 1 = j.val
  · omega
  all_goals simp [hl, hr]

private def sineVec (r : Fin N) : Fin N → ℂ := fun u => (sine r u : ℂ)

private theorem sine_eigenvector (r : Fin N) :
    (SimpleGraph.pathGraph N).adjMatrix ℂ *ᵥ sineVec r = (eigenvalue r : ℂ) • sineVec r := by
  ext u
  rw [path_adj_apply]
  have h := sine_mode_eigenvector N (r.val + 1) u
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  simp only [sineVec, sine_eq_mode, Pi.smul_apply, smul_eq_mul]
  unfold nearestNeighborAverage at hc
  have he : eigenvalue r = 2 * Real.cos (modeAngle N (r.val + 1)) := by
    simp [eigenvalue, modeAngle]
  rw [he]
  push_cast at hc ⊢
  by_cases hl : 0 < u.val <;> by_cases hr : u.val + 1 < N <;>
    simp only [hl, hr, dite_true, dite_false, Complex.ofReal_zero] at hc ⊢ <;>
    linear_combination 2 * hc

open scoped Matrix.Norms.L2Operator in
private theorem walk_mulVec (r : Fin N) (t : ℝ) :
    walk N t *ᵥ sineVec r =
      Complex.exp (((t : ℂ) * Complex.I) * (eigenvalue r : ℂ)) • sineVec r := by
  unfold walk
  apply exp_mulVec_of_eigenvector
  rw [smul_mulVec, sine_eigenvector, smul_smul]

private theorem cast_sum_projectors (u v : Fin N) :
    (∑ r : Fin N, (projector r u v : ℂ)) = if u = v then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v) (sum_projectors N)
  change (∑ r : Fin N, projector r) u v = _ at h
  simp only [Matrix.sum_apply, Matrix.one_apply] at h
  rw [← Complex.ofReal_sum, h]
  split_ifs <;> simp

private theorem walk_entry (t : ℝ) (u v : Fin N) :
    walk N t u v = ∑ r : Fin N, Complex.exp (((t : ℂ) * Complex.I) * (eigenvalue r : ℂ)) *
      (projector r u v : ℂ) := by
  calc
    walk N t u v = ∑ j : Fin N, walk N t u j * (if j = v then 1 else 0) := by simp
    _ = ∑ j : Fin N, walk N t u j * ∑ r : Fin N, (projector r j v : ℂ) := by
      simp_rw [cast_sum_projectors]
    _ = ∑ r : Fin N, ∑ j : Fin N, walk N t u j * (projector r j v : ℂ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      have h := congrFun (walk_mulVec r t) u
      simp only [mulVec, dotProduct, sineVec, Pi.smul_apply, smul_eq_mul] at h
      unfold projector
      push_cast
      calc
        _ = (∑ j : Fin N, walk N t u j * (sine r j : ℂ)) *
            ((2 / ((N : ℂ) + 1)) * (sine r v : ℂ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [h]; ring

private theorem phase_entry (t : ℝ) (r u v : Fin N) :
    Complex.exp (((t : ℂ) * Complex.I) * (eigenvalue r : ℂ)) * (projector r u v : ℂ) =
      ((Real.cos (t * eigenvalue r) : ℂ) + (Real.sin (t * eigenvalue r) : ℂ) * Complex.I) *
        (projector r u v : ℂ) := by
  rw [show (t : ℂ) * Complex.I * (eigenvalue r : ℂ) = ((t * eigenvalue r : ℝ) : ℂ) *
    Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem mixing_expansion (t : ℝ) (u v : Fin N) :
    mixingMatrix N t u v = ∑ r : Fin N, ∑ s : Fin N,
      Real.cos ((eigenvalue r - eigenvalue s) * t) * (projector r u v * projector s u v) := by
  change Complex.normSq (walk N t u v) = _
  rw [Complex.normSq_apply, walk_entry]
  simp_rw [phase_entry]
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_add, add_zero, sub_zero, mul_one]
  simp only [Fintype.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [show (eigenvalue r - eigenvalue s) * t = t * eigenvalue r - t * eigenvalue s by ring,
    Real.cos_sub]
  ring

/-- The prescribed moment, using parity of the zero-based mode indices. -/
def targetMoment (r s : Fin N) : ℝ :=
  if r = s then 1 else if r.val % 2 = s.val % 2 then -(1 / (N : ℝ)) else 0

private theorem target_decomposition (hN : (N : ℝ) ≠ 0) (r s : Fin N) :
    targetMoment r s = (((N : ℝ) + 1) / N) * (if r = s then 1 else 0) -
      (1 + modeSign r * modeSign s) / (2 * N) := by
  have hr : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
  have hs : s.val % 2 = 0 ∨ s.val % 2 = 1 := by omega
  by_cases he : r = s
  · subst s
    rcases hr with hr | hr <;>
      simp [targetMoment, modeSign, neg_one_pow_eq_pow_mod_two r.val, hr] <;>
      field_simp <;> ring
  · rcases hr with hr | hr <;> rcases hs with hs | hs <;>
      simp [targetMoment, he, modeSign, neg_one_pow_eq_pow_mod_two r.val,
        neg_one_pow_eq_pow_mod_two s.val, hr, hs] <;> ring

private theorem sum_target (hN : (N : ℝ) ≠ 0) (u v : Fin N) :
    (∑ r : Fin N, ∑ s : Fin N, targetMoment r s * (projector r u v * projector s u v)) =
      1 / (N : ℝ) := by
  let p : Fin N → ℝ := fun r => projector r u v
  have hi := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v) (sum_projectors N)
  change (∑ r : Fin N, projector r) u v = _ at hi
  have hr := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v) (sum_signed_projectors N)
  change (∑ r : Fin N, modeSign r • projector r) u v = _ at hr
  have hd := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u v)
    (sum_hadamard_sq_projectors N)
  change (∑ r : Fin N, projector r ⊙ projector r) u v = _ at hd
  simp only [Matrix.sum_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.hadamard_apply, ← pow_two, allOnes, reversal] at hi hr hd
  change (∑ r : Fin N, ∑ s : Fin N, targetMoment r s * (p r * p s)) = 1 / (N : ℝ)
  have hdiag :
      (∑ r : Fin N, ∑ s : Fin N, (if r = s then (1 : ℝ) else 0) * p r * p s) =
        ∑ r : Fin N, (p r) ^ 2 := by
    apply Finset.sum_congr rfl
    intro r _
    simp_rw [ite_mul, one_mul, zero_mul]
    simp [pow_two]
  calc
    _ = ∑ r : Fin N, ∑ s : Fin N,
        ((((N : ℝ) + 1) / N) * ((if r = s then 1 else 0) * p r * p s) -
          (p r * p s + (modeSign r * p r) * (modeSign s * p s)) / (2 * N)) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      rw [target_decomposition hN]
      ring
    _ = (((N : ℝ) + 1) / N) * (∑ r : Fin N, (p r) ^ 2) -
        ((∑ r : Fin N, p r) ^ 2 + (∑ r : Fin N, modeSign r * p r) ^ 2) / (2 * N) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_add_distrib, hdiag, ← Finset.sum_mul, ← pow_two]
    _ = _ := by
      dsimp only [p]
      rw [hi, hr, hd]
      have hq : (N : ℝ) + 1 ≠ 0 := by positivity
      split_ifs <;> field_simp <;> ring

/-- The full ordered-pair moments imply uniform mixing at every vertex pair. -/
theorem uniform_average_mixing_of_moments {k : ℕ} (t w : Fin k → ℝ)
    (hm : ∀ r s : Fin N, (∑ j, w j * Real.cos ((eigenvalue r - eigenvalue s) * t j)) =
      targetMoment r s) (u v : Fin N) :
    (∑ j, w j * mixingMatrix N (t j) u v) = 1 / (N : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt))
  calc
    _ = ∑ j : Fin k, ∑ r : Fin N, ∑ s : Fin N,
        (w j * Real.cos ((eigenvalue r - eigenvalue s) * t j)) *
          (projector r u v * projector s u v) := by
      simp_rw [mixing_expansion, Finset.mul_sum, mul_assoc]
    _ = ∑ r : Fin N, ∑ s : Fin N, ∑ j : Fin k,
        (w j * Real.cos ((eigenvalue r - eigenvalue s) * t j)) *
          (projector r u v * projector s u v) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_mul, hm]
      exact sum_target hN u v

private theorem path_index_bounds (i : PathIndex (N + 1)) : 1 ≤ i.val ∧ i.val ≤ (N + 1) / 2 :=
  Finset.mem_Icc.mp i.property

/-- The mode of one-based index `2i`. -/
def evenMode (hN : Even N) (i : PathIndex (N + 1)) : Fin N :=
  ⟨2 * i.val - 1, by
    have := path_index_bounds i
    have := Nat.even_iff.mp hN
    omega⟩

/-- The mode of one-based index `N + 1 - 2i`. -/
def oddMode (hN : Even N) (i : PathIndex (N + 1)) : Fin N :=
  (evenMode hN i).rev

private theorem evenMode_label (hN : Even N) (i : PathIndex (N + 1)) :
    (evenMode hN i).val + 1 = 2 * i.val := by
  have := path_index_bounds i
  change 2 * i.val - 1 + 1 = 2 * i.val
  omega

private theorem oddMode_label (hN : Even N) (i : PathIndex (N + 1)) :
    (oddMode hN i).val + 1 = N + 1 - 2 * i.val := by
  have := (evenMode hN i).isLt
  rw [oddMode, Fin.val_rev]
  have := evenMode_label hN i
  omega

/-- A frequency in the even half and its reflected odd mode have opposite eigenvalues. -/
theorem paired_eigenvalues (hN : Even N) (i : PathIndex (N + 1)) :
    eigenvalue (evenMode hN i) = frequency (N + 1) i ∧
      eigenvalue (oddMode hN i) = -frequency (N + 1) i := by
  have hi := path_index_bounds i
  have hn := Nat.even_iff.mp hN
  have hq : (N : ℝ) + 1 ≠ 0 := by positivity
  have he : ((evenMode hN i).val : ℝ) + 1 = 2 * (i.val : ℝ) := by
    exact_mod_cast evenMode_label hN i
  have ho : ((oddMode hN i).val : ℝ) + 1 = (N : ℝ) + 1 - 2 * (i.val : ℝ) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) (oddMode_label hN i)
    simpa only [Nat.cast_sub (by omega : 2 * i.val ≤ N + 1), Nat.cast_add,
      Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hh
  constructor
  · simp only [eigenvalue, frequency, he, Nat.cast_add, Nat.cast_one]
    congr 2
    ring
  · simp only [eigenvalue, frequency, ho, Nat.cast_add, Nat.cast_one]
    rw [show ((N : ℝ) + 1 - 2 * (i.val : ℝ)) * Real.pi / ((N : ℝ) + 1) =
        Real.pi - 2 * Real.pi * (i.val : ℝ) / ((N : ℝ) + 1) by field_simp,
      Real.cos_pi_sub]
    ring

private theorem mode_cases (hN : Even N) (r : Fin N) :
    (∃ i, r = evenMode hN i) ∨ ∃ i, r = oddMode hN i := by
  have hr := r.isLt
  have hn := Nat.even_iff.mp hN
  by_cases hp : r.val % 2 = 1
  · let i : PathIndex (N + 1) := ⟨(r.val + 1) / 2, Finset.mem_Icc.mpr (by omega)⟩
    have hi := evenMode_label hN i
    change (evenMode hN i).val + 1 = 2 * ((r.val + 1) / 2) at hi
    exact Or.inl ⟨i, Fin.ext (by omega)⟩
  · let i : PathIndex (N + 1) := ⟨(N - r.val) / 2, Finset.mem_Icc.mpr (by omega)⟩
    have hi := oddMode_label hN i
    change (oddMode hN i).val + 1 = N + 1 - 2 * ((N - r.val) / 2) at hi
    exact Or.inr ⟨i, Fin.ext (by omega)⟩

private theorem evenMode_injective (hN : Even N) : Function.Injective (evenMode hN) := by
  intro i j h
  apply Subtype.ext
  have hi := evenMode_label hN i
  rw [h, evenMode_label] at hi
  omega

private theorem oddMode_injective (hN : Even N) : Function.Injective (oddMode hN) :=
  Fin.rev_injective.comp (evenMode_injective hN)

private theorem evenMode_mod (hN : Even N) (i : PathIndex (N + 1)) :
    (evenMode hN i).val % 2 = 1 := by
  have := evenMode_label hN i
  omega

private theorem oddMode_mod (hN : Even N) (i : PathIndex (N + 1)) :
    (oddMode hN i).val % 2 = 0 := by
  have := oddMode_label hN i
  have := Nat.even_iff.mp hN
  have := path_index_bounds i
  omega

/-- Difference and sum moments on the even half of the spectrum suffice on the whole path. -/
theorem uniform_average_mixing_of_frequency_moments (hN : Even N)
    {k : ℕ} (t w : Fin k → ℝ)
    (hdiff : ∀ i j : PathIndex (N + 1),
      (∑ a, w a * Real.cos ((frequency (N + 1) i - frequency (N + 1) j) * t a)) =
        if i = j then 1 else -(1 / (N : ℝ)))
    (hsum : ∀ i j : PathIndex (N + 1),
      (∑ a, w a * Real.cos ((frequency (N + 1) i + frequency (N + 1) j) * t a)) = 0)
    (u v : Fin N) : (∑ a, w a * mixingMatrix N (t a) u v) = 1 / (N : ℝ) := by
  apply uniform_average_mixing_of_moments t w _ u v
  intro r s
  rcases mode_cases hN r with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases mode_cases hN s with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simpa only [(paired_eigenvalues hN i).1, (paired_eigenvalues hN j).1,
      targetMoment, (evenMode_injective hN).eq_iff, evenMode_mod, ite_true] using hdiff i j
  · have hne : evenMode hN i ≠ oddMode hN j := by
      intro h
      have hi := evenMode_mod hN i
      rw [h, oddMode_mod] at hi
      omega
    simpa only [(paired_eigenvalues hN i).1, (paired_eigenvalues hN j).2, sub_neg_eq_add,
      targetMoment, hne, evenMode_mod, oddMode_mod, Nat.one_ne_zero, ite_false] using hsum i j
  · have hne : oddMode hN i ≠ evenMode hN j := by
      intro h
      have hi := oddMode_mod hN i
      rw [h, evenMode_mod] at hi
      omega
    simp only [(paired_eigenvalues hN i).2, (paired_eigenvalues hN j).1, targetMoment,
      hne, oddMode_mod, evenMode_mod, Nat.zero_ne_one, ite_false]
    simpa only [show -frequency (N + 1) i - frequency (N + 1) j =
      -(frequency (N + 1) i + frequency (N + 1) j) by ring, neg_mul, Real.cos_neg] using hsum i j
  · simp only [(paired_eigenvalues hN i).2, (paired_eigenvalues hN j).2, targetMoment,
      (oddMode_injective hN).eq_iff, oddMode_mod, ite_true]
    simpa only [show -frequency (N + 1) i - -frequency (N + 1) j =
      -(frequency (N + 1) i - frequency (N + 1) j) by ring, neg_mul, Real.cos_neg] using hdiff i j

/-- The same bounded positive law gives uniform mixing at all vertex pairs. -/
theorem exists_uniform_average_mixing_of_frequency_moments (hN : Even N)
    (hlaw : ∃ (k : ℕ) (t w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ ((N + 1) / 2) ^ 2 + 1 ∧ Function.Injective t ∧
      (∀ a, 0 < t a) ∧ (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧
      (∀ i j : PathIndex (N + 1),
        (∑ a, w a * Real.cos ((frequency (N + 1) i - frequency (N + 1) j) * t a)) =
          if i = j then 1 else -(1 / (N : ℝ))) ∧
      (∀ i j : PathIndex (N + 1),
        (∑ a, w a * Real.cos ((frequency (N + 1) i + frequency (N + 1) j) * t a)) = 0)) :
    ∃ (k : ℕ) (t w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ ((N + 1) / 2) ^ 2 + 1 ∧ Function.Injective t ∧
      (∀ a, 0 < t a) ∧ (∀ a, 0 < w a) ∧ (∑ a, w a) = 1 ∧
      ∀ u v : Fin N, (∑ a, w a * mixingMatrix N (t a) u v) = 1 / (N : ℝ) := by
  obtain ⟨k, t, w, hk, hbound, hinj, ht, hw, hn, hdiff, hsum⟩ := hlaw
  exact ⟨k, t, w, hk, hbound, hinj, ht, hw, hn,
    uniform_average_mixing_of_frequency_moments hN t w hdiff hsum⟩

end

end D5.S3.Quantum.Dynamics.PathUniformMixing
