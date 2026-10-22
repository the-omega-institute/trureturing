/- GID: D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonSector
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonSector
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full-space balanced beam-splitter one-photon antisymmetry. -/
/-
The sector identity is a prerequisite for a marginal operator bound.
No entropy or all-density channel cap is asserted here.
admission_basis: none
-/
import D5.S3.Quantum.QuantumChannels.FockAttenuator.BeamSplitter
import Mathlib.Data.Fin.Rev
noncomputable section
open scoped BigOperators InnerProductSpace ENNReal
namespace D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedOnePhotonSector
open BeamSplitter
private abbrev H := lp (fun _ : ℕ => ℂ) 2

private theorem one_photon_expansion_skew (t : ℝ) (m p q : ℕ) :
    fockExpansion t t m 1 p q = -fockExpansion t t m 1 q p := by
  let A (i : Fin (m + 1)) : ℂ :=
    ((m.choose i : ℝ) * t ^ (m + 1) / Real.sqrt (m.factorial : ℝ) : ℝ)
  let C (i j : ℕ) : ℂ :=
    (Real.sqrt (i.factorial : ℝ) * Real.sqrt (j.factorial : ℝ) : ℝ)
  let delta (a b x y : ℕ) : ℂ := if x = a ∧ y = b then 1 else 0
  have he (p q : ℕ) : fockExpansion t t m 1 p q =
      ∑ i : Fin (m + 1), A i *
        (C i (m - i + 1) * delta i (m - i + 1) q p -
          C (i + 1) (m - i) * delta (i + 1) (m - i) q p) := by
    let ev : (lp (fun _ : ℕ => H) 2) →L[ℂ] ℂ :=
      (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 q).comp
        (lp.evalCLM ℂ (fun _ : ℕ => H) 2 p)
    change ev (fockExpansion t t m 1) = _
    simp only [fockExpansion, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
    have hp : t ^ (i : ℕ) * t ^ (m - i) = t ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    have hf (a b : ℕ) : ev (fockPair a b) = delta a b q p := by
      change (lp.single (E := fun _ : ℕ => ℂ) 2 b 1 p) *
        (lp.single (E := fun _ : ℕ => ℂ) 2 a 1 q) = _
      simp only [lp.single_apply, Pi.single_apply, delta]
      split_ifs <;> simp_all
    change (∑ j : Fin 2, _) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hf]
    norm_num only [Nat.choose_zero_right, Nat.choose_self, Nat.factorial_one,
      Real.sqrt_one, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, Nat.add_zero,
      Nat.cast_one, mul_one, one_mul, zero_add, sub_zero, mul_neg, neg_mul,
      Complex.ofReal_neg]
    dsimp [A, C]
    push_cast
    have hpc := congrArg (fun x : ℝ => (x : ℂ)) hp
    push_cast at hpc
    simp only [pow_succ, Nat.add_comm 1]
    linear_combination hpc *
      ((m.choose (i : ℕ) : ℂ) * (t : ℂ) /
        (Real.sqrt (m.factorial : ℝ) : ℂ) *
        ((Real.sqrt ((i : ℕ).factorial : ℝ) : ℂ) *
          (Real.sqrt ((m - i + 1).factorial : ℝ) : ℂ) * delta i (m-i+1) q p -
          (Real.sqrt (((i : ℕ)+1).factorial : ℝ) : ℂ) *
          (Real.sqrt ((m-i).factorial : ℝ) : ℂ) * delta (i+1) (m-i) q p))
  rw [he, he, ← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  have hi : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
  have hr : ((Fin.revPerm i : Fin (m+1)) : ℕ) = m - i := by
    simp [Fin.revPerm, Fin.rev]
  have hs : m - (m - (i : ℕ)) = i := Nat.sub_sub_self hi
  dsimp [A, C]
  rw [hr, Nat.choose_symm hi, hs]
  dsimp [delta]
  have h1 : (p = m-i+1 ∧ q = i) ↔ (q = i ∧ p = m-i+1) := and_comm
  have h2 : (p = m-i ∧ q = i+1) ↔ (q = i+1 ∧ p = m-i) := and_comm
  simp only [h1, h2]
  push_cast
  ring

/-- Every full-space system vector with a one-photon environment has an
antisymmetric balanced output, in the pinned coordinate and phase convention. -/
theorem balanced_one_photon_skew (v : H) (p q : ℕ) :
    beamSplitter (1/2) (by constructor <;> norm_num)
      (tensor v (lp.single 2 1 1)) p q =
    -beamSplitter (1/2) (by constructor <;> norm_num)
      (tensor v (lp.single 2 1 1)) q p := by
  let U := beamSplitter (1/2) (by constructor <;> norm_num)
  let F : H →L[ℂ] lp (fun _ : ℕ => H) 2 :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H) 2 1)
  let E (p q : ℕ) : (lp (fun _ : ℕ => H) 2) →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 q).comp
      (lp.evalCLM ℂ (fun _ : ℕ => H) 2 p)
  have hmaps : (E p q).comp F = -((E q p).comp F) := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro m
    apply ContinuousLinearMap.ext
    intro z
    have hin : lp.single (E := fun _ : ℕ => H) 2 1 (lp.single 2 m z) =
        z • fockPair m 1 := by
      ext a b
      by_cases ha : a = 1 <;> by_cases hb : b = m <;>
        simp [fockPair, tensor, lp.single_apply, Pi.single_apply, ha, hb]
    change U (lp.single 2 1 (lp.single 2 m z)) p q =
      -(U (lp.single 2 1 (lp.single 2 m z)) q p)
    rw [hin, map_smul]
    have hf : U (fockPair m 1) =
        fockExpansion (Real.sqrt (1/2)) (Real.sqrt (1/2)) m 1 := by
      dsimp [U, beamSplitter]
      convert beamUnitary_fock _ _ _ m 1 using 1 <;> norm_num
    simp only [hf, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      one_photon_expansion_skew (Real.sqrt (1/2)) m p q, mul_neg]
  have hi : tensor v (lp.single 2 1 1) = lp.single 2 1 v := by
    ext a b
    simp [tensor, lp.single_apply, Pi.single_apply]
  rw [hi]
  exact DFunLike.congr_fun hmaps v

#print axioms balanced_one_photon_skew

end D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedOnePhotonSector
