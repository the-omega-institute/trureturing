/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/CartesianUniformMixing
   mirror-E: none(waiver:symbolic-path-mixing)
   anchors: []
   utility: none
   digest: Exact common-time uniform mixing for power-of-two by odd prime-square path grids. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing
import D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPhaseOrbit
import D5.S3.Quantum.Dynamics.PathUniformMixing.CartesianPositiveTime
import D5.S3.Quantum.Dynamics.PathUniformMixing.PowerTwoPhaseLaw
import D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
import D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer

/-! A single positive-time law with all product moments for a Cartesian path walk. -/

open Set MeasureTheory Matrix NormedSpace
open scoped BigOperators ComplexConjugate Matrix Kronecker

namespace D5.S3.Quantum.Dynamics.PathUniformMixing

open D5.S3.Quantum.Dynamics.OrientedRegular.OrientedRegularTransfer (exp_kronecker_sum)

noncomputable section

/-- The native adjacency of the Cartesian product of two paths. -/
def cartesianPathAdjacency (N M : ℕ) : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ :=
  (SimpleGraph.pathGraph N).adjMatrix ℂ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) +
  (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (SimpleGraph.pathGraph M).adjMatrix ℂ

/-- Common-time entry probabilities factor pointwise. -/
private theorem cartesian_path_entry {N M : ℕ} (t : ℝ) (u v : Fin N × Fin M) :
    Complex.normSq (exp (((t : ℂ) * Complex.I) • cartesianPathAdjacency N M) u v) =
      mixingMatrix N t u.1 v.1 * mixingMatrix M t u.2 v.2 := by
  rw [cartesianPathAdjacency, smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul,
    exp_kronecker_sum]
  change Complex.normSq (walk N t u.1 v.1 * walk M t u.2 v.2) = _
  exact Complex.normSq_mul _ _

private theorem weighted_product_sum {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
    (w : K → ℝ) (f : K → I → ℝ) (g : K → J → ℝ) (a : I → ℝ) (b : J → ℝ)
    (F : I → ℝ) (G : J → ℝ)
    (h : ∀ i j, (∑ k, w k * (f k i * g k j)) = F i * G j) :
    (∑ k, w k * ((∑ i, f k i * a i) * (∑ j, g k j * b j))) =
      (∑ i, F i * a i) * (∑ j, G j * b j) := by
  calc
    _ = ∑ k, ∑ i, ∑ j, (w k * (f k i * g k j)) * (a i * b j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, ∑ k, (w k * (f k i * g k j)) * (a i * b j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_mul, h]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Joint cosine moments, including diagonal pairs, suffice for uniform average
mixing on the native Cartesian adjacency, at one common set of times. -/
theorem uniform_cartesian_average_of_product_moments {N M k : ℕ} (t w : Fin k → ℝ)
    (h : ∀ (r s : Fin N) (a b : Fin M),
      (∑ j, w j * (Real.cos ((eigenvalue r - eigenvalue s) * t j) *
        Real.cos ((eigenvalue a - eigenvalue b) * t j))) = targetMoment r s * targetMoment a b)
    (u v : Fin N × Fin M) :
    (∑ j, w j * Complex.normSq (exp (((t j : ℂ) * Complex.I) •
      cartesianPathAdjacency N M) u v)) = 1 / ((N : ℝ) * M) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt u.1.isLt))
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt u.2.isLt))
  let f (j : Fin k) (i : Fin N × Fin N) := Real.cos ((eigenvalue i.1 - eigenvalue i.2) * t j)
  let g (j : Fin k) (i : Fin M × Fin M) := Real.cos ((eigenvalue i.1 - eigenvalue i.2) * t j)
  let a (i : Fin N × Fin N) := projector i.1 u.1 v.1 * projector i.2 u.1 v.1
  let b (i : Fin M × Fin M) := projector i.1 u.2 v.2 * projector i.2 u.2 v.2
  let F (i : Fin N × Fin N) := targetMoment i.1 i.2
  let G (i : Fin M × Fin M) := targetMoment i.1 i.2
  have hl (j : Fin k) : mixingMatrix N (t j) u.1 v.1 = ∑ i, f j i * a i := by
    rw [Fintype.sum_prod_type, mixing_expansion]
  have hr (j : Fin k) : mixingMatrix M (t j) u.2 v.2 = ∑ i, g j i * b i := by
    rw [Fintype.sum_prod_type, mixing_expansion]
  simp_rw [cartesian_path_entry, hl, hr]
  rw [weighted_product_sum w f g a b F G (fun i j => h i.1 i.2 j.1 j.2)]
  have hleft : (∑ i, F i * a i) = 1 / (N : ℝ) := by
    rw [Fintype.sum_prod_type]
    exact sum_target hN u.1 v.1
  have hright : (∑ i, G i * b i) = 1 / (M : ℝ) := by
    rw [Fintype.sum_prod_type]
    exact sum_target hM u.2 v.2
  rw [hleft, hright]
  field_simp

end

namespace CartesianPhaseOrbit

open CartesianCyclotomicSeparation PrimePowerRelations PositiveOrbitTransfer PowerTwoPhaseLaw
open D5.S3.Fourier.WeightedPhaseRelationLattice (closure_real_phase_orbit)

noncomputable section

private theorem eigenvalue_rev {N : ℕ} (r : Fin N) : eigenvalue r.rev = -eigenvalue r := by
  unfold eigenvalue
  rw [Fin.val_rev, Nat.cast_sub (by have := r.isLt; omega), Nat.cast_add, Nat.cast_one]
  rw [show (((N : ℝ) - ((r.val : ℝ) + 1)) + 1) * Real.pi / ((N : ℝ) + 1) =
    Real.pi - ((r.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1) by field_simp; ring,
    Real.cos_pi_sub]
  ring

private theorem target_symm {N : ℕ} (r s : Fin N) : targetMoment r s = targetMoment s r := by
  simp only [targetMoment, eq_comm (a := r) (b := s), eq_comm (a := r.val % 2) (b := s.val % 2)]

private theorem target_rev {N : ℕ} (r s : Fin N) : targetMoment r.rev s.rev = targetMoment r s := by
  have heq : r.rev = s.rev ↔ r = s := Fin.rev_injective.eq_iff
  have hpar : r.rev.val % 2 = s.rev.val % 2 ↔ r.val % 2 = s.val % 2 := by
    simp only [Fin.val_rev]
    have := r.isLt
    have := s.isLt
    omega
  simp only [targetMoment, heq, hpar]

private abbrev ReflectedPair (N : ℕ) :=
  {ij : Fin N × Fin N // ij.1 < ij.2 ∧ ij.1.val + ij.2.val ≤ N - 1}

/-- A non-diagonal cosine gap is represented by a strictly ordered pair on or
below the reflection diagonal. The same representative preserves the target. -/
private theorem reflected_pair_representation {N : ℕ} (r s : Fin N) (h : r ≠ s) :
    ∃ i : ReflectedPair N,
      (∀ t : ℝ, Real.cos ((eigenvalue r - eigenvalue s) * t) =
        Real.cos ((eigenvalue i.val.1 - eigenvalue i.val.2) * t)) ∧
      targetMoment r s = targetMoment i.val.1 i.val.2 := by
  have sorted (r s : Fin N) (hrs : r < s) :
      ∃ i : ReflectedPair N,
        (∀ t : ℝ, Real.cos ((eigenvalue r - eigenvalue s) * t) =
          Real.cos ((eigenvalue i.val.1 - eigenvalue i.val.2) * t)) ∧
        targetMoment r s = targetMoment i.val.1 i.val.2 := by
    by_cases hsum : r.val + s.val ≤ N - 1
    · exact ⟨⟨(r, s), hrs, hsum⟩, fun _ => rfl, rfl⟩
    · have hlt : s.rev < r.rev := by
        change s.rev.val < r.rev.val
        simp only [Fin.val_rev]
        change r.val < s.val at hrs
        have := r.isLt
        have := s.isLt
        omega
      have hsum' : s.rev.val + r.rev.val ≤ N - 1 := by
        simp only [Fin.val_rev]
        have := r.isLt
        have := s.isLt
        omega
      refine ⟨⟨(s.rev, r.rev), hlt, hsum'⟩, ?_, ?_⟩
      · intro t
        simp only [eigenvalue_rev]
        congr 2
        ring
      · rw [target_rev, target_symm]
  rcases lt_or_gt_of_ne h with hrs | hsr
  · exact sorted r s hrs
  · obtain ⟨i, hi, hm⟩ := sorted s r hsr
    refine ⟨i, fun t => ?_, (target_symm r s).trans hm⟩
    rw [← hi, show (eigenvalue r - eigenvalue s) * t = -((eigenvalue s - eigenvalue r) * t) by ring,
      Real.cos_neg]

/-- For the signed even-mode representation, the upper triangle records gaps
and the lower triangle (with diagonal) records sums. -/
private theorem even_path_gap_representation {N : ℕ} (hN : Even N) (r s : Fin N) (hne : r ≠ s) :
    ∃ i : PathIndex (N + 1) × PathIndex (N + 1),
      (∀ t : ℝ, Real.cos ((eigenvalue r - eigenvalue s) * t) = timeMoments (N + 1) t i) ∧
      targetMoment r s = if i.1 < i.2 then -(1 / (N : ℝ)) else 0 := by
  have diff (i j : PathIndex (N + 1)) (hij : i ≠ j) :
      ∃ a : PathIndex (N + 1) × PathIndex (N + 1), a.1 < a.2 ∧
        (∀ t : ℝ, Real.cos ((frequency (N + 1) i - frequency (N + 1) j) * t) =
          timeMoments (N + 1) t a) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨(i, j), h, fun t => by simp [timeMoments, momentFrequency, h]⟩
    · refine ⟨(j, i), h, fun t => ?_⟩
      simp only [timeMoments, momentFrequency, h, ite_true]
      rw [show (frequency (N + 1) i - frequency (N + 1) j) * t =
        -((frequency (N + 1) j - frequency (N + 1) i) * t) by ring, Real.cos_neg]
  have sum (i j : PathIndex (N + 1)) :
      ∃ a : PathIndex (N + 1) × PathIndex (N + 1), ¬ a.1 < a.2 ∧
        (∀ t : ℝ, Real.cos ((frequency (N + 1) i + frequency (N + 1) j) * t) =
          timeMoments (N + 1) t a) := by
    by_cases h : i < j
    · have h' : ¬ j < i := not_lt_of_ge h.le
      exact ⟨(j, i), h', fun t => by simp [timeMoments, momentFrequency, h', add_comm]⟩
    · exact ⟨(i, j), h, fun t => by simp [timeMoments, momentFrequency, h]⟩
  rcases mode_cases hN r with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases mode_cases hN s with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨a, ha, hm⟩ := diff i j (fun h => hne (congrArg (evenMode hN) h))
    refine ⟨a, ?_, ?_⟩
    · simpa only [(paired_eigenvalues hN i).1, (paired_eigenvalues hN j).1] using hm
    · simp only [targetMoment, hne, evenMode_mod, ite_false, ite_true, ha]
  · obtain ⟨a, ha, hm⟩ := sum i j
    refine ⟨a, ?_, ?_⟩
    · simpa only [(paired_eigenvalues hN i).1, (paired_eigenvalues hN j).2, sub_neg_eq_add] using hm
    · simp only [targetMoment, hne, evenMode_mod, oddMode_mod, Nat.one_ne_zero, ite_false, ha]
  · obtain ⟨a, ha, hm⟩ := sum i j
    refine ⟨a, ?_, ?_⟩
    · intro t
      rw [(paired_eigenvalues hN i).2, (paired_eigenvalues hN j).1,
        show (-frequency (N + 1) i - frequency (N + 1) j) * t =
          -((frequency (N + 1) i + frequency (N + 1) j) * t) by ring, Real.cos_neg, hm]
    · simp only [targetMoment, hne, evenMode_mod, oddMode_mod, Nat.zero_ne_one, ite_false, ha]
  · obtain ⟨a, ha, hm⟩ := diff i j (fun h => hne (congrArg (oddMode hN) h))
    refine ⟨a, ?_, ?_⟩
    · intro t
      rw [(paired_eigenvalues hN i).2, (paired_eigenvalues hN j).2,
        show (-frequency (N + 1) i - -frequency (N + 1) j) * t =
          -((frequency (N + 1) i - frequency (N + 1) j) * t) by ring, Real.cos_neg, hm]
    · simp only [targetMoment, hne, oddMode_mod, ite_false, ite_true, ha]

private def reflectedPairEquiv (h : ℕ) : ReflectedPair (2 * h + 1) ≃
    {ij : Fin (h + 1) × Fin (h + 1) // ij.1 ≠ ij.2} where
  toFun p := by
    have hp := p.property
    have hr : p.val.1.val < p.val.2.val := hp.1
    have hs : p.val.1.val + p.val.2.val ≤ 2 * h := by simpa using hp.2
    have h₁ : p.val.1.val < h + 1 := by omega
    by_cases h₂ : p.val.2.val < h + 1
    · exact ⟨(⟨p.val.1, h₁⟩, ⟨p.val.2, h₂⟩), fun e => by
        have he := congrArg Fin.val e
        change p.val.1.val = p.val.2.val at he
        omega⟩
    · exact ⟨(⟨2 * h + 1 - p.val.2.val, by omega⟩, ⟨p.val.1, h₁⟩), fun e => by
        have he := congrArg Fin.val e
        change 2 * h + 1 - p.val.2.val = p.val.1.val at he
        have := p.val.2.isLt
        omega⟩
  invFun p := by
    have hi := p.val.1.isLt
    have hj := p.val.2.isLt
    have hne : p.val.1.val ≠ p.val.2.val := fun e => p.property (Fin.ext e)
    by_cases hlt : p.val.1.val < p.val.2.val
    · refine ⟨(⟨p.val.1, by omega⟩, ⟨p.val.2, by omega⟩), ?_, ?_⟩
      · exact hlt
      · change p.val.1.val + p.val.2.val ≤ 2 * h + 1 - 1
        omega
    · refine ⟨(⟨p.val.2, by omega⟩, ⟨2 * h + 1 - p.val.1.val, by omega⟩), ?_, ?_⟩
      · change p.val.2.val < 2 * h + 1 - p.val.1.val
        omega
      · change p.val.2.val + (2 * h + 1 - p.val.1.val) ≤ 2 * h + 1 - 1
        omega
  left_inv p := by
    have hr : p.val.1.val < p.val.2.val := p.property.1
    have hs : p.val.1.val + p.val.2.val ≤ 2 * h := by simpa using p.property.2
    have hi := p.val.1.isLt
    have hj := p.val.2.isLt
    dsimp
    split <;> simp only
    all_goals try split
    all_goals
      first
      | apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
      | omega
  right_inv p := by
    have hi := p.val.1.isLt
    have hj := p.val.2.isLt
    have hn : p.val.1.val ≠ p.val.2.val := fun e => p.property (Fin.ext e)
    dsimp
    split <;> simp only
    all_goals try split
    all_goals
      first
      | apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> simp <;> omega
      | omega

/-- There are exactly `h(h+1)` nonconstant compressed cosine coordinates. -/
private theorem card_reflected_pair (h : ℕ) :
    Fintype.card (ReflectedPair (2 * h + 1)) = h * (h + 1) := by
  rw [Fintype.card_congr (reflectedPairEquiv h)]
  classical
  have hc := Fintype.card_subtype_compl (fun ij : Fin (h + 1) × Fin (h + 1) => ij.1 = ij.2)
  let e : {ij : Fin (h + 1) × Fin (h + 1) // ij.1 = ij.2} ≃ Fin (h + 1) :=
    { toFun := fun ij => ij.val.1
      invFun := fun i => ⟨(i, i), rfl⟩
      left_inv := fun ij => Subtype.ext (Prod.ext rfl ij.property)
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hc
  change Fintype.card {ij : Fin (h + 1) × Fin (h + 1) // ij.1 ≠ ij.2} = _
  rw [hc, Nat.add_mul, one_mul, Nat.add_sub_cancel]

/-- A torus point on the positive half lifts by reflection and conjugation,
with the middle (zero) mode fixed at one. -/
private def halfLift {q : ℕ} (hq : 2 * (q / 2) = q)
    (z : PositiveIndex q → Circle) (r : Fin (q - 1)) : Circle :=
  if h : r.val + 1 < q / 2 then
    z ⟨r.val + 1, Finset.mem_Icc.mpr (by omega)⟩
  else if h' : q / 2 < r.val + 1 then
    (z ⟨q - (r.val + 1), Finset.mem_Icc.mpr (by have := r.isLt; omega)⟩)⁻¹
  else 1

/-- The phase lift is a continuous coordinatewise group homomorphism. -/
private theorem continuous_halfLift {q : ℕ} (hq : 2 * (q / 2) = q) :
    Continuous (halfLift hq) := by
  apply continuous_pi
  intro r
  unfold halfLift
  split
  · exact continuous_apply _
  · split
    · exact (continuous_apply _).inv
    · exact continuous_const

private theorem halfLift_mul {q : ℕ} (hq : 2 * (q / 2) = q)
    (z w : PositiveIndex q → Circle) (r : Fin (q - 1)) :
    halfLift hq (z * w) r = halfLift hq z r * halfLift hq w r := by
  unfold halfLift
  split
  · rfl
  · split
    · simp [mul_comm]
    · simp

private def halfRamp (q : ℕ) (θ : ℝ) (i : PositiveIndex q) : Circle :=
  Circle.exp (((q / 2 : ℕ) : ℝ) * θ - (i.val : ℝ) * θ)

private theorem halfLift_ramp {q : ℕ} (hq : 2 * (q / 2) = q) (θ : ℝ) (r : Fin (q - 1)) :
    halfLift hq (halfRamp q θ) r = Circle.exp ((((q / 2 : ℕ) : ℝ) - ((r.val : ℝ) + 1)) * θ) := by
  unfold halfLift halfRamp
  split
  · congr 1
    push_cast
    ring
  · rename_i hlo
    split
    · rename_i hhi
      rw [← Circle.exp_neg]
      congr 1
      have hr : r.val + 1 ≤ q := by have := r.isLt; omega
      have heq : (q : ℝ) = 2 * ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hq.symm
      rw [Nat.cast_sub hr, Nat.cast_add, Nat.cast_one, heq]
      ring
    · rename_i hhi
      have he : r.val + 1 = q / 2 := by omega
      have he' : (r.val : ℝ) + 1 = ((q / 2 : ℕ) : ℝ) := by exact_mod_cast he
      rw [he', sub_self, zero_mul, Circle.exp_zero]

/-- At common times the lifted phases are the actual path eigenphases. -/
private theorem halfLift_orbit {q : ℕ} (hq : 2 * (q / 2) = q) (t : ℝ) (r : Fin (q - 1)) :
    halfLift hq (fun i => Circle.exp (positiveFrequency q i * t)) r =
      Circle.exp (eigenvalue r * t) := by
  have hqpos : 0 < q := by have := r.isLt; omega
  have hqcast : ((q - 1 : ℕ) : ℝ) + 1 = q := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  unfold halfLift
  split
  · unfold positiveFrequency eigenvalue
    rw [hqcast]
    change Circle.exp (2 * Real.cos (Real.pi * ((r.val + 1 : ℕ) : ℝ) / q) * t) = _
    rw [Nat.cast_add, Nat.cast_one, mul_comm Real.pi]
  · rename_i hlo
    split
    · rename_i hhi
      rw [← Circle.exp_neg]
      unfold positiveFrequency eigenvalue
      rw [hqcast]
      have hr : r.val + 1 ≤ q := by have := r.isLt; omega
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
      rw [Nat.cast_sub hr, Nat.cast_add, Nat.cast_one,
        show Real.pi * ((q : ℝ) - ((r.val : ℝ) + 1)) / q =
          Real.pi - ((r.val : ℝ) + 1) * Real.pi / q by field_simp,
        Real.cos_pi_sub]
      congr 1
      ring
    · rename_i hhi
      have he : r.val + 1 = q / 2 := by omega
      have he' : (r.val : ℝ) + 1 = ((q / 2 : ℕ) : ℝ) := by exact_mod_cast he
      have hc : (q : ℝ) = 2 * ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hq.symm
      have hhalf : (((q / 2 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (by omega : q / 2 ≠ 0)
      unfold eigenvalue
      rw [hqcast, he', hc, show ((q / 2 : ℕ) : ℝ) * Real.pi / (2 * ((q / 2 : ℕ) : ℝ)) =
        Real.pi / 2 by field_simp, Real.cos_pi_div_two, mul_zero, zero_mul, Circle.exp_zero]

private abbrev HalfTorus (q : ℕ) := PositiveIndex q → Circle

private def compressedMoment {q : ℕ} (hq : 2 * (q / 2) = q)
    (z : HalfTorus q) (ij : ReflectedPair (q - 1)) : ℝ :=
  ((halfLift hq z ij.val.1 / halfLift hq z ij.val.2 : Circle) : ℂ).re

private theorem continuous_compressedMoment {q : ℕ} (hq : 2 * (q / 2) = q) :
    Continuous (compressedMoment hq) := by
  apply continuous_pi
  intro ij
  have hl (r : Fin (q - 1)) := (continuous_apply r).comp (continuous_halfLift hq)
  exact Complex.continuous_re.comp (continuous_subtype_val.comp ((hl _).div' (hl _)))

private theorem compressedMoment_ramp {q : ℕ} (hq : 2 * (q / 2) = q) (θ : ℝ) (z : HalfTorus q)
    (ij : ReflectedPair (q - 1)) :
    compressedMoment hq (halfRamp q θ * z) ij =
      (((Circle.exp (((ij.val.2.val : ℝ) - ij.val.1.val) * θ) : Circle) : ℂ) *
        ((halfLift hq z ij.val.1 / halfLift hq z ij.val.2 : Circle) : ℂ)).re := by
  unfold compressedMoment
  rw [halfLift_mul, halfLift_mul, mul_div_mul_comm, halfLift_ramp, halfLift_ramp,
    ← Circle.exp_sub, ← sub_mul, Circle.coe_mul]
  congr 4
  ring

private abbrev halfHaar (q : ℕ) : Measure (HalfTorus q) := Measure.haarMeasure ⊤
local instance (q : ℕ) : IsProbabilityMeasure (halfHaar q) := ⟨Measure.haarMeasure_self⟩

private theorem halfHaar_mean {q : ℕ} (hq : 2 * (q / 2) = q) :
    (∫ z, compressedMoment hq z ∂halfHaar q) = 0 := by
  let μ := halfHaar q
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (halfHaar q))
  let : μ.IsMulLeftInvariant := inferInstanceAs (halfHaar q).IsMulLeftInvariant
  have hfi : Integrable (compressedMoment hq) μ :=
    (continuous_compressedMoment hq).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  funext ij
  rw [eval_integral (fun j => hfi.eval j)]
  change (∫ z, compressedMoment hq z ij ∂μ) = 0
  let d : ℝ := (ij.val.2.val : ℝ) - ij.val.1.val
  have hlt : (ij.val.1.val : ℝ) < ij.val.2.val := by exact_mod_cast ij.property.1
  have hd : d ≠ 0 := (sub_pos.mpr hlt).ne'
  apply integral_eq_zero_of_mul_left_eq_neg (g := halfRamp q (Real.pi / d))
  intro z
  rw [compressedMoment_ramp]
  change (((Circle.exp (d * (Real.pi / d)) : Circle) : ℂ) *
    ((halfLift hq z ij.val.1 / halfLift hq z ij.val.2 : Circle) : ℂ)).re = _
  rw [show d * (Real.pi / d) = Real.pi by field_simp, Circle.coe_exp,
    Complex.exp_pi_mul_I, neg_one_mul, Complex.neg_re]
  rfl

private theorem compressedMoment_orbit {q : ℕ} (hq : 2 * (q / 2) = q)
    (t : ℝ) (ij : ReflectedPair (q - 1)) :
    compressedMoment hq (fun i => Circle.exp (positiveFrequency q i * t)) ij =
      Real.cos ((eigenvalue ij.val.1 - eigenvalue ij.val.2) * t) := by
  unfold compressedMoment
  rw [halfLift_orbit, halfLift_orbit, ← Circle.exp_sub, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, ← sub_mul]

private theorem powerTwo_even (a : ℕ) (ha : 2 ≤ a) : 2 * (2 ^ a / 2) = 2 ^ a := by
  have he : 2 ^ a = 2 * 2 ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- For every power-of-two path of size at least three, its compressed target
is the mean of a probability law of full support on the positive-mode torus. -/
private theorem powerTwo_full_support {a : ℕ} (ha : 2 ≤ a) :
    ∃ μ : Measure (HalfTorus (2 ^ a)), IsProbabilityMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
      (∫ z, compressedMoment (powerTwo_even a ha) z ∂μ) =
        fun ij => targetMoment ij.val.1 ij.val.2 := by
  let q := 2 ^ a
  let n := q - 1
  have hq : 4 ≤ q := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) ha
  have hn : 1 < n := by dsimp [n]; omega
  let m := 2 * (n - 1) + 1
  let : NeZero m := ⟨by dsimp [m]; omega⟩
  let stretch : ℝ := 1 + 1 / (2 * (n : ℝ))
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hstretch : 1 < stretch := by
    have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
    dsimp [stretch]
    linarith
  have hupper : stretch < (n : ℝ) / ((n : ℝ) - 1) := by
    apply (lt_div_iff₀ hn1).mpr
    dsimp [stretch]
    have hp : 0 < 2 * (n : ℝ) := by positivity
    have hratio : ((n : ℝ) - 1) / (2 * (n : ℝ)) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith
  have h := power_two_phase_law (a := a) (m := m) ha (by dsimp [m, n, q]; omega)
    hstretch hupper
  let w : ZMod m → ℝ := weight ((n - 1) / 2) (stretch / n)
  let z (x : ZMod m) := halfRamp q (sampleAngle x)
  let u (ij : ReflectedPair n) := targetMoment ij.val.1 ij.val.2
  let he := powerTwo_even a ha
  change ∃ μ : Measure (HalfTorus q), IsProbabilityMeasure μ ∧ Measure.IsOpenPosMeasure μ ∧
    (∫ z, compressedMoment he z ∂μ) = u
  apply exists_full_support_of_stretched_finite_law (μ := halfHaar q)
    (continuous_compressedMoment he) (halfHaar_mean he) z w (fun x => (h.1 x).le) h.2.1
    stretch hstretch u
  funext ij
  have hlift (x : ZMod m) (r : Fin n) : halfLift he (z x) r = Circle.exp (phase q x r) := by
    change halfLift he (halfRamp q (sampleAngle x)) r = _
    rw [halfLift_ramp]
    congr 1
    unfold phase coefficient
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_add, Int.cast_one]
    change (((q / 2 : ℕ) : ℝ) - ((r.val : ℝ) + 1)) * sampleAngle x = _
    ring
  have hread (x : ZMod m) : compressedMoment he (z x) ij =
      Real.cos (phase q x ij.val.1 - phase q x ij.val.2) := by
    unfold compressedMoment
    rw [hlift, hlift, ← Circle.exp_sub, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hne : ij.val.1 ≠ ij.val.2 := ne_of_lt ij.property.1
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hread, hne, ite_false, w, u] using
    h.2.2.2.2.2 ij.val.1 ij.val.2

private abbrev PrimeSquareGroup (p : ℕ) := phaseOrbitGroup (p ^ 2)

private theorem primeSquareGroup_set {p : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    (PrimeSquareGroup p : Set (PathIndex (p ^ 2) → Circle)) = foldedPhaseTorus (p ^ 2) p := by
  unfold PrimeSquareGroup
  have ha : closure (phaseOrbit (p ^ 2) '' Ioi 0) = closure (range (phaseOrbit (p ^ 2))) :=
    ((closure_real_phase_orbit (frequency (p ^ 2))).2 0).2
  rw [coe_phaseOrbitGroup, ← ha]
  simpa using closure_positive_phaseOrbit (e := 1) hp hpodd

instance (p : ℕ) : CompactSpace (PrimeSquareGroup p) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact ((phaseOrbitGroup (p ^ 2)) : Set (PathIndex (p ^ 2) → Circle))
  rw [coe_phaseOrbitGroup]
  exact isClosed_closure.isCompact

instance (p : ℕ) : MeasurableSpace (PrimeSquareGroup p) := borel _
instance (p : ℕ) : BorelSpace (PrimeSquareGroup p) := ⟨rfl⟩

private def primeSquareOrbit (p : ℕ) (t : ℝ) : PrimeSquareGroup p :=
  ⟨phaseOrbit (p ^ 2) t, phaseOrbit_mem_group (p ^ 2) t⟩

private def primeSquareMoment (p : ℕ) (z : PrimeSquareGroup p) :
    PathIndex (p ^ 2) × PathIndex (p ^ 2) → ℝ :=
  phaseMoments (z : PathIndex (p ^ 2) → Circle)

private def primeSquareTarget (p : ℕ) (ij : PathIndex (p ^ 2) × PathIndex (p ^ 2)) : ℝ :=
  if ij.1 < ij.2 then -(1 / ((p ^ 2 - 1 : ℕ) : ℝ)) else 0

private theorem continuous_primeSquareMoment (p : ℕ) : Continuous (primeSquareMoment p) :=
  (continuous_phaseMoments (p ^ 2)).comp continuous_subtype_val

private abbrev primeSquareHaar (p : ℕ) : Measure (PrimeSquareGroup p) := Measure.haarMeasure ⊤
local instance (p : ℕ) : IsProbabilityMeasure (primeSquareHaar p) := ⟨Measure.haarMeasure_self⟩

private theorem primeSquare_full_support {p : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    ∃ ν : Measure (PrimeSquareGroup p), IsProbabilityMeasure ν ∧ Measure.IsOpenPosMeasure ν ∧
      (∫ z, primeSquareMoment p z ∂ν) = primeSquareTarget p := by
  have h := StretchedPhaseLaw.finite_square_stretched_phase_law hp.one_lt hpodd
  dsimp only at h
  rw [← pow_two] at h
  obtain ⟨hl, k, w, z₀, hw, hmass, hunit, hblock, hdiff, hsum⟩ := h
  let ζ (a : Fin k) (i : PathIndex (p ^ 2)) : Circle :=
    ⟨z₀ a i, mem_sphere_zero_iff_norm.mpr (hunit a i)⟩
  have hz (a : Fin k) : ζ a ∈ (PrimeSquareGroup p : Set (PathIndex (p ^ 2) → Circle)) := by
    rw [primeSquareGroup_set hp hpodd]
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr
    apply Circle.coe_injective
    change Circle.coeHom (∏ i ∈ Finset.univ.filter
      (fun i : PathIndex (p ^ 2) => foldedResidue p i.val = r), ζ a i) = 1
    rw [map_prod]
    exact hblock a r hr₁ hr₂
  let z (a : Fin k) : PrimeSquareGroup p := ⟨ζ a, hz a⟩
  have hzero : (∫ z, primeSquareMoment p z ∂primeSquareHaar p) = 0 :=
    integral_phaseMoments_eq_zero (hpodd.pow)
  apply exists_full_support_of_stretched_finite_law (μ := primeSquareHaar p)
    (continuous_primeSquareMoment p) hzero
    z w hw hmass (1 + 1 / (2 * p)) hl (primeSquareTarget p)
  funext ij
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    primeSquareMoment, phaseMoments, primeSquareTarget]
  by_cases hij : ij.1 < ij.2
  · have hc := congrArg Complex.re (hdiff _ _ (ne_of_lt hij))
    simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at hc
    simp only [hij, ite_true]
    have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one]
    rw [hc]
    ring
  · have hc := congrArg Complex.re (hsum ij.1 ij.2)
    simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] at hc
    simpa only [hij, ite_false, mul_zero] using hc

private theorem dense_prime_square_joint (a : ℕ) {p : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    closure ((fun t : ℝ => ((fun i : PositiveIndex (2 ^ a) =>
      Circle.exp (positiveFrequency (2 ^ a) i * t)), primeSquareOrbit p t)) '' Ioi 0) = univ := by
  let forget : HalfTorus (2 ^ a) × PrimeSquareGroup p →
      HalfTorus (2 ^ a) × (PathIndex (p ^ 2) → Circle) :=
    Prod.map id Subtype.val
  have he : Topology.IsEmbedding forget :=
    Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
  have hi : forget '' ((fun t : ℝ => ((fun i : PositiveIndex (2 ^ a) =>
        Circle.exp (positiveFrequency (2 ^ a) i * t)), primeSquareOrbit p t)) '' Ioi 0) =
      (fun t : ℝ => ((fun i : PositiveIndex (2 ^ a) =>
        Circle.exp (positiveFrequency (2 ^ a) i * t)),
        phaseOrbit (p ^ 2) t)) '' Ioi 0 := by
    rw [image_image]
    rfl
  have hc := (closure_positive_joint_phaseOrbit (a := a) hp hpodd).2
  dsimp only at hc
  rw [he.closure_eq_preimage_closure_image, hi, hc, ← primeSquareGroup_set hp hpodd]
  exact eq_univ_of_forall fun z => ⟨mem_univ _, z.2.property⟩

/-- Uniform average mixing at one common positive-time law, for a power-of-two
path and an odd prime-square path. All ordered product cosine moments hold. -/
theorem powerTwo_primeSquare_native_uniform_mixing {a p : ℕ}
    (ha : 2 ≤ a) (hp : p.Prime) (hpodd : Odd p) :
    let N := 2 ^ a - 1
    let M := p ^ 2 - 1
    ∃ (k : ℕ) (t w : Fin k → ℝ),
      1 ≤ k ∧ k ≤ (1 + N ^ 2 / 4) * (1 + M ^ 2 / 4) ∧ Function.Injective t ∧
      (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      (∀ (r s : Fin N) (c d : Fin M),
        (∑ j, w j * (Real.cos ((eigenvalue r - eigenvalue s) * t j) *
          Real.cos ((eigenvalue c - eigenvalue d) * t j))) = targetMoment r s * targetMoment c d) ∧
      (∀ u v : Fin N × Fin M,
        (∑ j, w j * Complex.normSq (NormedSpace.exp (((t j : ℂ) * Complex.I) •
          cartesianPathAdjacency N M) u v)) = 1 / ((N : ℝ) * M)) := by
  intro N M
  let h := 2 ^ a / 2 - 1
  let b := p ^ 2 / 2
  let he := powerTwo_even a ha
  have hq : 4 ≤ 2 ^ a := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) ha
  have hN : 2 * h + 1 = N := by dsimp [h, N]; have := he; omega
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hM : M + 1 = p ^ 2 := Nat.sub_add_cancel hp2
  have hMeven : Even M := by
    have hodd : Odd (p ^ 2) := hpodd.pow
    rw [← hM, Nat.odd_add_one] at hodd
    exact Nat.not_odd_iff_even.mp hodd
  let f := compressedMoment he
  let g := primeSquareMoment p
  let o (t : ℝ) : HalfTorus (2 ^ a) × PrimeSquareGroup p :=
    ((fun i => Circle.exp (positiveFrequency (2 ^ a) i * t)), primeSquareOrbit p t)
  let L (ij : ReflectedPair N) := targetMoment ij.val.1 ij.val.2
  let R := primeSquareTarget p
  obtain ⟨μ, hpμ, hoμ, hmμ⟩ := powerTwo_full_support ha
  obtain ⟨ν, hpν, hoν, hmν⟩ := primeSquare_full_support hp hpodd
  change (∫ z, f z ∂μ) = L at hmμ
  change (∫ z, g z ∂ν) = R at hmν
  obtain ⟨k, t, w, hk, hbound, hinj, ht, hw, hsum, hmean⟩ :=
    product_barycenter_positive_time_law (μ := μ) (ν := ν) (o := o)
      (dense_prime_square_joint a hp hpodd)
      (continuous_compressedMoment he) (continuous_primeSquareMoment p)
  rw [hmμ, hmν] at hmean
  have hcardL : Fintype.card (ReflectedPair N) = h * (h + 1) := by
    rw [← hN, card_reflected_pair]
  have hcardR : Fintype.card (PathIndex (p ^ 2) × PathIndex (p ^ 2)) = b ^ 2 := by
    simp [PathIndex, Fintype.card_prod, Fintype.card_coe, Nat.card_Icc, b, pow_two]
  have hfloorL : N ^ 2 / 4 = h * (h + 1) := by
    rw [← hN, show (2 * h + 1) ^ 2 = 1 + 4 * (h * (h + 1)) by ring]
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
    simp
  have hb : M = 2 * b := by
    have hpodd' : p ^ 2 % 2 = 1 := Nat.odd_iff.mp hpodd.pow
    dsimp [b, M]
    omega
  have hfloorR : M ^ 2 / 4 = b ^ 2 := by
    rw [hb, show (2 * b) ^ 2 = b ^ 2 * 4 by ring]
    simp
  rw [hcardL, hcardR] at hbound
  have hbound' : k ≤ (1 + N ^ 2 / 4) * (1 + M ^ 2 / 4) := by
    simpa only [hfloorL, hfloorR, Nat.add_comm 1] using hbound
  have hleft (l : ReflectedPair N) : (∑ j, w j * f (o (t j)).1 l) = L l := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinates] using
      congrFun hmean (.inl l)
  have hright (r : PathIndex (p ^ 2) × PathIndex (p ^ 2)) :
      (∑ j, w j * g (o (t j)).2 r) = R r := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinates] using
      congrFun hmean (.inr (.inl r))
  have hcross (l : ReflectedPair N) (r : PathIndex (p ^ 2) × PathIndex (p ^ 2)) :
      (∑ j, w j * (f (o (t j)).1 l * g (o (t j)).2 r)) = L l * R r := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinates] using
      congrFun hmean (.inr (.inr (l, r)))
  have hleftRead (r s : Fin N) (hne : r ≠ s) : ∃ l : ReflectedPair N,
      (∀ t, Real.cos ((eigenvalue r - eigenvalue s) * t) = f (o t).1 l) ∧
        targetMoment r s = L l := by
    obtain ⟨l, hc, hm⟩ := reflected_pair_representation r s hne
    refine ⟨l, fun t => (hc t).trans ?_, hm⟩
    exact (compressedMoment_orbit he t l).symm
  have hrightRead (c d : Fin M) (hne : c ≠ d) :
      ∃ r : PathIndex (p ^ 2) × PathIndex (p ^ 2),
       (∀ t, Real.cos ((eigenvalue c - eigenvalue d) * t) = g (o t).2 r) ∧
        targetMoment c d = R r := by
    have hh := even_path_gap_representation hMeven c d hne
    rw [hM] at hh
    obtain ⟨r, hr, htarget⟩ := hh
    refine ⟨r, fun t => (hr t).trans ?_, htarget⟩
    exact (congrFun (phaseMoments_phaseOrbit (q := p ^ 2) t) r).symm
  have hdiag {K : ℕ} (r : Fin K) : targetMoment r r = 1 := by simp [targetMoment]
  have hm (r s : Fin N) (c d : Fin M) : (∑ j, w j *
      (Real.cos ((eigenvalue r - eigenvalue s) * t j) *
        Real.cos ((eigenvalue c - eigenvalue d) * t j))) = targetMoment r s * targetMoment c d := by
    by_cases hrs : r = s
    · subst s
      simp only [sub_self, zero_mul, Real.cos_zero, one_mul, hdiag]
      by_cases hcd : c = d
      · subst d
        simpa only [sub_self, zero_mul, Real.cos_zero, mul_one, hdiag] using hsum
      · obtain ⟨r, hr, htarget⟩ := hrightRead c d hcd
        simpa only [← hr, ← htarget] using hright r
    · obtain ⟨l, hl, htarget⟩ := hleftRead r s hrs
      by_cases hcd : c = d
      · subst d
        simp only [sub_self, zero_mul, Real.cos_zero, mul_one, hdiag]
        simpa only [← hl, ← htarget] using hleft l
      · obtain ⟨r, hr, htarget'⟩ := hrightRead c d hcd
        simpa only [← hl, ← hr, ← htarget, ← htarget'] using hcross l r
  exact ⟨k, t, w, hk, hbound', hinj, ht, hw, hsum, hm,
    fun u v => uniform_cartesian_average_of_product_moments t w hm u v⟩

end

end CartesianPhaseOrbit
end D5.S3.Quantum.Dynamics.PathUniformMixing
