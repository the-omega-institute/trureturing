/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/SymmetricFamily
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/SymmetricFamily
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four symmetric projections realize each normalized rational table. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.ProjectionAlgebra
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GramRelations
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.GramFactors
import Mathlib.Algebra.BigOperators.Ring.Finset

open Matrix
open D5.S3.Quantum.AURICOmega.RetainedChildReadout (factor_at_rank)
open scoped BigOperators ComplexConjugate ComplexOrder

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

noncomputable def slope (k : ℕ) : ℝ := 4*(k:ℝ)/(2*(k:ℝ)+1)

structure FourProjections (k : ℕ) where
  matrices : Fin 4 → Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ
  hermitian : ∀ i, (matrices i).IsHermitian
  idempotent : ∀ i, matrices i * matrices i = matrices i
  rank : ∀ i, (matrices i).rank = k
  total : (∑ i, matrices i) = slope k • 1
  pair_trace : ∃ t : ℂ, ∀ i j, i ≠ j → trace (matrices i*matrices j) = t

private theorem beta_formula (k : ℕ) : 4-slope k = 4*((k:ℝ)+1)/(2*(k:ℝ)+1) := by
  have pos : 0 < 2*(k:ℝ)+1 := by positivity
  unfold slope
  field_simp
  ring

private theorem beta_large (k : ℕ) : 1 < 4-slope k := by
  rw [beta_formula]
  have pos : 0 < 2*(k:ℝ)+1 := by positivity
  exact (lt_div_iff₀ pos).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])

private theorem next_slope (k : ℕ) : (1-(4-slope k)⁻¹)⁻¹ = slope (k+1) := by
  rw [beta_formula]
  unfold slope
  push_cast
  have pos : 0 < (k:ℝ)+1 := by positivity
  have fraction : 1-(4*((k:ℝ)+1)/(2*(k:ℝ)+1))⁻¹ =
      (2*((k:ℝ)+1)+1)/(4*((k:ℝ)+1)) := by
    rw [inv_div]
    field_simp
    ring
  rw [fraction, inv_div]

private theorem extend_four {k : ℕ} (old : FourProjections k) :
    Nonempty (FourProjections (k+1)) := by
  let Q (i : Fin 4) : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ := 1-old.matrices i
  have trace_old (i : Fin 4) : trace (old.matrices i) = (k:ℂ) := by
    rw [trace_of_idempotent (old.idempotent i), old.rank i]
  have idem (i : Fin 4) : Q i*Q i=Q i := projection_complement (old.idempotent i)
  have hQ (i : Fin 4) : (Q i).IsHermitian := Matrix.isHermitian_one.sub (old.hermitian i)
  have rankQ (i : Fin 4) : (Q i).rank=k+1 := by
    have trQ : trace (Q i) = ((k+1:ℕ):ℂ) := by
      unfold Q
      rw [Matrix.trace_sub, Matrix.trace_one, trace_old]
      simp
      ring
    rw [trace_of_idempotent (idem i)] at trQ
    exact_mod_cast trQ
  have sumQ : (∑ i, Q i) = (4-slope k) • (1 : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ) := by
    unfold Q
    rw [Finset.sum_sub_distrib, old.total, sub_smul]
    simp [Finset.sum_const, nsmul_eq_mul]
    ext a b
    by_cases h : a=b <;> simp [Matrix.ofNat_apply, Matrix.smul_apply, h]
  obtain ⟨t,ht⟩ := old.pair_trace
  have cross (i j : Fin 4) (hij : i ≠ j) : trace (Q i*Q j)=1+t := by
    unfold Q
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      trace_old,trace_old,ht i j hij]
    simp
    ring
  have hasFactors (i : Fin 4) : ∃ F : Matrix (Fin (k+1)) (Fin (2*k+1)) ℂ,
      Fᴴ*F=Q i := factor_at_rank (Q i) (positive_of_hermitian_idempotent (hQ i) (idem i))
        (by rw [rankQ]; simp)
  choose F hF using hasFactors
  have rows (i : Fin 4) : F i*(F i)ᴴ=1 := by
    apply coisometry_of_full_projection
    · rw [hF, idem]
    · rw [hF, rankQ]
      simp
  have sum : (∑ i, (F i)ᴴ*F i) = (4-slope k) • (1 : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ) := by
    simpa only [hF] using sumQ
  have same (i j : Fin 4) (hij : i ≠ j) :
      trace (((F i)ᴴ*F i)*((F j)ᴴ*F j))=1+t := by
    simpa only [hF] using cross i j hij
  have dim : Fintype.card (Fin 4 × Fin (k+1)) =
      Fintype.card (Fin (2*k+1)) + Fintype.card (Fin (2*(k+1)+1)) := by
    simp
    omega
  obtain ⟨P,hP,idemP,rankP,totalP,traceP⟩ :=
    symmetric_extension F (4-slope k) (beta_large k) sum rows dim (1+t) same
  refine ⟨⟨P,hP,idemP,fun i => by simpa using rankP i,?_,traceP⟩⟩
  rw [totalP, next_slope]

/-- For every k, there are four symmetric rank-k projections in
dimension 2k+1 with scalar sum 4k/(2k+1). -/
theorem four_projections_exist (k : ℕ) : Nonempty (FourProjections k) := by
  induction k with
  | zero =>
      refine ⟨⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp
      · simp
      · simp [Matrix.rank_zero]
      · simp [slope]
      · exact ⟨0, by simp⟩
  | succ k ih => exact ih.elim extend_four

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {k : ℕ}

def pairProjectors (P : Fin 4 → Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ)
    (a : CellLabel) : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ :=
  if a.2 then 1 - P a.1 else P a.1

private theorem three_cross_terms (i : Fin 4) (main cross : ℂ) :
    (∑ j : Fin 4, if i = j then main else cross) = main + 3*cross := by
  calc
    _ = ∑ j : Fin 4, ((if i = j then main-cross else 0) + cross) := by
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    _ = _ := by simp [Finset.sum_add_distrib]; ring

theorem symmetric_trace_of_projection_sum
    (P : Fin 4 → Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ)
    (idem : ∀ i, P i * P i = P i) (tr : ∀ i, trace (P i) = k)
    (sumP : (∑ i, P i) = (4*(k:ℂ)/(2*(k:ℂ)+1)) • 1)
    (cross : ℂ) (same : ∀ i j, i ≠ j → trace (P i * P j) = cross) :
    cross = (k:ℂ)*(4*(k:ℂ)/(2*(k:ℂ)+1)-1)/3 := by
  let i : Fin 4 := 0
  have left : (∑ j, trace (P i * P j)) = (k:ℂ) + 3*cross := by
    rw [← three_cross_terms i (k:ℂ) cross]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      simp [idem, tr]
    · simp [h, same]
  have right : (∑ j, trace (P i * P j)) = (4*(k:ℂ)/(2*(k:ℂ)+1))*(k:ℂ) := by
    rw [← Matrix.trace_sum, ← Finset.mul_sum, sumP, Matrix.mul_smul, mul_one,
      Matrix.trace_smul, tr, smul_eq_mul]
  linear_combination (right - left) / 3

/-- Pairing the four projections and their complements gives the
specified rational table with its physical normalization. -/
theorem normalized_symmetric_projection_pairing
    (P : Fin 4 → Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ)
    (idem : ∀ i, P i * P i = P i) (tr : ∀ i, trace (P i) = k)
    (sumP : (∑ i, P i) = (4*(k:ℂ)/(2*(k:ℂ)+1)) • 1)
    (cross : ℂ) (same : ∀ i j, i ≠ j → trace (P i * P j) = cross)
    (a b : CellLabel) :
    trace (pairProjectors P a * pairProjectors P b) / (16*(2*(k:ℂ)+1)) =
      (rationalTable k a b : ℂ) := by
  have hc := symmetric_trace_of_projection_sum P idem tr sumP cross same
  have n0 : 2*(k:ℂ)+1 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2*(k:ℝ)+1).ne'
  have eq_trace : ∀ i j, trace (P i * P j) =
      if i = j then (k:ℂ) else cross := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [idem, tr]
    · simp [hij, same]
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  cases s <;> cases t
  all_goals simp only [pairProjectors, rationalTable, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  all_goals simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.trace_sub,
    Matrix.trace_one, eq_trace, tr, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  all_goals by_cases hij : i = j
  all_goals simp [hij, hc]
  all_goals field_simp
  all_goals ring

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

variable {k : ℕ}

noncomputable def projectionScale (k : ℕ) : ℝ :=
  (Real.sqrt (16*(2*(k:ℝ)+1)))⁻¹

noncomputable def normalizedFactors (F : FourProjections k) (a : CellLabel) :
    Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ :=
  projectionScale k • pairProjectors F.matrices a

private theorem scale_positive (k : ℕ) : 0 < projectionScale k := by
  unfold projectionScale
  positivity

private theorem real_factor_rank {A : Type*} [Fintype A] (X : Matrix A A ℂ)
    (scale : ℝ) (nonzero : scale ≠ 0) : (scale • X).rank = X.rank := by
  have scaled : scale • X = (scale:ℂ) • X := by
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hn : (scale:ℂ) ≠ 0 := by exact_mod_cast nonzero
  rw [scaled, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hn)]

theorem factor_positive (F : FourProjections k) (a : CellLabel) :
    (normalizedFactors F a).PosSemidef := by
  obtain ⟨i, sign⟩ := a
  apply Matrix.PosSemidef.smul _ (scale_positive k).le
  cases sign
  · exact positive_of_hermitian_idempotent (F.hermitian i) (F.idempotent i)
  · exact positive_of_hermitian_idempotent (Matrix.isHermitian_one.sub (F.hermitian i))
      (projection_complement (F.idempotent i))

theorem projection_factor_rank (F : FourProjections k) (a : CellLabel) :
    (normalizedFactors F a).rank ≤ k+1 := by
  unfold normalizedFactors
  rw [real_factor_rank _ _ (scale_positive k).ne']
  obtain ⟨i, sign⟩ := a
  cases sign
  · exact (F.rank i).trans_le (Nat.le_succ k)
  · change (1-F.matrices i).rank ≤ _
    have tr := trace_of_idempotent (projection_complement (F.idempotent i))
    rw [Matrix.trace_sub, Matrix.trace_one, trace_of_idempotent (F.idempotent i), F.rank i] at tr
    have eq : ((k+1:ℕ):ℂ) = ((1-F.matrices i).rank : ℂ) := by
      rw [← tr]
      simp
      ring
    exact (Nat.cast_injective (R:=ℂ) eq).symm.le

theorem normalized_factor_trace (F : FourProjections k) (a b : CellLabel) :
    trace (normalizedFactors F a * normalizedFactors F b) = (rationalTable k a b : ℂ) := by
  have oldTrace (i : Fin 4) : trace (F.matrices i) = (k:ℂ) := by
    rw [trace_of_idempotent (F.idempotent i), F.rank i]
  have total :
      (∑ i, F.matrices i) = (4*(k:ℂ)/(2*(k:ℂ)+1)) • (1 : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ) := by
    rw [F.total]
    ext i j
    simp [slope, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  obtain ⟨cross, same⟩ := F.pair_trace
  have known := normalized_symmetric_projection_pairing F.matrices F.idempotent oldTrace total cross same a b
  have sq : projectionScale k * projectionScale k = (16*(2*(k:ℝ)+1))⁻¹ := by
    unfold projectionScale
    rw [← pow_two, inv_pow, Real.sq_sqrt (by positivity)]
  unfold normalizedFactors
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, sq,
    Complex.real_smul]
  push_cast
  rw [← known, div_eq_mul_inv]
  ring

theorem source_pair (F : FourProjections k) (i : Fin 4) :
    pairSum (normalizedFactors F) i =
      projectionScale k • (1 : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℂ) := by
  change projectionScale k • F.matrices i +
    projectionScale k • (1-F.matrices i) = _
  rw [← smul_add]
  congr 1
  abel

theorem source_sum (F : FourProjections k) :
    plusSum (normalizedFactors F) = slope k • pairSum (normalizedFactors F) 0 := by
  change (∑ i, projectionScale k • F.matrices i) = _
  rw [← Finset.smul_sum, F.total, source_pair, smul_smul, smul_smul, mul_comm (projectionScale k) (slope k)]

theorem nonzero_source_pair (F : FourProjections k) :
    pairSum (normalizedFactors F) 0 ≠ 0 := by
  rw [source_pair]
  exact smul_ne_zero (scale_positive k).ne' one_ne_zero

theorem orthogonal_source_pair (F : FourProjections k) (i : Fin 4) :
    trace (normalizedFactors F (i,false) * normalizedFactors F (i,true))=0 := by
  rw [normalized_factor_trace]
  simp [rationalTable]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
