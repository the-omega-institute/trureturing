/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48CasimirCommutatorScalarity
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: All-offset scalarity of the compressed Casimir self-commutator. -/

import D5.S3.VertexAlgebra.StateField.C48WeightNineCommutatorGram
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Vandermonde

/-! The low-weight self-OPE terms are scalar by hypothesis. Modulo scalar
operators, the ordinary Borcherds commutator is determined by six offsets. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirCommutatorScalarity

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open StateFieldResidueReconstruction (integerBinomial)
open C48WeightNinePrimaryRank (primarySpace)
open C48WeightNineCommutatorGram
open Polynomial
open scoped BigOperators

open private finite_borcherds_commutator from
  D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}

local notation "P[" n "]" => primarySpace G ω n
local notation "I₃" => (LinearMap.id : Module.End ℂ P[3])

private def primaryInGrade (n : ℕ) : P[n] →ₗ[ℂ] G.grade n :=
  Submodule.inclusion fun _ h => h.1

private def compress (π₃ : G.grade 3 →ₗ[ℂ] P[3]) :
    Module.End ℂ (G.grade 3) →ₗ[ℂ] Module.End ℂ P[3] :=
  (LinearMap.llcomp ℂ _ _ _ π₃).comp
    ((LinearMap.llcomp ℂ _ _ _).flip (primaryInGrade 3))

/-- The actual ordinary self-commutator on grade three with mode indices
`11 + t` and `11 - t`, compressed to the weight-three primaries. -/
def compressedCommutatorAt (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3])
    (t : ℤ) : Module.End ℂ P[3] :=
  let hK := (primaryInGrade 12 K).property
  compress π₃ (G.modeProduct hK hK 3 (3 + t) - G.modeProduct hK hK 3 (3 - t))

/-- The signed-offset definition restricts to the existing six commutators. -/
theorem compressedCommutatorAt_fin (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3])
    (x : Fin 6) :
    compressedCommutatorAt K π₃ ((x.val : ℤ) + 1) = compressedCommutator K π₃ x := by
  ext a
  rfl

/-- Compress the ordinary zero mode of the unprojected self-OPE state `Kⱼ K`. -/
def compressedSelfOPEZeroMode (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3])
    (j : ℕ) : Module.End ℂ P[3] :=
  let hK := (primaryInGrade 12 K).property
  compress π₃ (G.iterateBlock hK hK (j + 1) 3)

private theorem commutator_neg (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3]) (t : ℤ) :
    compressedCommutatorAt K π₃ (-t) = -compressedCommutatorAt K π₃ t := by
  simp [compressedCommutatorAt, ← sub_eq_add_neg, neg_sub]

private theorem commutator_expansion (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3]) (t : ℤ) :
    compressedCommutatorAt K π₃ t =
      ∑ j ∈ Finset.range 24, integerBinomial (11 + t) j • compressedSelfOPEZeroMode K π₃ j := by
  let hK := (primaryInGrade 12 K).property
  have h := congrArg (compress π₃)
    (finite_borcherds_commutator G (h := 12) (k := 12) hK hK 3 t)
  rw [show ((12 : ℕ) : ℤ) - 1 = 11 by decide, show 12 + 12 = (24 : ℕ) by decide] at h
  simp only [map_sum, map_smul] at h
  exact h

private def choosePolynomial (j : ℕ) : ℂ[X] :=
  C (j.factorial : ℂ)⁻¹ * (descPochhammer ℂ j).comp (X + C 11)

private theorem choosePolynomial_eval (j : ℕ) (t : ℤ) :
    (choosePolynomial j).eval (t : ℂ) = integerBinomial (11 + t) j := by
  unfold choosePolynomial integerBinomial
  change _ = (Int.castRingHom ℂ) (Ring.choose (11 + t) j)
  rw [Ring.map_choose]
  change _ = Ring.choose ((↑(11 + t) : ℂ)) j
  rw [show (↑(11 + t) : ℂ) = (t : ℂ) + 11 by push_cast; ring,
    Ring.choose_eq_smul, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C, smul_eq_mul]
  rw [← eval₂_smulOneHom_eq_smeval, ← eval_map, descPochhammer_map]

private theorem choosePolynomial_natDegree (j : ℕ) : (choosePolynomial j).natDegree ≤ j := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  rw [descPochhammer_natDegree, natDegree_X_add_C, mul_one]

private theorem sum_range_pairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (∑ j ∈ Finset.range (2 * n), f j) =
      ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

-- Antisymmetrization keeps exactly the six odd coefficients.
private theorem antisymmetrized_eval (p : ℂ[X]) (hp : p.natDegree < 12) (z : ℂ) :
    (p.eval z - p.eval (-z)) / 2 =
      z * ∑ i : Fin 6, (z ^ 2) ^ i.val * p.coeff (2 * i.val + 1) := by
  rw [eval_eq_sum_range' hp z, eval_eq_sum_range' hp (-z), ← Finset.sum_sub_distrib,
    Finset.sum_div, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => z * ((z ^ 2) ^ i * p.coeff (2 * i + 1)))]
  change (∑ j ∈ Finset.range (2 * 6), (p.coeff j * z ^ j - p.coeff j * (-z) ^ j) / 2) = _
  rw [sum_range_pairs]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ (-z) (2 * i), pow_succ z (2 * i), pow_mul (-z) 2 i, pow_mul z 2 i, neg_sq]
  ring

private def offset (x : Fin 6) : ℂ := (x.val : ℂ) + 1

private theorem offset_sq_injective : Function.Injective fun x : Fin 6 => offset x ^ 2 := by
  intro a b hab
  apply Fin.ext
  change ((a.val : ℂ) + 1) ^ 2 = ((b.val : ℂ) + 1) ^ 2 at hab
  have h : (a.val + 1) ^ 2 = (b.val + 1) ^ 2 := by exact_mod_cast hab
  exact Nat.add_right_cancel (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) h)

/-- If the self-OPE zero modes of weights zero through eleven are scalar,
scalarity at the first six positive offsets forces scalarity at every signed offset. -/
theorem compressedCommutatorAt_scalar (K : P[12]) (π₃ : G.grade 3 →ₗ[ℂ] P[3])
    (tail : ∀ j : ℕ, 12 ≤ j → j < 24 →
      ∃ c : ℂ, compressedSelfOPEZeroMode K π₃ j = c • I₃)
    (low : ∀ x : Fin 6, ∃ c : ℂ, compressedCommutator K π₃ x = c • I₃) :
    ∀ t : ℤ, ∃ c : ℂ, compressedCommutatorAt K π₃ t = c • I₃ := by
  let S : Submodule ℂ (Module.End ℂ P[3]) := ℂ ∙ I₃
  let Q (t : ℤ) := S.mkQ (compressedCommutatorAt K π₃ t)
  have scalar (A : Module.End ℂ P[3]) : S.mkQ A = 0 ↔ ∃ c : ℂ, A = c • I₃ := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have expansion (t : ℤ) : Q t = ∑ j ∈ Finset.range 12,
      integerBinomial (11 + t) j • S.mkQ (compressedSelfOPEZeroMode K π₃ j) := by
    simp only [Q, commutator_expansion, map_sum, map_smul]
    refine (Finset.sum_subset (Finset.range_mono (by decide)) fun j hj hlow => ?_).symm
    rw [(scalar _).mpr (tail j (by simpa using hlow) (Finset.mem_range.mp hj)), smul_zero]
  have odd (t : ℤ) : Q (-t) = -Q t := by simp [Q, commutator_neg]
  let b := Module.Free.chooseBasis ℂ (Module.End ℂ P[3] ⧸ S)
  intro t
  apply (scalar _).mp
  change Q t = 0
  apply b.ext_elem_iff.mpr
  intro i
  let p : ℂ[X] := ∑ j ∈ Finset.range 12,
    C (b.repr (S.mkQ (compressedSelfOPEZeroMode K π₃ j)) i) * choosePolynomial j
  have degree : p.natDegree < 12 := by
    refine lt_of_le_of_lt (b := 11) (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_) (by decide)
    exact (natDegree_C_mul_le _ _).trans ((choosePolynomial_natDegree j).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have read (s : ℤ) : p.eval (s : ℂ) = b.repr (Q s) i := by
    simp only [p, expansion, eval_finsetSum, eval_mul, eval_C, choosePolynomial_eval,
      map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have interpolate (s : ℤ) : b.repr (Q s) i =
      (s : ℂ) * ∑ k : Fin 6, ((s : ℂ) ^ 2) ^ k.val * p.coeff (2 * k.val + 1) := by
    have h := antisymmetrized_eval p degree (s : ℂ)
    rw [← Int.cast_neg, read, read, odd, map_neg, Finsupp.neg_apply] at h
    rw [show (b.repr (Q s) i - -b.repr (Q s) i) / 2 = b.repr (Q s) i by ring] at h
    exact h
  have coeffZero := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
    (v := fun k : Fin 6 => p.coeff (2 * k.val + 1)) offset_sq_injective (fun x => by
      have hx := interpolate ((x.val : ℤ) + 1)
      have hQ : Q ((x.val : ℤ) + 1) = 0 := (scalar _).mpr (by
        rw [compressedCommutatorAt_fin]
        exact low x)
      rw [hQ, map_zero, Finsupp.zero_apply] at hx
      push_cast at hx
      change 0 = offset x * _ at hx
      have nonzero : offset x ≠ 0 := by
        unfold offset
        exact_mod_cast (Nat.succ_ne_zero x.val)
      exact (mul_eq_zero.mp hx.symm).resolve_left nonzero)
  simp [interpolate, congrFun coeffZero]

/-- The weight-nine Ward readouts and their projected Gram supply the six
scalar commutators needed for all-offset scalarity. -/
theorem compressedCommutatorAt_scalar_of_ward (K : P[12])
    (π₃ : G.grade 3 →ₗ[ℂ] P[3]) (π₉ : G.grade 9 →ₗ[ℂ] P[9])
    (π : ∀ k : Fin 6, G.grade (channelWeight k) →ₗ[ℂ] P[channelWeight k])
    {form : LinearMap.BilinForm ℂ V} {v : Fin 6 → ℂ} {coeff : Fin 6 → Fin 6 → ℂ}
    (readouts : CommutatorWardReadouts K π₃ π₉ π form v coeff)
    (gram : ProjectedCasimirGram K π₃ π₉ π form)
    (tail : ∀ j : ℕ, 12 ≤ j → j < 24 →
      ∃ c : ℂ, compressedSelfOPEZeroMode K π₃ j = c • I₃) :
    ∀ t : ℤ, ∃ c : ℂ, compressedCommutatorAt K π₃ t = c • I₃ := by
  apply compressedCommutatorAt_scalar K π₃ tail
  intro x
  by_cases hx : x = 5
  · subst x
    rw [readouts.sixth, gram.compressedGram, ← add_smul]
    exact ⟨_, rfl⟩
  · exact ⟨_, readouts.low x (lt_of_le_of_ne (Fin.le_last x) hx)⟩

#print axioms compressedCommutatorAt
#print axioms compressedCommutatorAt_fin
#print axioms compressedSelfOPEZeroMode
#print axioms compressedCommutatorAt_scalar
#print axioms compressedCommutatorAt_scalar_of_ward

end

end D5.S3.VertexAlgebra.StateField.C48CasimirCommutatorScalarity
