/- GID: D5/S3/VertexAlgebra/Moonshine/WeightFourChargeCorrection
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Ward block compression and a signed order-23 primary charge correction. -/

import D5.S3.VertexAlgebra.LatticeActualVertexAlgebra
import D5.S3.VertexAlgebra.StateField.BorcherdsPermutations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Omega original.

The weight-four space is compressed to its primary summand. The two Ward
blocks use the unnormalised derivative `d = L₋₁|P₃`: its Gram coefficient
is six, and the upward mode block is twice the primary product. Thus the
opposite block is minus one third of the adjoint product. Composing these
blocks, rather than assuming a compressed commutator, produces `2/3`.

The source-line trace formula and the same-charge crossing norm are explicit
hypotheses. In particular this module does not prove analytic VOA crossing,
construct an extremal VOA, or construct higher products or twisted intertwiners.

proof_shape: content. Pointwise block composition gives the descendant
correction. A cyclic induction recovers the signed trace and yields a
nonzero charge witness by the finite-sum bound.
admission_basis: escape-witness. The cyclic induction and quantitative
witness are consumed on the final proof path.
The ordinary trace is taken after restriction to one charge, so the charged
commutator contribution is retained.

Mathematical source: `weight-four-charge-correction-proof.txt`, together with
`level23-torus-trace.txt`, section 5, and `level23-weight-three-crossing.txt`
in the order-23 Moonshine research programme. The block identities use the
radial convention `aᵢ♯ = -a₋ᵢ`.
-/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Moonshine.WeightFourChargeCorrection

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open StateField.BorcherdsPermutations (modesOfStateField)
open scoped BigOperators

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {P Q : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]

/-- Fixed-weight coordinates. `P` is the weight-three primary space, `Q` the
weight-four primary space, and `descendant` is the unnormalised `L₋₁` map.
All mode products below use the supplied vertex algebra's actual state field. -/
structure WeightFourData (F : StateFieldVertexAlgebra V) (P Q : Type*)
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q] where
  primaryIncl : Q →ₗ[ℂ] V
  primaryProj : V →ₗ[ℂ] Q
  weightThreeIncl : P →ₗ[ℂ] V
  primary_retract : primaryProj.comp primaryIncl = LinearMap.id
  descendant_killed : primaryProj.comp (F.translation.comp weightThreeIncl) = 0
  chargePrimary : ZMod 23 → Submodule ℂ Q
  a : ZMod 23 → V
  a_zero : a 0 = 0
  w : ZMod 23 → V

namespace WeightFourData

variable {F : StateFieldVertexAlgebra V} (B : WeightFourData F P Q)

local notation "μ" => modesOfStateField F.stateField

/-- The derivative descendant uses the vertex algebra's actual translation. -/
def descendant : P →ₗ[ℂ] V := F.translation.comp B.weightThreeIncl

/-- The actual mode-one block from weight-three to weight-four primaries. -/
def raisingProduct (i : ZMod 23) : P →ₗ[ℂ] Q :=
  (B.primaryProj.comp (μ 1 (B.a i))).comp B.weightThreeIncl

/-- The actual primary block of the weight-three zero mode. -/
def primaryMode (i : ZMod 23) : Module.End ℂ Q :=
  (B.primaryProj.comp (μ 2 (B.a i))).comp B.primaryIncl

/-- The primary block of the neutral weight-five zero mode. -/
def neutralMode (i : ZMod 23) : Module.End ℂ Q :=
  (B.primaryProj.comp (μ 4 (B.w i))).comp B.primaryIncl

/-- The weight-four product of the two chosen charged states. -/
def product (i j : ZMod 23) : Q := B.primaryProj (μ 1 (B.a i) (B.a j))

/-- The neutral product with the radial adjoint of the first state. -/
def neutralProduct (i : ZMod 23) : Q :=
  B.primaryProj (μ 1 (B.a i) (-B.a (-i)))

/-- The squared product norm of total charge `t`, with first charge `i`. -/
def productNorm (t i : ZMod 23) : ℝ := ‖B.product i (t - i)‖ ^ 2

/-- The positive primary product Gram operator, before choosing a target charge. -/
def primaryGram (i : ZMod 23) : Module.End ℂ Q :=
  (B.raisingProduct i).comp (B.raisingProduct i).adjoint

/-- The correction includes the charged-mode commutator. -/
def correction (i : ZMod 23) : Module.End ℂ Q :=
  B.neutralMode i +
    ((B.primaryMode i).comp (B.primaryMode (-i)) -
      (B.primaryMode (-i)).comp (B.primaryMode i))

/-- Ordinary trace on one primary charge block, using orthogonal compression.
This definition does not replace a charge trace by a trace on all of `Q`. -/
def chargeTrace (t : ZMod 23) (A : Module.End ℂ Q) : ℂ :=
  letI : CompleteSpace (B.chargePrimary t) := FiniteDimensional.complete ℂ _
  LinearMap.trace ℂ (B.chargePrimary t)
    ((((B.chargePrimary t).orthogonalProjectionOnto.toLinearMap).comp A).comp
      (B.chargePrimary t).subtype)

/-- Real part of the charge-resolved correction trace. -/
def signedTrace (t i : ZMod 23) : ℝ := (B.chargeTrace t (B.correction i)).re

/-- Full opposite-charge commutator and the two precise Ward blocks.
`primary_action` states the full action on a primary vector, including the
derivative component; `descendant_action` states the projected reverse block.
The coefficient `-1/3 = -2/6` uses the derivative Gram coefficient six and
the radial adjoint sign. The compressed `2/3` identity is not a hypothesis. -/
structure WardBlocks : Prop where
  full_commutator : ∀ (i : ZMod 23) (x : V),
    μ 2 (B.a i) (μ 2 (B.a (-i)) x) -
      μ 2 (B.a (-i)) (μ 2 (B.a i) x) = -μ 4 (B.w i) x
  descendant_action : ∀ (i : ZMod 23) (b : P),
    B.primaryProj (μ 2 (B.a i) (B.descendant b)) = (2 : ℂ) • B.raisingProduct i b
  primary_action : ∀ (i : ZMod 23) (q : Q),
    μ 2 (B.a i) (B.primaryIncl q) =
      B.primaryIncl (B.primaryMode i q) -
        (1 / 3 : ℂ) • B.descendant ((B.raisingProduct (-i)).adjoint q)

private theorem projected_double_mode (ward : B.WardBlocks) (i j : ZMod 23) (q : Q) :
    B.primaryProj (μ 2 (B.a i) (μ 2 (B.a j) (B.primaryIncl q))) =
      B.primaryMode i (B.primaryMode j q) -
        (2 / 3 : ℂ) • B.raisingProduct i ((B.raisingProduct (-j)).adjoint q) := by
  rw [ward.primary_action j q]
  simp only [map_sub, map_smul]
  rw [ward.descendant_action]
  change B.primaryMode i (B.primaryMode j q) -
      (1 / 3 : ℂ) • ((2 : ℂ) • B.raisingProduct i ((B.raisingProduct (-j)).adjoint q)) = _
  module

/-- Compression of the full mode commutator. Each excursion through
`L₋₁ P₃` contributes `2 * (1/3) = 2/3`, with the adjoint sign retained. -/
theorem compressed_commutator (ward : B.WardBlocks) (i : ZMod 23) :
    B.correction i = (2 / 3 : ℂ) • (B.primaryGram i - B.primaryGram (-i)) := by
  apply LinearMap.ext
  intro q
  have raw := congrArg B.primaryProj (ward.full_commutator i (B.primaryIncl q))
  simp only [map_sub, map_neg] at raw
  rw [B.projected_double_mode ward i (-i) q,
    B.projected_double_mode ward (-i) i q] at raw
  simp only [neg_neg] at raw
  change B.primaryMode i (B.primaryMode (-i) q) -
      (2 / 3 : ℂ) • B.raisingProduct i ((B.raisingProduct i).adjoint q) -
      (B.primaryMode (-i) (B.primaryMode i q) -
        (2 / 3 : ℂ) • B.raisingProduct (-i) ((B.raisingProduct (-i)).adjoint q)) =
      -B.neutralMode i q at raw
  simp only [correction, primaryGram, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]
  linear_combination (norm := module) raw

private theorem chargeTrace_smul_sub (t : ZMod 23) (A C : Module.End ℂ Q) :
    B.chargeTrace t ((2 / 3 : ℂ) • (A - C)) =
      (2 / 3 : ℂ) * (B.chargeTrace t A - B.chargeTrace t C) := by
  simp [chargeTrace, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.comp_sub, LinearMap.sub_comp, smul_eq_mul]

private theorem charge_trace_difference (ward : B.WardBlocks)
    (symmetric : ∀ i j, B.product i j = B.product j i)
    (source_trace : ∀ t i,
      B.chargeTrace t (B.primaryGram i) = (B.productNorm t i : ℂ))
    (t i : ZMod 23) :
    B.chargeTrace t (B.correction i) =
      (((2 / 3 : ℝ) * (B.productNorm t i - B.productNorm t (i + t)) : ℝ) : ℂ) := by
  have reflection : B.productNorm t (-i) = B.productNorm t (i + t) := by
    unfold productNorm
    rw [show t - -i = i + t by abel, show t - (i + t) = -i by abel,
      symmetric (-i) (i + t)]
  rw [B.compressed_commutator ward i, B.chargeTrace_smul_sub,
    source_trace, source_trace, reflection]
  push_cast
  ring

private theorem signed_difference (ward : B.WardBlocks)
    (symmetric : ∀ i j, B.product i j = B.product j i)
    (source_trace : ∀ t i,
      B.chargeTrace t (B.primaryGram i) = (B.productNorm t i : ℂ))
    (t i : ZMod 23) :
    B.signedTrace t i = (2 / 3 : ℝ) * (B.productNorm t i - B.productNorm t (i + t)) := by
  unfold signedTrace
  rw [B.charge_trace_difference ward symmetric source_trace t i]
  simp only [Complex.ofReal_re]

private theorem signed_telescope (ward : B.WardBlocks)
    (symmetric : ∀ i j, B.product i j = B.product j i)
    (source_trace : ∀ t i,
      B.chargeTrace t (B.primaryGram i) = (B.productNorm t i : ℂ))
    (t : ZMod 23) (m : ℕ) :
    B.productNorm t (((m + 1 : ℕ) : ZMod 23) * t) =
      -(3 / 2 : ℝ) * ∑ r ∈ Finset.range m,
        B.signedTrace t (((r + 1 : ℕ) : ZMod 23) * t) := by
  induction m with
  | zero => simp [productNorm, product, B.a_zero]
  | succ m ih =>
    have step := B.signed_difference ward symmetric source_trace t
      (((m + 1 : ℕ) : ZMod 23) * t)
    have index : ((m + 1 : ℕ) : ZMod 23) * t + t =
        ((m + 1 + 1 : ℕ) : ZMod 23) * t := by
      push_cast
      ring
    rw [index] at step
    rw [Finset.sum_range_succ]
    linarith

/-- Every nonzero target charge has an explicitly signed correction of
magnitude at least `13/25212`. The statement also gives the exact cyclic
inverse and its eleven-step sum. The source-line trace formula expresses
the one-dimensional weight-three source blocks. The analytic same-charge
crossing norm is an input, not a conclusion of the compression argument. -/
theorem weight_four_charge_correction (ward : B.WardBlocks)
    (symmetric : ∀ i j, B.product i j = B.product j i)
    (source_trace : ∀ t i,
      B.chargeTrace t (B.primaryGram i) = (B.productNorm t i : ℂ))
    (same_charge : ∀ i : ZMod 23, i ≠ 0 →
      ‖B.product i i‖ ^ 2 = ‖B.neutralProduct i‖ ^ 2 + (13 / 1528 : ℝ))
    (t : ZMod 23) (ht : t ≠ 0) :
    (∀ i : ZMod 23, B.chargeTrace t (B.correction i) = (B.signedTrace t i : ℂ)) ∧
    (∀ m : ℕ, B.productNorm t (((m + 1 : ℕ) : ZMod 23) * t) =
      -(3 / 2 : ℝ) * ∑ r ∈ Finset.range m,
        B.signedTrace t (((r + 1 : ℕ) : ZMod 23) * t)) ∧
    (-(∑ r ∈ Finset.range 11,
        B.signedTrace t (((r + 1 : ℕ) : ZMod 23) * t)) =
      (2 / 3 : ℝ) * ‖B.neutralProduct ((12 : ZMod 23) * t)‖ ^ 2 + 13 / 2292) ∧
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 11 ∧ (r : ZMod 23) * t ≠ 0 ∧
      B.signedTrace t ((r : ZMod 23) * t) ≤ -(13 / 25212 : ℝ) ∧
      (13 / 25212 : ℝ) ≤ |B.signedTrace t ((r : ZMod 23) * t)| ∧
      (13 / 25212 : ℝ) ≤ ‖B.chargeTrace t (B.correction ((r : ZMod 23) * t))‖ := by
  classical
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  have trace_real (i : ZMod 23) :
      B.chargeTrace t (B.correction i) = (B.signedTrace t i : ℂ) := by
    rw [B.charge_trace_difference ward symmetric source_trace t i,
      B.signed_difference ward symmetric source_trace t i]
  have inverse := B.signed_telescope ward symmetric source_trace t
  have two_twelve : (2 : ZMod 23) * 12 = 1 := by decide
  have half_ne : (12 : ZMod 23) * t ≠ 0 :=
    mul_ne_zero (by decide) ht
  have half_complement : t - (12 : ZMod 23) * t = 12 * t := by
    apply sub_eq_iff_eq_add.mpr
    calc
      t = ((2 : ZMod 23) * 12) * t := by rw [two_twelve, one_mul]
      _ = 12 * t + 12 * t := by ring
  have half_norm : B.productNorm t ((12 : ZMod 23) * t) =
      ‖B.neutralProduct ((12 : ZMod 23) * t)‖ ^ 2 + (13 / 1528 : ℝ) := by
    simpa only [productNorm, half_complement] using same_charge (12 * t) half_ne
  have recover_half := inverse 11
  change B.productNorm t ((12 : ZMod 23) * t) = _ at recover_half
  rw [half_norm] at recover_half
  have sum_identity : -(∑ r ∈ Finset.range 11,
        B.signedTrace t (((r + 1 : ℕ) : ZMod 23) * t)) =
      (2 / 3 : ℝ) * ‖B.neutralProduct ((12 : ZMod 23) * t)‖ ^ 2 + 13 / 2292 := by
    linarith
  refine ⟨trace_real, inverse, sum_identity, ?_⟩
  have exists_small : ∃ r ∈ Finset.range 11,
      B.signedTrace t (((r + 1 : ℕ) : ZMod 23) * t) ≤ -(13 / 25212 : ℝ) := by
    by_contra h
    have strict : (∑ _r ∈ Finset.range 11, -(13 / 25212 : ℝ)) <
        ∑ r ∈ Finset.range 11, B.signedTrace t (((r + 1 : ℕ) : ZMod 23) * t) := by
      apply Finset.sum_lt_sum_of_nonempty ⟨0, by norm_num⟩
      intro r hr
      exact lt_of_not_ge fun hle => h ⟨r, hr, hle⟩
    norm_num at strict
    simp only [Nat.cast_add, Nat.cast_one] at sum_identity
    have positive := sq_nonneg ‖B.neutralProduct ((12 : ZMod 23) * t)‖
    linarith
  obtain ⟨r, hr, hsmall⟩ := exists_small
  have hrange : r < 11 := Finset.mem_range.mp hr
  have scalar_ne : ((r + 1 : ℕ) : ZMod 23) ≠ 0 := by
    intro hzero
    have bound : r + 1 < 23 := by omega
    have val_eq := congrArg (fun z : ZMod 23 => z.val) hzero
    change ((r + 1 : ℕ) : ZMod 23).val = (0 : ZMod 23).val at val_eq
    rw [ZMod.val_natCast_of_lt bound, ZMod.val_zero] at val_eq
    omega
  have abs_bound := neg_le_abs (B.signedTrace t (((r + 1 : ℕ) : ZMod 23) * t))
  refine ⟨r + 1, by omega, by omega, mul_ne_zero scalar_ne ht, hsmall, ?_, ?_⟩
  · linarith
  · have real_bound := Complex.abs_re_le_norm
      (B.chargeTrace t (B.correction (((r + 1 : ℕ) : ZMod 23) * t)))
    change |B.signedTrace t (((r + 1 : ℕ) : ZMod 23) * t)| ≤ _ at real_bound
    linarith

#print axioms compressed_commutator
#print axioms weight_four_charge_correction

end WeightFourData

end

end D5.S3.VertexAlgebra.Moonshine.WeightFourChargeCorrection
