/- GID: D5/S3/Arith/Coding/MaZhangDuCubicDistanceRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/Coding/MaZhangDuCubicDistanceRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Coding/MaZhangDuCubicDistanceRefutation.claim; result=D5/S3/Arith/Coding/MaZhangDuCubicDistanceRefutation.result; claim=D5/S3/Arith/Coding/MaZhangDuCubicDistanceRefutation.claim
   digest: A weight-twelve word at p = 37 refutes the conjectured double circulant cubic residue code distance. -/

/-
proof_shape: result: content via coefficient reduction in the cyclic quotient and kernel enumeration.
escape_witness: none claimed for admission.
admission_basis: open-problem-resolution (#44862)
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-! Ma–Zhang–Du, arXiv:2612.19877v1, Definition 1 and Conjecture 1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace MaZhangDuCubicDistance

open Finset Polynomial
open scoped BigOperators

private abbrev Binary := ZMod 2
private abbrev Vector (p : ℕ) := Fin p → Binary

private def convolution {p : ℕ} (a b : Vector p) : Vector p :=
  fun k => ∑ i : Fin p, ∑ j : Fin p, if i + j = k then a i * b j else 0

private def indicator {p : ℕ} (s : List (Fin p)) : Vector p :=
  fun i => if i ∈ s then 1 else 0

private def cubicResidue {p : ℕ} (i : Fin p) : Prop :=
  ∃ x : Fin p, x.val ≠ 0 ∧ (x.val : ZMod p) ^ 3 = (i.val : ZMod p)

private instance {p : ℕ} (i : Fin p) : Decidable (cubicResidue i) :=
  inferInstanceAs (Decidable (∃ x : Fin p,
    x.val ≠ 0 ∧ (x.val : ZMod p) ^ 3 = (i.val : ZMod p)))

private def residueVector (p : ℕ) : Vector p :=
  fun i => if cubicResidue i then 1 else 0

private def weight {p : ℕ} (v : Vector p) : ℕ :=
  (univ.filter fun i => v i ≠ 0).card

private def inputSupport : List (Fin 37) := [1, 10, 11, 26, 27, 36]
private def residueSupport : List (Fin 37) := [1, 6, 8, 10, 11, 14, 23, 26, 27, 29, 31, 36]
private def productSupport : List (Fin 37) := [9, 12, 16, 21, 25, 28]

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem prime37 : Nat.Prime 37 := by decide

private theorem odd37 : Odd (37 : ℕ) := ⟨18, by decide⟩

private theorem residueVector37 : residueVector 37 = indicator residueSupport := by
  funext i
  exact (by decide +kernel : ∀ k : Fin 37, residueVector 37 k = indicator residueSupport k) i

private theorem convolution37 :
    convolution (indicator inputSupport) (indicator residueSupport) =
      indicator productSupport := by
  funext i
  exact (by decide +kernel : ∀ k : Fin 37,
    convolution (indicator inputSupport) (indicator residueSupport) k =
      indicator productSupport k) i

private theorem inputWeight : weight (indicator inputSupport) = 6 := by decide +kernel
private theorem productWeight : weight (indicator productSupport) = 6 := by decide +kernel

private noncomputable def modulus (p : ℕ) : Binary[X] := X ^ p - 1

private abbrev CyclicRing (p : ℕ) := AdjoinRoot (modulus p)

private theorem modulus_monic {p : ℕ} (hp : 0 < p) : (modulus p).Monic := by
  simpa [modulus] using monic_X_pow_sub_C (1 : Binary) hp.ne'

private noncomputable def encode {p : ℕ} (a : Vector p) : CyclicRing p :=
  AdjoinRoot.mk (modulus p) (Polynomial.ofFn p a)

private noncomputable def decode {p : ℕ} (hp : 0 < p) : CyclicRing p →ₗ[Binary] Vector p :=
  (Polynomial.toFn p).comp (AdjoinRoot.modByMonicHom (modulus_monic hp))

private theorem decode_encode {p : ℕ} (hp : 0 < p) (a : Vector p) :
    decode hp (encode a) = a := by
  change Polynomial.toFn p (AdjoinRoot.modByMonicHom (modulus_monic hp)
    (AdjoinRoot.mk (modulus p) (Polynomial.ofFn p a))) = a
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (modulus_monic hp)).2]
  · exact Polynomial.toFn_comp_ofFn_eq_id p a
  · have hd : (modulus p).degree = p := by
      simpa [modulus] using degree_X_pow_sub_C hp (1 : Binary)
    rw [hd]
    exact Polynomial.ofFn_degree_lt a

private theorem root_pow_period (p : ℕ) : (AdjoinRoot.root (modulus p)) ^ p = 1 := by
  have hz : AdjoinRoot.mk (modulus p) (modulus p) = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk (modulus p) (X ^ p - 1) = 0 at hz
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at hz

private theorem mk_monomial_wrap {p : ℕ} (n : ℕ) (c : Binary) :
    AdjoinRoot.mk (modulus p) (monomial n c) =
      AdjoinRoot.mk (modulus p) (monomial (n % p) c) := by
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X]
  congr 1
  conv_lhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, root_pow_period, one_pow, mul_one]

private theorem decode_monomial {p : ℕ} (hp : 0 < p) (n : ℕ) (c : Binary) (k : Fin p) :
    decode hp (AdjoinRoot.mk (modulus p) (monomial n c)) k =
      if n % p = k.val then c else 0 := by
  rw [mk_monomial_wrap]
  let i : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
  let v : Vector p := fun k => if i = k then c else 0
  have h : Polynomial.ofFn p v = monomial (n % p) c := by
    ext j
    by_cases hj : j < p
    · rw [ofFn_coeff_eq_val_of_lt _ hj, coeff_monomial]
      simp [v, i, Fin.mk.injEq]
    · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj), coeff_monomial]
      exact (ite_eq_right (show n % p ≠ j from fun he => hj (he ▸ Nat.mod_lt n hp))).symm
  rw [← h]
  change decode hp (encode v) k = _
  rw [decode_encode]
  simp only [v, i, Fin.ext_iff]

private theorem decode_mul_encode {p : ℕ} (hp : 0 < p) (a b : Vector p) :
    decode hp (encode a * encode b) = convolution a b := by
  funext k
  simp only [encode, ofFn_eq_sum_monomial, ← map_mul, sum_mul, mul_sum,
    monomial_mul_monomial, map_sum, Finset.sum_apply, convolution]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [decode_monomial]
  simp only [Fin.ext_iff, Fin.val_add]

private noncomputable def residuePolynomial (p : ℕ) : CyclicRing p :=
  encode (residueVector p)

private noncomputable def codeword {p : ℕ} (a : CyclicRing p) : CyclicRing p × CyclicRing p :=
  (a, a * residuePolynomial p)

private noncomputable def wordWeight {p : ℕ} (hp : 0 < p) (w : CyclicRing p × CyclicRing p) : ℕ :=
  weight (decode hp w.1) + weight (decode hp w.2)

private noncomputable def minimumDistance {p : ℕ} (hp : 0 < p) : ℕ :=
  sInf {n | ∃ a : CyclicRing p, a ≠ 0 ∧ wordWeight hp (codeword a) = n}

/-- Ma–Zhang–Du, arXiv:2612.19877v1, Conjecture 1. -/
def claim : Prop :=
  ∀ (p : ℕ) (s t : ℤ) (hPrime : p.Prime),
    Odd p → p % 3 = 1 → s % 3 = 1 →
    4 * (p : ℤ) = s ^ 2 + 27 * t ^ 2 → Odd s → Odd t →
    minimumDistance hPrime.pos = (p + 2) / 3

private noncomputable def witness : CyclicRing 37 := encode (indicator inputSupport)

private theorem witness_ne_zero : witness ≠ 0 := by
  intro hz
  have h := congrArg (fun a => decode prime37.pos a 1) hz
  change decode prime37.pos (encode (indicator inputSupport)) 1 = _ at h
  rw [decode_encode, map_zero, Pi.zero_apply] at h
  have ho : indicator inputSupport 1 = 1 := by decide
  exact one_ne_zero (ho.symm.trans h)

private theorem witness_product :
    decode prime37.pos (witness * residuePolynomial 37) = indicator productSupport := by
  unfold witness residuePolynomial
  rw [decode_mul_encode, residueVector37, convolution37]

private theorem witness_weight : wordWeight prime37.pos (codeword witness) = 12 := by
  change weight (decode prime37.pos witness) +
    weight (decode prime37.pos (witness * residuePolynomial 37)) = 12
  rw [witness, decode_encode]
  change weight (indicator inputSupport) +
    weight (decode prime37.pos (witness * residuePolynomial 37)) = 12
  rw [witness_product, inputWeight, productWeight]

private theorem minimumDistance37_le : minimumDistance prime37.pos ≤ 12 := by
  apply Nat.sInf_le
  exact ⟨witness, witness_ne_zero, witness_weight⟩

theorem result : ¬ claim := by
  intro h
  have he := h 37 (-11) 1 prime37 odd37 (by decide) (by decide) (by decide)
    ⟨-6, by decide⟩ ⟨0, by decide⟩
  have h13 : (37 + 2) / 3 = 13 := by decide
  rw [h13] at he
  exact (by decide : ¬ (13 : ℕ) ≤ 12) (he ▸ minimumDistance37_le)

end MaZhangDuCubicDistance
