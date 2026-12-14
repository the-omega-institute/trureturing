/- GID: D5/S3/Arith/FiniteFields/DuttaStanicaMandalDOShiftRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/FiniteFields/DuttaStanicaMandalDOShiftRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.FieldTheory.Finite.Extension]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/FiniteFields/DuttaStanicaMandalDOShiftRefutation.claim; result=D5/S3/Arith/FiniteFields/DuttaStanicaMandalDOShiftRefutation.result; claim=D5/S3/Arith/FiniteFields/DuttaStanicaMandalDOShiftRefutation.claim
   digest: A binary Dembowski–Ostrom permutation has good and bad nonzero shifts at one scalar. -/

import D5.S3.Geometry.FiniteGeometry.HegerNagy.BinaryCertificates

/-! # The Dembowski–Ostrom shift dichotomy

Dutta, Stănică and Mandal, arXiv:2602.21632v1, Theorem 3.8 gives a
fixed-scalar dichotomy for monomial permutations in characteristic two.
Problem 3.15(2) asks about extending it to other classes. Here the proposed
extension concerns permutations of the strict form in Equation (6),
with exponent pairs 0 ≤ i < j < n and no linear or constant term.
Theorem 3.25 treats perfect c-nonlinearity for permutations of that form.
-/

namespace D5.S3.Arith.FiniteFields.DuttaStanicaMandalDOShiftRefutation

open Polynomial ArcArithmetic
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

private def doEval {K : Type} [Field K] {n : ℕ}
    (coeff : Fin n × Fin n → K) (x : K) : K :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2),
    coeff e * x ^ (2 ^ e.1.val + 2 ^ e.2.val)

/-- The all-or-none nonzero-shift dichotomy for the permutation branch of Equation (6). -/
def claim : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2], ∀ n : ℕ, 0 < n → Nat.card K = 2 ^ n →
    ∀ (coeff : Fin n × Fin n → K), Function.Bijective (doEval coeff) →
    ∀ c : K, c ≠ 0 → c ≠ 1 →
      (∀ a : K, a ≠ 0 →
        Function.Bijective (fun x : K => doEval coeff (x + a) - c * doEval coeff x)) ∨
      (∀ a : K, a ≠ 0 →
        ¬ Function.Bijective (fun x : K => doEval coeff (x + a) - c * doEval coeff x))

private noncomputable abbrev modulus : (ZMod 2)[X] := binaryPolynomial 6 67

private theorem modulus_spec : Irreducible modulus ∧ modulus.natDegree = 6 :=
  irreducible_of_modulusCheck (m := 6) (f := 67) (by decide) rfl

private theorem decode_modulus {R : Type} [CommRing R] (t : R) :
    decode t 7 67 = t ^ 6 + t + 1 := by
  simp only [decode, Finset.sum_range_succ, Finset.sum_range_zero]
  change (((((((0 : R) + t ^ 0) + t ^ 1) + 0) + 0) + 0) + 0) + t ^ 6 = _
  simp only [zero_add, pow_zero, pow_one, add_zero]
  ac_rfl

private theorem modulus_eq : modulus = X ^ 6 + X + 1 := decode_modulus X

private instance : Fact (Irreducible modulus) := ⟨modulus_spec.1⟩

private abbrev K := AdjoinRoot modulus

private instance : CharP K 2 :=
  charP_of_injective_ringHom (AdjoinRoot.of modulus).injective 2

private noncomputable instance : Fintype K :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasis modulus_spec.1.ne_zero).basis.equivFun.symm.toEquiv

private theorem card_K : Nat.card K = 2 ^ 6 := by
  have hfin : Module.finrank (ZMod 2) K = 6 :=
    (AdjoinRoot.powerBasis modulus_spec.1.ne_zero).finrank.trans modulus_spec.2
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hfin, Nat.card_zmod]

private noncomputable abbrev θ : K := AdjoinRoot.root modulus

private theorem root_equation : θ ^ 6 + θ + 1 = 0 := by
  calc
    θ ^ 6 + θ + 1 = AdjoinRoot.mk modulus (X ^ 6 + X + 1) := by
      simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one]
    _ = 0 := by rw [← modulus_eq, AdjoinRoot.mk_self]

private theorem root_mask_zero : decode θ 7 67 = 0 :=
  (decode_modulus θ).trans root_equation

private theorem modulus_lo : 2 ^ 6 ≤ (67 : ℕ) := by decide
private theorem modulus_hi : (67 : ℕ) < 2 ^ (6 + 1) := by decide

-- Codes are binary coefficients in the power basis of the quotient.
private abbrev Code := Fin 64

private noncomputable def elem (a : Code) : K := decode θ 6 a.val

private theorem elem_zero : elem 0 = 0 := decode_zero θ 6
private theorem elem_one : elem 1 = 1 := decode_one θ (by decide)
private theorem elem_two : elem 2 = θ := ArcArithmetic.decode_X θ (by decide)

private theorem elem_three : elem 3 = θ + 1 := by
  change decode θ 6 ((2 : ℕ).xor 1) = _
  exact (decode_xor θ 6 2 1).trans (congrArg₂ (· + ·) elem_two elem_one)

private theorem elem_six : elem 6 = θ ^ 2 + θ := by
  have hfour : elem 4 = θ ^ 2 := by
    change decode θ 6 4 = θ ^ 2
    rw [decode_extend θ (m := 3) (by decide : (4 : ℕ) < 2 ^ 3) (by decide : 3 ≤ 6)]
    exact ArcArithmetic.decode_two_pow θ 2
  change decode θ 6 ((4 : ℕ).xor 2) = _
  exact (decode_xor θ 6 4 2).trans (congrArg₂ (· + ·) hfour elem_two)

private theorem elem_eight : elem 8 = θ ^ 3 := by
  change decode θ 6 8 = θ ^ 3
  rw [decode_extend θ (m := 4) (by decide : (8 : ℕ) < 2 ^ 4) (by decide : 4 ≤ 6)]
  exact ArcArithmetic.decode_two_pow θ 3

private theorem elem_ten : elem 10 = θ ^ 3 + θ := by
  change decode θ 6 ((8 : ℕ).xor 2) = _
  exact (decode_xor θ 6 8 2).trans (congrArg₂ (· + ·) elem_eight elem_two)

private theorem elem_bijective : Function.Bijective elem := by
  refine (Nat.bijective_iff_injective_and_card elem).2 ⟨?_, ?_⟩
  · intro a b hab
    apply Fin.ext
    by_contra hne
    have hxor : a.val.xor b.val ≠ 0 := by
      intro hz
      apply hne
      have hl := congrArg (fun n : ℕ => n.xor b.val) hz
      simpa [Nat.xor_assoc] using hl
    have hzero : decode θ 6 (a.val.xor b.val) = 0 := by
      rw [decode_xor]
      change elem a + elem b = 0
      rw [hab, CharTwo.add_self_eq_zero]
    exact ArcArithmetic.decode_ne_zero modulus_lo modulus_hi
      (Nat.xor_lt_two_pow a.isLt b.isLt) hxor hzero
  · rw [Nat.card_fin, card_K]
    decide

private def addCode (a b : Code) : Code :=
  ⟨a.val.xor b.val, Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt⟩

private def mulCode (a b : Code) : Code :=
  ⟨multiply 64 67 6 a.val b.val,
    (ArcArithmetic.decode_multiply θ modulus_lo modulus_hi root_mask_zero 6 a.isLt b.isLt).1⟩

private def powCode (a e : Code) : Code :=
  ⟨ArcArithmetic.power 64 67 6 6 a.val e.val,
    (ArcArithmetic.decode_power θ modulus_lo modulus_hi root_mask_zero
      (by decide) 6 a.isLt e.isLt).1⟩

private theorem elem_add (a b : Code) : elem (addCode a b) = elem a + elem b :=
  decode_xor θ 6 a.val b.val

private theorem elem_mul (a b : Code) : elem (mulCode a b) = elem a * elem b :=
  (ArcArithmetic.decode_multiply θ modulus_lo modulus_hi root_mask_zero 6 a.isLt b.isLt).2

private theorem elem_pow (a e : Code) : elem (powCode a e) = elem a ^ e.val :=
  (ArcArithmetic.decode_power θ modulus_lo modulus_hi root_mask_zero (by decide) 6 a.isLt e.isLt).2

private def evalCode (x : Code) : Code :=
  addCode (addCode (powCode x 3) (mulCode 3 (powCode x 10))) (mulCode 8 (powCode x 17))

private def shiftCode (a x : Code) : Code :=
  addCode (evalCode (addCode x a)) (mulCode 2 (evalCode x))

private noncomputable def witness (x : K) : K :=
  x ^ 3 + (θ + 1) * x ^ 10 + θ ^ 3 * x ^ 17

private theorem eval_sound (x : Code) : elem (evalCode x) = witness (elem x) := by
  simp only [evalCode, witness, elem_add, elem_mul, elem_pow, elem_three, elem_eight]
  rfl

private theorem shift_sound (a x : Code) :
    elem (shiftCode a x) = witness (elem x + elem a) - θ * witness (elem x) := by
  simp only [shiftCode, elem_add, elem_mul, eval_sound, elem_two, CharTwo.sub_eq_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- The kernel checks all 64 evaluations for distinctness.
private theorem eval_injective : Function.Injective evalCode :=
  List.nodup_ofFn.mp (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- The kernel checks all 64 shifted evaluations for distinctness.
private theorem good_shift_injective : Function.Injective (shiftCode 10) :=
  List.nodup_ofFn.mp (by decide +kernel)

private theorem bad_shift_collision : shiftCode 1 6 = shiftCode 1 8 := by
  have hl : shiftCode 1 6 = 52 := by decide +kernel
  have hr : shiftCode 1 8 = 52 := by decide +kernel
  exact hl.trans hr.symm

private theorem lift_bijective {g : Code → Code} {f : K → K} (hg : Function.Injective g)
    (h : ∀ x, elem (g x) = f (elem x)) : Function.Bijective f := by
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := elem_bijective.surjective x
    obtain ⟨b, rfl⟩ := elem_bijective.surjective y
    rw [← h a, ← h b] at hxy
    exact congrArg elem (hg (elem_bijective.injective hxy))
  · intro y
    obtain ⟨a, rfl⟩ := elem_bijective.surjective y
    obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.mp hg) a
    exact ⟨elem b, (h b).symm.trans (congrArg elem hb)⟩

private noncomputable def coefficients (e : Fin 6 × Fin 6) : K :=
  if e = (0, 1) then 1 else if e = (1, 3) then θ + 1 else if e = (0, 4) then θ ^ 3 else 0

private theorem witness_shape : doEval coefficients = witness := by
  funext x
  let support : Finset (Fin 6 × Fin 6) := {(0, 1), (1, 3), (0, 4)}
  have hsubset : support ⊆ Finset.univ.filter (fun e : Fin 6 × Fin 6 => e.1 < e.2) := by
    dsimp only [support]
    decide
  calc
    doEval coefficients x =
      ∑ e ∈ support, coefficients e * x ^ (2 ^ e.1.val + 2 ^ e.2.val) := by
        symm
        unfold doEval
        apply Finset.sum_subset hsubset
        intro e _ he
        have h01 : e ≠ (0, 1) := fun h => he (by simp [support, h])
        have h13 : e ≠ (1, 3) := fun h => he (by simp [support, h])
        have h04 : e ≠ (0, 4) := fun h => he (by simp [support, h])
        simp only [coefficients, ite_eq_right h01, ite_eq_right h13, ite_eq_right h04, zero_mul]
    _ = witness x := by
      have h01 : coefficients (0, 1) = 1 := by simp [coefficients]
      have h13 : coefficients (1, 3) = θ + 1 := by
        simp only [coefficients, ite_eq_right (by decide : ((1, 3) : Fin 6 × Fin 6) ≠ (0, 1)),
          ite_true]
      have h04 : coefficients (0, 4) = θ ^ 3 := by
        simp only [coefficients, ite_eq_right (by decide : ((0, 4) : Fin 6 × Fin 6) ≠ (0, 1)),
          ite_eq_right (by decide : ((0, 4) : Fin 6 × Fin 6) ≠ (1, 3)), ite_true]
      dsimp only [support]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      change coefficients (0, 1) * x ^ 3 +
        (coefficients (1, 3) * x ^ 10 + coefficients (0, 4) * x ^ 17) = witness x
      simp only [h01, h13, h04, one_mul, witness, add_assoc]

/-- The same strict Dembowski–Ostrom permutation and scalar admit opposite shift outcomes. -/
theorem result : ¬ claim := by
  intro dichotomy
  have hθ₀ : θ ≠ 0 := by
    rw [← elem_two, ← elem_zero]
    exact fun h => (by decide : (2 : Code) ≠ 0) (elem_bijective.injective h)
  have hθ₁ : θ ≠ 1 := by
    rw [← elem_two, ← elem_one]
    exact fun h => (by decide : (2 : Code) ≠ 1) (elem_bijective.injective h)
  have hF : Function.Bijective witness := lift_bijective eval_injective eval_sound
  have hdo : Function.Bijective (doEval coefficients) := witness_shape.symm ▸ hF
  have good_nonzero : θ ^ 3 + θ ≠ 0 := by
    rw [← elem_ten, ← elem_zero]
    exact fun h => (by decide : (10 : Code) ≠ 0) (elem_bijective.injective h)
  have good : Function.Bijective (fun x : K => witness (x + (θ ^ 3 + θ)) - θ * witness x) := by
    rw [← elem_ten]
    exact lift_bijective good_shift_injective (shift_sound 10)
  have bad : ¬ Function.Bijective (fun x : K => witness (x + 1) - θ * witness x) := by
    intro hb
    have hc := (shift_sound 1 6).symm.trans
      ((congrArg elem bad_shift_collision).trans (shift_sound 1 8))
    have he : elem 6 = elem 8 := by
      rw [elem_six, elem_eight]
      apply hb.injective
      simpa only [elem_one, elem_six, elem_eight] using hc
    exact (by decide : (6 : Code) ≠ 8) (elem_bijective.injective he)
  have h := dichotomy K 6 (by decide) card_K coefficients hdo θ hθ₀ hθ₁
  rw [witness_shape] at h
  exact h.elim (fun hall => bad (hall 1 one_ne_zero)) (fun hnone => hnone _ good_nonzero good)

#print axioms result

run_cmd do
  let axioms ← Lean.collectAxioms ``result
  for a in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "unpermitted endpoint axiom: {a}"

end D5.S3.Arith.FiniteFields.DuttaStanicaMandalDOShiftRefutation
