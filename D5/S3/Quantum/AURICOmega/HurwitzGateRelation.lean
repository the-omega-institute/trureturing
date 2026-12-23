/- GID: D5/S3/Quantum/AURICOmega/HurwitzGateRelation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HurwitzGateRelation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/HurwitzGateRelation.rel_iff_action; instance=D5/S3/Quantum/AURICOmega/HurwitzGateRelation.rel; result=D5/S3/Quantum/AURICOmega/HurwitzGateRelation.rel_iff_action
   digest: A finite relation recognizes the signed compositions of native bilateral Hurwitz gates on all rational quaternions. -/

import D5.S3.Quantum.AURICOmega.HurwitzChiralParity
import D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction
import D5.S3.Quantum.AURICOmega.QuaternionModelAutomorphism
import Mathlib.Data.ZMod.Basic

open scoped Quaternion

namespace D5.S3.Quantum.AURICOmega.HurwitzGateRelation

open HurwitzChiralParity (doubledRotor)
open NativeCyclicSpinObstruction (twoSided simultaneous_signs axisI axisJ axisK)

abbrev Spin := Fin 8
abbrev Gate := Fin 64

/-- The left factor is the outer index of the author's ordered product. -/
def left (g : Gate) : Spin := ⟨g.val / 8, Nat.div_lt_of_lt_mul g.isLt⟩

/-- The right factor is the inner index of the author's ordered product. -/
def right (g : Gate) : Spin := ⟨g.val % 8, Nat.mod_lt _ (by decide)⟩

/-- Positive signs precede negative signs, with the last sign varying fastest. -/
def rotor (u : Spin) : ℍ[ℚ] :=
  let v := doubledRotor (u.val / 4 == 0) (u.val / 2 % 2 == 0) (u.val % 2 == 0)
  ⟨(v.re : ℚ) / 2, (v.imI : ℚ) / 2, (v.imJ : ℚ) / 2, (v.imK : ℚ) / 2⟩

/-- The signed bilateral action on the full rational quaternion space. -/
def action (g : Gate) : ℍ[ℚ] → ℍ[ℚ] :=
  twoSided (rotor (left g)) (rotor (right g))

private instance : DecidableEq ℍ[ℚ] := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    ⟨fun ⟨hr, hi, hj, hk⟩ => Quaternion.ext a b hr hi hj hk,
      fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

private def product (second first : Spin) : ℍ[ℚ] := rotor second * rotor first

/-- The two products must match with one common sign. -/
def rel (target second first : Gate) : Bool :=
  let a := product (left second) (left first)
  let b := product (right second) (right first)
  let c := rotor (left target)
  let d := rotor (right target)
  decide ((a = c ∧ b = d) ∨ (a = -c ∧ b = -d))

/-- Projective comparison allows independent signs in the two spin factors. -/
def projectiveRel (target second first : Gate) : Bool :=
  let a := product (left second) (left first)
  let b := product (right second) (right first)
  let c := rotor (left target)
  let d := rotor (right target)
  decide ((a = c ∨ a = -c) ∧ (b = d ∨ b = -d))

private theorem rotor_norm : ∀ u : Spin, Quaternion.normSq (rotor u) = 1 := by
  decide +kernel

-- Extend the rational coefficients so the real unitary sign criterion applies.
private def realify (q : ℍ[ℚ]) : ℍ[ℝ] :=
  ⟨q.re, q.imI, q.imJ, q.imK⟩

private theorem realify_mul (p q : ℍ[ℚ]) :
    realify (p * q) = realify p * realify q := by
  ext <;> simp [realify, sub_eq_add_neg]

private theorem realify_star (q : ℍ[ℚ]) : realify (star q) = star (realify q) := by
  ext <;> simp [realify]

private theorem realify_neg (q : ℍ[ℚ]) : realify (-q) = -realify q := by
  ext <;> simp [realify]

private theorem realify_injective : Function.Injective realify := by
  intro p q h
  apply Quaternion.ext
  · exact Rat.cast_injective (congrArg (fun x : ℍ[ℝ] => x.re) h)
  · exact Rat.cast_injective (congrArg (fun x : ℍ[ℝ] => x.imI) h)
  · exact Rat.cast_injective (congrArg (fun x : ℍ[ℝ] => x.imJ) h)
  · exact Rat.cast_injective (congrArg (fun x : ℍ[ℝ] => x.imK) h)

private def realUnit (p : ℍ[ℚ]) (h : Quaternion.normSq p = 1) : unitary ℍ[ℝ] :=
  ⟨realify p, UnitQuaternionClosedSubgroup.mem_unitary_of_normSq (by
    have h' := congrArg (fun x : ℚ => (x : ℝ)) h
    simpa [Quaternion.normSq_def', realify] using h')⟩

private theorem bilateral_eq_iff {a b c d : ℍ[ℚ]}
    (ha : Quaternion.normSq a = 1) (hb : Quaternion.normSq b = 1)
    (hc : Quaternion.normSq c = 1) (hd : Quaternion.normSq d = 1) :
    (∀ q, twoSided a b q = twoSided c d q) ↔
      (a = c ∧ b = d) ∨ (a = -c ∧ b = -d) := by
  constructor
  · intro h
    let F (q : ℍ[ℝ]) := realify a * q * star (realify b)
    let G (q : ℍ[ℝ]) := realify c * q * star (realify d)
    have onRat (q : ℍ[ℚ]) : F (realify q) = G (realify q) := by
      have eq := congrArg realify (h q)
      simpa only [F, G, twoSided, realify_mul, realify_star] using eq
    have onReal (x : ℍ[ℝ]) : F x = G x := by
      have split : x = x.re • realify 1 + x.imI • realify axisI +
          x.imJ • realify axisJ + x.imK • realify axisK := by
        ext <;> norm_num [realify, axisI, axisJ, axisK, Quaternion.re_smul,
          Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul]
      rw [split]
      have expand (p r x y z w : ℍ[ℝ]) (a b c d : ℝ) :
          p * (a • x + b • y + c • z + d • w) * r =
            a • (p * x * r) + b • (p * y * r) + c • (p * z * r) + d • (p * w * r) := by
        simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      dsimp only [F, G]
      rw [expand, expand]
      simpa only [F, G] using
        congrArg (fun (v : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) =>
          x.re • v.1 + x.imI • v.2.1 + x.imJ • v.2.2.1 + x.imK • v.2.2.2)
          (show (F (realify 1), F (realify axisI), F (realify axisJ), F (realify axisK)) =
            (G (realify 1), G (realify axisI), G (realify axisJ), G (realify axisK)) by
            rw [onRat, onRat, onRat, onRat])
    have equality : ∀ x : unitary ℍ[ℝ],
        realUnit c hc * x * star (realUnit d hd) = realUnit a ha * x * star (realUnit b hb) := by
      intro x
      exact Subtype.ext (onReal (x : ℍ[ℝ])).symm
    rcases (QuaternionModelAutomorphism.mul_mul_eq_mul_mul_iff _ _ _ _).mp equality with
        ⟨hl, hr⟩ | ⟨hl, hr⟩
    · refine .inl ⟨realify_injective (congrArg Subtype.val hl), realify_injective ?_⟩
      exact star_injective (congrArg Subtype.val hr)
    · refine .inr ⟨realify_injective ?_, realify_injective ?_⟩
      · rw [realify_neg]
        exact (congrArg Subtype.val hl).trans (Unitary.coe_neg _)
      · rw [realify_neg]
        apply star_injective
        rw [star_neg]
        exact (congrArg Subtype.val hr).trans (Unitary.coe_neg _)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) q
    · rfl
    · exact simultaneous_signs c d q

private theorem action_comp (second first : Gate) (q : ℍ[ℚ]) :
    action second (action first q) =
      twoSided (product (left second) (left first)) (product (right second) (right first)) q := by
  simp only [action, twoSided, product, star_mul, mul_assoc]

private theorem product_norm (second first : Spin) :
    Quaternion.normSq (product second first) = 1 := by
  simp [product, map_mul, rotor_norm]

/-- The executable test is exact on all inputs, in chronological order. -/
theorem rel_iff_action (target second first : Gate) :
    rel target second first = true ↔
      ∀ q, action second (action first q) = action target q := by
  simp only [rel, decide_eq_true_eq, action_comp]
  exact
    (bilateral_eq_iff (product_norm (left second) (left first))
      (product_norm (right second) (right first))
      (rotor_norm (left target)) (rotor_norm (right target))).symm

/-- The two nonzero turns are translations of the ordered unoriented axes. -/
def turn (u : Spin) : ZMod 3 :=
  if (u.val / 4 + u.val / 2 % 2 + u.val % 2) % 2 == 0 then 1 else 2

def leftTurn (g : Gate) : ZMod 3 := turn (left g)

def rightTurn (g : Gate) : ZMod 3 := turn (right g)

-- The single-factor calculation keeps the two tests independent of the 64-gate indexing.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem spin_turn_add : ∀ (target second first : Spin),
    product second first = rotor target ∨ product second first = -rotor target →
      turn target = turn second + turn first := by
  decide +kernel

/-- Each factor's conjugation turn is additive on signed native matches. -/
theorem turns_add (target second first : Gate) (h : rel target second first = true) :
    leftTurn target = leftTurn second + leftTurn first ∧
      rightTurn target = rightTurn second + rightTurn first := by
  unfold rel at h
  rcases decide_eq_true_eq.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨spin_turn_add _ _ _ (.inl hl), spin_turn_add _ _ _ (.inl hr)⟩
  · exact ⟨spin_turn_add _ _ _ (.inr hl), spin_turn_add _ _ _ (.inr hr)⟩

end D5.S3.Quantum.AURICOmega.HurwitzGateRelation
