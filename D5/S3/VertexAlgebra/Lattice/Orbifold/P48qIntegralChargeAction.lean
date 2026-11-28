import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qFrameAction

import OmegaBuild.Commands

/-!
# A faithful integral isometry action on P48q

In the checked pairing frame, the two elementary transvections have signed
permutation matrices. Their transports to the original Gram coordinates are
integral by a divisibility test against the pairing frame. These transvections
generate SL(2,47), so their transports give an integral action of the whole group.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option maxRecDepth 4096

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48qIntegralChargeAction

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix
open ExtremalC48 (SL47)
open P48qGramCertificate (nebeGram nebeGramInverse nebeLatticeData gram_inverse_certificate)
open P48qSignedProjectiveAction (F47)
open P48qFrameAction
open P48qSyndromeFrame (p48qPairingFrame)
open LatticeGeneratingFieldLocality (Charge bilinear)

open private p48qPairingFrame_mul_transpose from
  D5.S3.VertexAlgebra.Lattice.Orbifold.P48qSyndromeFrame

local instance : Fact (Nat.Prime 47) := ⟨by decide⟩

local notation "P" => p48qPairingFrame

private theorem smul_injective {a : ℤ} (ha : a ≠ 0) :
    Function.Injective (fun M : ChargeMatrix => a • M) := by
  intro X Y h
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ ha (congrFun (congrFun h i) j)

private theorem pairing_det_ne_zero : Matrix.det P ≠ 0 := by
  have hr : P * (Pᵀ * nebeGramInverse) = (12 : ℤ) • (1 : ChargeMatrix) := by
    rw [← Matrix.mul_assoc, p48qPairingFrame_mul_transpose, Matrix.smul_mul,
      (mul_eq_one_comm.mp gram_inverse_certificate)]
  intro hz
  have he := congrArg Matrix.det hr
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at he
  exact (pow_ne_zero _ (by decide : (12 : ℤ) ≠ 0)) he.symm

private theorem cancel_right {M X Y : ChargeMatrix} (hM : M.det ≠ 0)
    (h : X * M = Y * M) : X = Y := by
  apply smul_injective hM
  simpa only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] using
    congrArg (fun N => N * M.adjugate) h

private def integralTransport (g : SL47) : ChargeMatrix :=
  (Matrix.of fun i j => (P * frameAction g * Pᵀ) i j / 12) * nebeGramInverse

private theorem transport_intertwines_of_dvd (g : SL47)
    (h : ∀ i j, (12 : ℤ) ∣ (P * frameAction g * Pᵀ) i j) :
    integralTransport g * P = P * frameAction g := by
  have hcancel : (Pᵀ).det ≠ 0 := by
    simpa only [Matrix.det_transpose] using pairing_det_ne_zero
  apply cancel_right hcancel
  have hscale : (12 : ℤ) • (Matrix.of fun i j => (P * frameAction g * Pᵀ) i j / 12) =
      P * frameAction g * Pᵀ := by
    apply Matrix.ext
    intro i j
    change 12 * ((P * frameAction g * Pᵀ) i j / 12) = _
    exact Int.mul_ediv_cancel' (h i j)
  unfold integralTransport
  rw [Matrix.mul_assoc _ P Pᵀ, p48qPairingFrame_mul_transpose, Matrix.mul_smul,
    Matrix.mul_assoc, gram_inverse_certificate, Matrix.mul_one, hscale]

private theorem transvection_pow {i j : Fin 2} (hij : i ≠ j) (n : ℕ) :
    transvection hij (n : F47) = transvection hij 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, transvection_add, ih, pow_succ]

private theorem exists_intertwiner (g : SL47) :
    ∃ M : ChargeMatrix, M * P = P * frameAction g := by
  let H : Submonoid SL47 :=
    { carrier := {g | ∃ M : ChargeMatrix, M * P = P * frameAction g}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro g h ⟨X, hX⟩ ⟨Y, hY⟩
        exact ⟨X * Y, by rw [Matrix.mul_assoc X Y P, hY, ← Matrix.mul_assoc X P, hX,
          Matrix.mul_assoc, map_mul]⟩ }
  have hu : upper ∈ H :=
    ⟨integralTransport upper, transport_intertwines_of_dvd upper upper_frame_divisibility⟩
  have hl : lower ∈ H :=
    ⟨integralTransport lower, transport_intertwines_of_dvd lower lower_frame_divisibility⟩
  change g ∈ H
  apply Matrix.SL2.transvection_induction (· ∈ H) _ (fun _ _ => H.mul_mem) g
  intro i j hij c
  rw [← ZMod.natCast_zmod_val c, transvection_pow]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact pow_mem hu c.val
  · exact pow_mem hl c.val
  · exact (hij rfl).elim

private theorem integralTransport_intertwines (g : SL47) :
    integralTransport g * P = P * frameAction g := by
  obtain ⟨M, hM⟩ := exists_intertwiner g
  apply transport_intertwines_of_dvd
  rw [← hM, Matrix.mul_assoc, p48qPairingFrame_mul_transpose, Matrix.mul_smul]
  exact fun i j => dvd_mul_right _ _

/-- Matrices of the integral right action in the original P48q Gram basis. -/
def chargeMatrices : SL47 →* ChargeMatrix where
  toFun := integralTransport
  map_one' := cancel_right pairing_det_ne_zero (by
    rw [integralTransport_intertwines, map_one, Matrix.mul_one, Matrix.one_mul])
  map_mul' g h := cancel_right pairing_det_ne_zero (by
    rw [integralTransport_intertwines, map_mul,
      Matrix.mul_assoc _ (integralTransport h) P, integralTransport_intertwines h,
      ← Matrix.mul_assoc _ P (frameAction h), integralTransport_intertwines g, Matrix.mul_assoc])

/-- Multiplying by the checked pairing matrix intertwines the two actions. -/
theorem chargeMatrices_intertwine (g : SL47) :
    chargeMatrices g * P = P * frameAction g :=
  integralTransport_intertwines g

private theorem chargeMatrices_injective : Function.Injective chargeMatrices := by
  intro g h he
  apply frameAction_injective
  have hp : P * frameAction g = P * frameAction h := by
    rw [← chargeMatrices_intertwine, ← chargeMatrices_intertwine, he]
  apply Matrix.transpose_injective
  exact cancel_right (M := Pᵀ) (by simpa only [Matrix.det_transpose] using pairing_det_ne_zero)
    (by simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hp)

/-- The transported integral matrices preserve the original P48q Gram form. -/
theorem chargeMatrices_preserve_gram (g : SL47) :
    chargeMatrices g * nebeGram * (chargeMatrices g)ᵀ = nebeGram := by
  have hs : frameAction g * (frameAction g)ᵀ = 1 := by
    rw [← frameAction_inv_transpose, ← map_mul, mul_inv_cancel, map_one]
  apply smul_injective (by decide : (12 : ℤ) ≠ 0)
  change (12 : ℤ) • (chargeMatrices g * nebeGram * (chargeMatrices g)ᵀ) = 12 • nebeGram
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← p48qPairingFrame_mul_transpose]
  calc
    chargeMatrices g * (P * Pᵀ) * (chargeMatrices g)ᵀ =
        (chargeMatrices g * P) * (chargeMatrices g * P)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = P * Pᵀ := by
      rw [chargeMatrices_intertwine, Matrix.transpose_mul]
      calc
        (P * frameAction g) * ((frameAction g)ᵀ * Pᵀ) =
            P * (frameAction g * (frameAction g)ᵀ) * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hs, Matrix.mul_one]

private def chargeEquiv (g : SL47) : AddAut (Charge nebeLatticeData) where
  toFun x := x ᵥ* chargeMatrices g⁻¹
  invFun x := x ᵥ* chargeMatrices g
  left_inv x := by
    change Fin 48 → ℤ at x
    change (x ᵥ* chargeMatrices g⁻¹) ᵥ* chargeMatrices g = x
    rw [Matrix.vecMul_vecMul, ← map_mul, inv_mul_cancel, map_one, Matrix.vecMul_one]
  right_inv x := by
    change Fin 48 → ℤ at x
    change (x ᵥ* chargeMatrices g) ᵥ* chargeMatrices g⁻¹ = x
    rw [Matrix.vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, Matrix.vecMul_one]
  map_add' x y := Matrix.add_vecMul _ x y

/-- A left action on the native integral charges, in the convention of
the P48q lattice VOA. -/
def realization : Additive SL47 →+ AddAut (Charge nebeLatticeData) where
  toFun g := chargeEquiv (Additive.toMul g)
  map_zero' := by
    ext x i
    change Fin 48 → ℤ at x
    change Fin 48 at i
    change (x ᵥ* chargeMatrices (1 : SL47)⁻¹) i = x i
    rw [inv_one, map_one, Matrix.vecMul_one]
  map_add' g h := by
    ext x i
    change Fin 48 → ℤ at x
    change Fin 48 at i
    change (x ᵥ* chargeMatrices (Additive.toMul g * Additive.toMul h)⁻¹) i =
      ((x ᵥ* chargeMatrices (Additive.toMul h)⁻¹) ᵥ*
        chargeMatrices (Additive.toMul g)⁻¹) i
    rw [_root_.mul_inv_rev, map_mul, Matrix.vecMul_vecMul]

theorem realization_injective : Function.Injective realization := by
  intro g h he
  have hm : chargeMatrices (Additive.toMul g)⁻¹ = chargeMatrices (Additive.toMul h)⁻¹ := by
    apply Matrix.ext_of_single_vecMul
    intro i
    exact congrArg (fun e : AddAut (Charge nebeLatticeData) => e (Pi.single i 1)) he
  exact Additive.toMul.injective (inv_injective (chargeMatrices_injective hm))

theorem realization_preserves_bilinear (g : Additive SL47) (x y : Charge nebeLatticeData) :
    bilinear nebeLatticeData (realization g x) (realization g y) = bilinear nebeLatticeData x y := by
  let M := chargeMatrices (Additive.toMul g)⁻¹
  have h (u v : Fin 48 → ℤ) :
      bilinear nebeLatticeData u v = u ⬝ᵥ (nebeGram *ᵥ v) := by
    change (∑ i : Fin 48, ∑ j : Fin 48, u i * nebeGram i j * v j) =
      u ⬝ᵥ (nebeGram *ᵥ v)
    rw [Matrix.dot_mulVec_eq_sum_sum]
    exact Finset.sum_comm
  change Fin 48 → ℤ at x y
  have hM : M * nebeGram * Mᵀ = nebeGram :=
    chargeMatrices_preserve_gram (Additive.toMul g)⁻¹
  calc
    bilinear nebeLatticeData (realization g x) (realization g y) =
        (x ᵥ* M) ⬝ᵥ (nebeGram *ᵥ (y ᵥ* M)) := h (x ᵥ* M) (y ᵥ* M)
    _ = x ⬝ᵥ (nebeGram *ᵥ y) := by
      rw [Matrix.mulVec_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, hM]
    _ = bilinear nebeLatticeData x y := (h x y).symm

#print axioms realization_injective
#print axioms realization_preserves_bilinear

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48qIntegralChargeAction
