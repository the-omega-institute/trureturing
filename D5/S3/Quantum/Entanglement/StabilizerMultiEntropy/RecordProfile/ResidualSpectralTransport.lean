/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/ResidualSpectralTransport
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/ResidualSpectralTransport
   mirror-E: none(waiver:symbolic-finite-character-transport)
   anchors: []
   utility: none
   digest: Exact finite-character compression of the complex partial-transpose trace norm. -/

import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Omega original.

Exact spectral compression of a finite binary character ensemble.
-/

section PartPhasePhysical
namespace Ribbon.PhasePhysical
open Matrix Finset
noncomputable section

variable {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V]

/-- The unnormalised amplitudes of a phase-labelled pair. The actual
    normalisation factor of a projector is a shared scalar. -/
def amp (χ : V → A → ℝ) (v : V) (i : A × A) : ℝ :=
  if i.1 = i.2 then χ v i.1 else 0

def mixed (χ : V → A → ℝ) (h : V → ℝ) (z : ℝ) :
    Matrix (A × A) (A × A) ℝ :=
  fun i j => z * ∑ v, h v * (amp χ v i * amp χ v j)

def pt (M : Matrix (A × A) (A × A) ℝ) : Matrix (A × A) (A × A) ℝ :=
  fun i j => M (i.1,j.2) (j.1,i.2)

def weightedSwap (f : A × A → ℝ) : Matrix (A × A) (A × A) ℝ :=
  fun i j => if j = i.swap then f i else 0

omit [Fintype A] in
private theorem actual_partial_transpose (χ : V → A → ℝ) (h : V → ℝ) (z : ℝ) :
    pt (mixed χ h z) =
      weightedSwap (fun i => z * ∑ v, h v * (χ v i.1 * χ v i.2)) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h₁ : a = d
  · by_cases h₂ : c = b
    · subst d; subst c
      simp [pt,mixed,amp,weightedSwap]
    · simp [pt,mixed,amp,weightedSwap,h₁,h₂]
  · simp [pt,mixed,amp,weightedSwap,h₁,Ne.symm h₁]

private theorem gram_weightedSwap (f : A × A → ℝ) :
    (weightedSwap f)ᵀ * weightedSwap f =
      diagonal (fun i => (f i.swap)^2) := by
  classical
  ext i j
  rw [mul_apply]
  have aux (k : A × A) (a : A × A) :
      a = k.swap ↔ k = a.swap := by
    constructor
    · intro h; rw [h, Prod.swap_swap]
    · intro h; rw [h, Prod.swap_swap]
  simp only [transpose_apply, weightedSwap, aux _ i, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  by_cases h : j = i
  · subst j
    simp [pow_two]
  · simp [eq_comm, Ne.symm h]

omit [DecidableEq A] in
/-- Signed Fourier coefficient row after summing the repeated physical
    pair labels, once per first register. -/
private theorem physical_row_sum [AddGroup A] (F : A → ℝ) :
    (∑ ij : A × A, |F (ij.1 + ij.2)|) =
      (Fintype.card A : ℝ) * ∑ b : A, |F b| := by
  rw [Fintype.sum_prod_type]
  have one (a : A) : (∑ b : A, |F (a+b)|) = ∑ b : A, |F b| := by
    exact Equiv.sum_comp (Equiv.addLeft a) (fun b => |F b|)
  simp_rw [one]
  rw [sum_const, card_univ, nsmul_eq_mul]

def fourier [AddGroup A] (χ : V → A → ℝ) (h : V → ℝ) (i : A) : ℝ :=
  ∑ v, h v * χ v i

def complexLift (M : Matrix (A × A) (A × A) ℝ) :
    Matrix (A × A) (A × A) ℂ :=
  fun i j => (M i j : ℂ)

private theorem complexGram (f : A × A → ℝ) :
    let M := complexLift (weightedSwap f)
    Mᴴ*M = diagonal (fun i => ((f i.swap : ℝ):ℂ)^2) := by
  let B := weightedSwap f
  let M := complexLift B
  change Mᴴ*M = _
  have hGram : Mᴴ*M = complexLift (Bᵀ*B) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      M, complexLift, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hGram, gram_weightedSwap]
  ext i j
  by_cases h : i = j
  · subst j; simp [complexLift]
  · simp [complexLift, Matrix.diagonal_apply_ne _ h]

open scoped ComplexOrder MatrixOrder in
private theorem sqrtTraceDiagonal {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℝ) :
    ((CFC.sqrt (diagonal (fun i => (f i : ℂ)^2))).trace).re = ∑ i, |f i| := by
  let g : I → ℂ := fun i => (|f i| : ℝ)
  have hn : 0 ≤ diagonal g := Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨abs_nonneg _,rfl⟩)
  have hs : diagonal g * diagonal g = diagonal (fun i => (f i : ℂ)^2) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [g, ← Complex.ofReal_mul, ← Complex.ofReal_pow]
    exact congrArg Complex.ofReal ((pow_two _).symm.trans (sq_abs _))
  rw [CFC.sqrt_unique hs hn, trace_diagonal]
  simp only [g, ← Complex.ofReal_sum, Complex.ofReal_re]

open scoped ComplexOrder MatrixOrder in
/-- Real Walsh entries yield the identical trace norm in the physical
    complex Hilbert space, not only a real-coordinate proxy. -/
private theorem complex_lift_weightedSwap (f : A × A → ℝ) :
    let M := complexLift (weightedSwap f)
    ((CFC.sqrt (Mᴴ*M)).trace).re = ∑ i, |f i| := by
  dsimp only
  rw [complexGram, sqrtTraceDiagonal]
  exact Equiv.sum_comp (Equiv.prodComm A A) (fun i => |f i|)

end
end Ribbon.PhasePhysical
end PartPhasePhysical

section PartFourierSlab
open scoped BigOperators
namespace DAG.StochasticCube

noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

def coeff (χ : A → I → ℝ) (h : I → ℝ) (a : A) : ℝ := ∑ i, χ a i*h i
def ℓ1 (χ : A → I → ℝ) (h : I → ℝ) : ℝ := ∑ a, |coeff χ h a|

end
end DAG.StochasticCube
end PartFourierSlab

section PartOperationalSlab
namespace DAG.StochasticCube
open Ribbon.PhasePhysical Matrix
open scoped BigOperators ComplexOrder MatrixOrder

noncomputable section
variable {A V : Type*} [Fintype A] [DecidableEq A] [AddGroup A] [Nonempty A]
  [Fintype V] [DecidableEq V]

def conditionalMat (χ : V → A → ℝ) (q : V → ℝ) :
    Matrix (A × A) (A × A) ℂ :=
  let z := ((Fintype.card A : ℝ) * (∑ v, q v))⁻¹
  complexLift (pt (mixed χ q z))

omit [DecidableEq V] in
theorem conditional_trace (χ : V → A → ℝ) (q : V → ℝ)
    (hc : ∀ v a b, χ v (a+b) = χ v a * χ v b)
    (hm : 0 < ∑ v, q v) :
    let M := conditionalMat χ q
    ((CFC.sqrt (Mᴴ*M)).trace).re = ℓ1 (fun a v => χ v a) q / (∑ v, q v) := by
  have hA : 0 < (Fintype.card A:ℝ) := by positivity
  let m : ℝ := ∑ v, q v
  let z : ℝ := ((Fintype.card A:ℝ)*m)⁻¹
  have hz : 0 ≤ z := inv_nonneg.mpr (mul_nonneg hA.le hm.le)
  dsimp only
  dsimp only [conditionalMat]
  rw [actual_partial_transpose, complex_lift_weightedSwap]
  simp_rw [← hc]
  change (∑ i : A × A, |z * fourier χ q (i.1+i.2)|) = ℓ1 (fun a v => χ v a) q / m
  simp_rw [abs_mul, abs_of_nonneg hz, ← Finset.mul_sum]
  rw [physical_row_sum]
  have hf (a : A) : fourier χ q a = coeff (fun a v => χ v a) q a := by
    simp only [fourier, coeff, mul_comm]
  simp_rw [hf]
  dsimp only [z]
  field_simp [hA.ne', hm.ne']
  rfl

end
end DAG.StochasticCube
end PartOperationalSlab

section PartFibre
namespace DAG.RibbonMaskTransport
open scoped BigOperators
noncomputable section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Translate by a single representative: every occupied output fibre has
    exactly |ker L| raw outcomes, with no choice of distribution. -/
def fibreEquivKer (L : A →+ B) (a : A) : {x : A // L x = L a} ≃ ↥L.ker where
  toFun x := ⟨x.val-a, by rw [AddMonoidHom.mem_ker,map_sub,x.property,sub_self]⟩
  invFun u := ⟨u.val+a, by rw [map_add,AddMonoidHom.mem_ker.mp u.property,zero_add]⟩
  left_inv x := by apply Subtype.ext; exact sub_add_cancel x.val a
  right_inv u := by apply Subtype.ext; exact add_sub_cancel_right u.val a

private theorem uniform_occupied_fibre (L : A →+ B) (a : A)
    [Fintype {x : A // L x = L a}] [Fintype ↥L.ker] :
    Fintype.card {x : A // L x = L a} = Fintype.card ↥L.ker :=
  Fintype.card_congr (fibreEquivKer L a)

end
end DAG.RibbonMaskTransport
end PartFibre

section PartRecordPush
open scoped BigOperators Classical
namespace DAG.RibbonMaskTransport
noncomputable section
variable {A B F : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]

def fibreWeight (L : A →+ B) [Fintype ↥L.ker] (r : A → ℝ) (b : B) : ℝ :=
  (∑ a ∈ Finset.univ with L a = b, r a)/(Fintype.card ↥L.ker:ℝ)

omit [Fintype B] in
theorem card_of_filter (L : A →+ B) [Fintype ↥L.ker] (hL : Function.Surjective L) (b : B) :
    ((Finset.univ : Finset A).filter (fun a => L a=b)).card = Fintype.card ↥L.ker := by
  obtain ⟨a,rfl⟩ := hL b
  rw [← Fintype.card_subtype]
  exact uniform_occupied_fibre L a

omit [Fintype B] in
theorem fibreWeight_interval (L : A →+ B) [Fintype ↥L.ker] (hL : Function.Surjective L)
    (r : A → ℝ) (h : ∀ a, 0 ≤ r a ∧ r a ≤ 1) (b : B) :
    0 ≤ fibreWeight L r b ∧ fibreWeight L r b ≤ 1 := by
  let _ : Nonempty ↥L.ker := ⟨0⟩
  have hn : (0:ℝ) < Fintype.card ↥L.ker := by positivity
  unfold fibreWeight
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun a _ => (h a).1)) hn.le
  · apply (div_le_iff₀ hn).2
    calc
      _ ≤ (∑ _a ∈ (Finset.univ : Finset A).filter fun a => L a=b, (1:ℝ)) :=
        Finset.sum_le_sum (fun a _ => (h a).2)
      _ = _ := by simp [card_of_filter L hL b]

theorem push_integrand (L : A →+ B) [Fintype ↥L.ker] (r : A → ℝ) (f : B → ℝ) :
    (∑ a, r a*f (L a)) = (Fintype.card ↥L.ker:ℝ)*(∑ b, fibreWeight L r b*f b) := by
  let _ : Nonempty ↥L.ker := ⟨0⟩
  have hn : (Fintype.card ↥L.ker:ℝ) ≠ 0 := by positivity
  rw [← Finset.sum_fiberwise Finset.univ L (fun a => r a*f (L a)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hf : (∑ a ∈ Finset.univ with L a = b, r a*f (L a)) =
      (∑ a ∈ Finset.univ with L a = b, r a)*f b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  rw [hf,fibreWeight]
  field_simp

omit [Fintype B] in
theorem normalised_record_after_push [Fintype F] (L : A →+ B) [Fintype ↥L.ker]
    (hL : Function.Surjective L) (R : F → A → ℝ) (hp : ∀ a, (∑ f, R f a) = 1) (b : B) :
    (∑ f, fibreWeight L (R f) b) = 1 := by
  let _ : Nonempty ↥L.ker := ⟨0⟩
  unfold fibreWeight
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [hp,Finset.sum_const,nsmul_eq_mul,mul_one,card_of_filter L hL b]
  exact mul_inv_cancel₀ (by positivity)

end
end DAG.RibbonMaskTransport
end PartRecordPush

section PartTraceCompress
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure (sign sign_mul)
noncomputable section
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [FiniteDimensional (ZMod 2) G]
  [Fintype G] [DecidableEq G]

def evalResidual (H : Submodule (ZMod 2) (Dual (ZMod 2) G)) :
    G →ₗ[ZMod 2] Dual (ZMod 2) H :=
  H.subtype.dualMap.comp (Module.evalEquiv (ZMod 2) G).toLinearMap

omit [Fintype G] [DecidableEq G] in
private theorem evalResidual_def (H : Submodule (ZMod 2) (Dual (ZMod 2) G)) (x : G) (v : H) :
    evalResidual H x v = v.val x := rfl

omit [Fintype G] [DecidableEq G] in
set_option maxHeartbeats 1200000 in
private theorem evalResidual_onto (H : Submodule (ZMod 2) (Dual (ZMod 2) G)) :
    Function.Surjective (evalResidual H) := by
  have hi : Function.Injective (H.subtype : H →ₗ[ZMod 2] Dual (ZMod 2) G) := H.injective_subtype
  have hs : Function.Surjective H.subtype.dualMap :=
    @LinearMap.dualMap_surjective_of_injective (ZMod 2) H (Dual (ZMod 2) G)
      _ _ _ _ _ H.subtype hi
  exact hs.comp (Module.evalEquiv (ZMod 2) G).surjective

theorem sum_uniform_push {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (L : A →+ B) [Fintype ↥L.ker] (hL : Function.Surjective L) (f : B → ℝ) :
    (∑ a, f (L a)) = (Fintype.card ↥L.ker:ℝ)*(∑ b, f b) := by
  rw [← Finset.sum_fiberwise Finset.univ L (fun a => f (L a)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  calc
    _ = ∑ _a ∈ Finset.univ with L _a=b, f b := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [(Finset.mem_filter.mp ha).2]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,card_of_filter L hL b]

theorem compressed_partial_transpose
    (H : Submodule (ZMod 2) (Dual (ZMod 2) G))
    [Fintype H] [Fintype (Dual (ZMod 2) H)] [DecidableEq (Dual (ZMod 2) H)]
    [Fintype ↥(evalResidual H).toAddMonoidHom.ker]
    (q : H → ℝ) (h : 0 < ∑ v, q v) :
    let M := DAG.StochasticCube.conditionalMat (fun v (x : G) => sign (v.val x)) q
    let N := DAG.StochasticCube.conditionalMat
      (fun v (x : Dual (ZMod 2) H) => sign (x v)) q
    ((CFC.sqrt (Mᴴ*M)).trace).re =
      (Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ) * ((CFC.sqrt (Nᴴ*N)).trace).re := by
  dsimp only
  rw [DAG.StochasticCube.conditional_trace (fun (v : H) (x : G) => sign (v.val x)) q
      (fun v a b => by rw [map_add,D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_mul]) h,
      DAG.StochasticCube.conditional_trace (fun (v : H) (x : Dual (ZMod 2) H) => sign (x v)) q
      (fun v a b => D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_mul (a v) (b v)) h]
  unfold DAG.StochasticCube.ℓ1 DAG.StochasticCube.coeff
  let f (l : Dual (ZMod 2) H) := |∑ v : H, sign (l v)*q v|
  have hs := sum_uniform_push (evalResidual H).toAddMonoidHom (evalResidual_onto H) f
  change (∑ x : G, f (evalResidual H x)) / (∑ v,q v) =
    (Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ)*((∑ l,f l)/(∑ v,q v))
  change (∑ x : G, f (evalResidual H x)) = _ at hs
  rw [hs, mul_div_assoc]

end
end DAG.RibbonMaskTransport
end PartTraceCompress
