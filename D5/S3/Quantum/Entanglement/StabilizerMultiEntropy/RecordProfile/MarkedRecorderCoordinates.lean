/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/MarkedRecorderCoordinates
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/MarkedRecorderCoordinates
   mirror-E: none(waiver:symbolic-finite-character-transport)
   anchors: []
   utility: none
   digest: Computed masked ribbon phase coordinates and original operator transport. -/

import D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile.ResidualSpectralTransport
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Omega original.

Quotient coordinates of a Born recorder on a marked signed ribbon model.
-/

section PartActualFourier
open scoped BigOperators Classical
namespace DAG.RibbonMaskTransport

open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Fintype B]

/-- Erased-to-retained-right character of the left erased outcome. -/
def rightKick (M : PhaseBlocks A B C D) (c : C) : B →+ K where
  toFun y := M.R y c
  map_zero' := by simp
  map_add' x y := by simp

/-- The Fourier transform of the actual recorded amplitudes. The scalar is
    fixed by exactly one |B| in the denominator; signs on erased pairs remain
    visible until taking projectors. -/
def recordedFourier (M : PhaseBlocks A B C D) (x z : A) (c : C) (d : D) : ℝ :=
  (∑ y : B, sign (total M x y c d)*sign (M.P z y))/(Fintype.card B:ℝ)

private theorem actual_fourier_kick (M : PhaseBlocks A B C D) (x z : A) (c : C) (d : D) :
    recordedFourier M x z c d =
      if M.P z = M.P x + rightKick M c then sign (M.Q x d + M.T c d) else 0 := by
  classical
  let f := M.P x + rightKick M c + M.P z
  have hterm (y : B) : sign (total M x y c d)*sign (M.P z y) =
      sign (M.Q x d + M.T c d)*sign (f y) := by
    rw [← D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_mul,← D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_mul]
    congr 1
    simp only [total,f,rightKick,AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.add_apply]
    abel
  unfold recordedFourier
  simp_rw [hterm,← Finset.mul_sum]
  rw [D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_sum]
  have hh : (∀ y, f y=0) ↔ M.P z = M.P x+rightKick M c := (ceq B _ _).trans eq_comm
  simp only [hh]
  split
  · have hn : (Fintype.card B:ℝ) ≠ 0 := by positivity
    field_simp
  · simp

/-- In a nondegenerate retained chart the original left-erasure bank supplies
    an actual additive shift on correlated outputs. -/
def shift (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P) :
    C →+ A where
  toFun c := (AddEquiv.ofBijective M.P hp).symm (rightKick M c)
  map_zero' := by
    have h : rightKick M 0 = 0 := by ext y; simp [rightKick]
    rw [h,map_zero]
  map_add' c c' := by
    have h : rightKick M (c+c') = rightKick M c + rightKick M c' := by
      ext y; simp [rightKick]
    rw [h,map_add]

private theorem actual_fourier_shift (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (x z : A) (c : C) (d : D) :
    recordedFourier M x z c d =
      if z = x + shift M hp c then sign (M.Q x d + M.T c d) else 0 := by
  rw [actual_fourier_kick]
  have hk : M.P (shift M hp c) = rightKick M c :=
    (AddEquiv.ofBijective M.P hp).apply_symm_apply _
  have h : (M.P z = M.P x + rightKick M c) ↔ z = x + shift M hp c := by
    rw [← hk, ← map_add, hp.1.eq_iff]
  by_cases hz : z=x+shift M hp c
  · rw [ite_eq_left (h.mpr hz), ite_eq_left hz]
  · rw [ite_eq_right (mt h.mp hz), ite_eq_right hz]

end
end DAG.RibbonMaskTransport
end PartActualFourier

section PartBankSplit
open scoped BigOperators Classical
namespace DAG.RibbonMaskTransport

open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype B] [Fintype X]

abbrev Zsign := D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign

/-- After the Fourier transform on the physical right bank, apply a Walsh
    transform to the shift factor on BOTH sides. No condition on the
    untouched factor is supplied to the state formula. -/
def bilatOnShift (M : PhaseBlocks A B C D) (e : X × Y ≃+ A)
    (u u' : X →+ K) (v v' : Y) (c : C) (d : D) : ℝ :=
  (∑ x : X, ∑ z : X, Zsign (u x) * Zsign (u' z) *
    recordedFourier M (e (x,v)) (e (z,v')) c d)/(Fintype.card X:ℝ)

omit [Fintype X] in
private theorem split_actual_fourier
    (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (e : X × Y ≃+ A) (b : C → X)
    (hb : ∀ c, shift M hp c = e (b c,0))
    (hq : ∀ x d, M.Q (e (x,0)) d = 0)
    (x z : X) (v v' : Y) (c : C) (d : D) :
    recordedFourier M (e (x,v)) (e (z,v')) c d =
      if z=x+b c ∧ v'=v then Zsign (M.Q (e (0,v)) d+M.T c d) else 0 := by
  rw [actual_fourier_shift M hp,hb c,←map_add,e.injective.eq_iff]
  have hQ : M.Q (e (x,v)) d = M.Q (e (0,v)) d := by
    have he : (x,v) = (x,0)+(0,v) := by ext <;> simp
    rw [he,map_add,map_add,AddMonoidHom.add_apply,hq,zero_add]
  rw [hQ]
  simp only [Prod.mk_add_mk,add_zero,Prod.mk.injEq]

private theorem actual_bilateral_phase
    (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (e : X × Y ≃+ A) (b : C → X)
    (hb : ∀ c, shift M hp c = e (b c,0))
    (hq : ∀ x d, M.Q (e (x,0)) d = 0)
    (u u' : X →+ K) (v v' : Y) (c : C) (d : D) :
    bilatOnShift M e u u' v v' c d =
      if u'=u ∧ v'=v then Zsign (u (b c)+M.Q (e (0,v)) d+M.T c d) else 0 := by
  unfold bilatOnShift
  simp_rw [split_actual_fourier M hp e b hb hq]
  by_cases hv : v'=v
  · have hs (x : X) :
      (∑ z : X, Zsign (u x)*Zsign (u' z)*
        (if z=x+b c ∧ v'=v then Zsign (M.Q (e (0,v)) d+M.T c d) else 0)) =
       Zsign (((u+u') x)) * Zsign (u' (b c)+M.Q (e (0,v)) d+M.T c d) := by
      simp only [hv,and_true,mul_ite,mul_zero,Finset.sum_ite_eq', Finset.mem_univ,ite_true,
        map_add, AddMonoidHom.add_apply,
        D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_mul]
      ring
    simp_rw [hs, ← Finset.sum_mul]
    rw [D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_sum]
    simp only [ceq]
    by_cases hh : u'=u
    · subst u'
      simp only [hv,true_and,ite_true]
      have hn : (Fintype.card X:ℝ) ≠ 0 := by positivity
      field_simp
    · have h' : u≠u' := Ne.symm hh
      simp [hh,h',hv]
  · simp [hv]

end
end DAG.RibbonMaskTransport
end PartBankSplit

section PartMaskLabels
open scoped BigOperators Classical
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype B] [Fintype X]

abbrev BasisOut (X Y : Type*) [AddCommGroup X] := (X →+ K) × Y

def phaseOut (M : PhaseBlocks A B C D) (e : X × Y ≃+ A) (b : C →+ X)
    (p : C × D) : BasisOut X Y →+ K where
  toFun a := a.1 (b p.1) + M.Q (e (0,a.2)) p.2
  map_zero' := by
    change (0 : X →+ K) (b p.1) + M.Q (e (0 : X × Y)) p.2 = 0
    simp
  map_add' a f := by
    have he : (0,a.2+f.2) = ((0,a.2):(X×Y))+(0,f.2) := by simp
    change (a.1+f.1) (b p.1) + M.Q (e (0,a.2+f.2)) p.2 = _
    rw [he,map_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply]
    abel

def labelOut (M : PhaseBlocks A B C D) (e : X × Y ≃+ A) (b : C →+ X) :
    (C × D) →+ (BasisOut X Y →+ K) where
  toFun := phaseOut M e b
  map_zero' := by ext; simp [phaseOut]
  map_add' c d := by
    ext a
    simp [phaseOut]
    abel

def diagonAmp (a : BasisOut X Y →+ K) (i : BasisOut X Y × BasisOut X Y) : ℝ :=
  if i.2=i.1 then Zsign (a i.1) else 0

private theorem actual_diagonal_amp
    (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (e : X × Y ≃+ A) (b : C →+ X)
    (hb : ∀ c, shift M hp c = e (b c,0))
    (hq : ∀ x d, M.Q (e (x,0)) d = 0)
    (p : C × D) (i : BasisOut X Y × BasisOut X Y) :
    bilatOnShift M e i.1.1 i.2.1 i.1.2 i.2.2 p.1 p.2 =
      Zsign (M.T p.1 p.2)*diagonAmp (labelOut M e b p) i := by
  rw [actual_bilateral_phase M hp e b hb hq]
  simp [diagonAmp, labelOut, phaseOut, Prod.ext_iff,
    D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_mul, mul_comm]

private theorem global_phase_cancels
    (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (e : X × Y ≃+ A) (b : C →+ X)
    (hb : ∀ c, shift M hp c = e (b c,0))
    (hq : ∀ x d, M.Q (e (x,0)) d = 0)
    (p : C × D) (i j : BasisOut X Y × BasisOut X Y) :
    bilatOnShift M e i.1.1 i.2.1 i.1.2 i.2.2 p.1 p.2 *
      bilatOnShift M e j.1.1 j.2.1 j.1.2 j.2.2 p.1 p.2 =
      diagonAmp (labelOut M e b p) i * diagonAmp (labelOut M e b p) j := by
  rw [actual_diagonal_amp M hp e b hb hq, actual_diagonal_amp M hp e b hb hq]
  calc
    _ = (Zsign (M.T p.1 p.2)*Zsign (M.T p.1 p.2)) *
        (diagonAmp (labelOut M e b p) i * diagonAmp (labelOut M e b p) j) := by ring
    _ = _ := by rw [D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_sq,one_mul]

end
end DAG.RibbonMaskTransport
end PartMaskLabels

section PartExtractBank
open scoped BigOperators Classical
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module (ZMod 2) A] [Module (ZMod 2) C]

abbrev shiftLin (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P) :=
  (shift M hp).toZModLinearMap 2

theorem nondegenerate_split_from_mask (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (hiso : ∀ c d, M.Q (shift M hp c) d = 0) :
    let X := LinearMap.range (shiftLin M hp)
    ∃ (Y : Submodule (ZMod 2) A) (e : X × Y ≃+ A) (b : C →+ X),
      Function.Surjective b ∧
      (∀ c, shift M hp c = e (b c,0)) ∧
      (∀ x d, M.Q (e (x,0)) d = 0) := by
  let L := shiftLin M hp
  let U := LinearMap.range L
  change ∃ (Y : Submodule (ZMod 2) A) (e : U × Y ≃+ A) (b : C →+ U), _
  obtain ⟨Y,hY⟩ := exists_isCompl U
  let e := (U.prodEquivOfIsCompl Y hY).toAddEquiv
  let b := L.rangeRestrict.toAddMonoidHom
  have hsurj : Function.Surjective b := by
    intro x
    obtain ⟨c,hc⟩ := x.property
    exact ⟨c,Subtype.ext hc⟩
  have ha (x : U) : e (x,0) = (x:A) := by
    simp [e,Submodule.coe_prodEquivOfIsCompl]
  refine ⟨Y,e,b,hsurj,?_⟩
  constructor
  · intro c
    rw [ha]
    rfl
  · intro x d
    rw [ha]
    obtain ⟨c,rfl⟩ := hsurj x
    exact hiso c d

end
end DAG.RibbonMaskTransport
end PartExtractBank

section PartDensityConnect
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype B] [Fintype X] [Fintype C] [Fintype D]
  [Fintype (BasisOut X Y)] [Module (ZMod 2) C] [Module (ZMod 2) D]
  [Module (ZMod 2) (BasisOut X Y)] [FiniteDimensional (ZMod 2) (BasisOut X Y)]
abbrev labelLin (M : PhaseBlocks A B C D) (e : X × Y ≃+ A) (b : C →+ X) :
    (C × D) →ₗ[ZMod 2] Dual (ZMod 2) (BasisOut X Y) where
  toFun p := (labelOut M e b p).toZModLinearMap 2
  map_add' p q := by
    ext x
    change (labelOut M e b (p+q)) x = (labelOut M e b p) x + (labelOut M e b q) x
    rw [map_add, AddMonoidHom.add_apply]
  map_smul' c p := by
    ext x
    change (labelOut M e b (c • p)) x = c • (labelOut M e b p) x
    exact (labelOut M e b).toZModLinearMap 2 |>.map_smul c p |> fun h =>
      congrArg (fun t : BasisOut X Y →+ K => t x) h

abbrev residualImage (M : PhaseBlocks A B C D) (e : X × Y ≃+ A) (b : C →+ X) := (labelLin M e b).range
abbrev residualPush (M : PhaseBlocks A B C D) (e : X × Y ≃+ A) (b : C →+ X) :=
  (labelLin M e b).rangeRestrict.toAddMonoidHom

omit [Fintype B] [Fintype X] [Fintype C] [Fintype D] [Fintype (BasisOut X Y)]
  [FiniteDimensional (ZMod 2) (BasisOut X Y)] in
theorem residualPush_surj (M : PhaseBlocks A B C D) (e : X × Y ≃+ A) (b : C →+ X) :
    Function.Surjective (residualPush M e b) := by
  intro a
  obtain ⟨p,hp⟩ := a.property
  exact ⟨p,Subtype.ext hp⟩

/-- PT of the literal recorded state in the double-Walsh basis. -/
def actualWalshPT
    (M : PhaseBlocks A B C D) (e : X × Y ≃+ A) (r : C × D → ℝ) :
    Matrix (BasisOut X Y × BasisOut X Y) (BasisOut X Y × BasisOut X Y) ℂ := fun i j =>
  ((∑ p : C × D, r p *
    (bilatOnShift M e i.1.1 j.2.1 i.1.2 j.2.2 p.1 p.2 *
     bilatOnShift M e j.1.1 i.2.1 j.1.2 i.2.2 p.1 p.2)) /
    ((Fintype.card (BasisOut X Y):ℝ)*(∑ p,r p)) : ℝ)

omit [FiniteDimensional (ZMod 2) (BasisOut X Y)] in
theorem actualWalsh_fibre
    (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (e : X × Y ≃+ A) (b : C →+ X)
    (hb : ∀ c, shift M hp c = e (b c,0)) (hq : ∀ x d, M.Q (e (x,0)) d = 0)
    [Fintype (residualImage M e b)] [Fintype ↥(residualPush M e b).ker]
    (r : C × D → ℝ) (hr : 0 < ∑ p, r p) :
    actualWalshPT M e r = DAG.StochasticCube.conditionalMat
      (fun v : residualImage M e b => fun x : BasisOut X Y => sign (v.val x))
      (fibreWeight (residualPush M e b) r) := by
  let T : (C × D) →+ residualImage M e b := residualPush M e b
  ext i j
  let f (a : residualImage M e b) := diagonAmp a.val.toAddMonoidHom (i.1,j.2) *
    diagonAmp a.val.toAddMonoidHom (j.1,i.2)
  have hf (p : C × D) : f (T p) = diagonAmp (labelOut M e b p) (i.1,j.2) *
      diagonAmp (labelOut M e b p) (j.1,i.2) := rfl
  have hmass : (∑ p, r p) =
      (Fintype.card ↥T.ker:ℝ)*(∑ a : residualImage M e b, fibreWeight T r a) := by
    simpa using push_integrand (B := residualImage M e b) T r (fun _ => 1)
  let _ : Nonempty ↥T.ker := ⟨0⟩
  have hK : (0:ℝ) < Fintype.card ↥T.ker := by positivity
  have hS : 0 < ∑ a : residualImage M e b, fibreWeight T r a := by
    rw [hmass] at hr
    exact pos_of_mul_pos_right hr hK.le
  have hsum : (∑ p : C × D, r p*f (T p)) /
      ((Fintype.card (BasisOut X Y):ℝ)*(∑ p, r p)) =
      (∑ a : residualImage M e b, fibreWeight T r a*f a) /
      ((Fintype.card (BasisOut X Y):ℝ)*(∑ a : residualImage M e b, fibreWeight T r a)) := by
    rw [push_integrand (B := residualImage M e b) T r f,hmass]
    have hO : (Fintype.card (BasisOut X Y):ℝ) ≠ 0 := by positivity
    field_simp [hK.ne',hS.ne',hO]
  change (((∑ p : C × D, r p *
    (bilatOnShift M e (i.1,j.2).1.1 (i.1,j.2).2.1 (i.1,j.2).1.2 (i.1,j.2).2.2 p.1 p.2 *
     bilatOnShift M e (j.1,i.2).1.1 (j.1,i.2).2.1 (j.1,i.2).1.2 (j.1,i.2).2.2 p.1 p.2)) /
    ((Fintype.card (BasisOut X Y):ℝ)*(∑ p,r p)) : ℝ) : ℂ) =
    (( ((Fintype.card (BasisOut X Y):ℝ)*(∑ a : residualImage M e b, fibreWeight T r a))⁻¹ *
      ∑ a : residualImage M e b, fibreWeight T r a *
      ((if i.1 = j.2 then sign (a.val i.1) else 0) *
       (if j.1 = i.2 then sign (a.val j.1) else 0)) : ℝ) : ℂ)
  apply congrArg Complex.ofReal
  rw [show (∑ p : C × D, r p *
    (bilatOnShift M e (i.1,j.2).1.1 (i.1,j.2).2.1 (i.1,j.2).1.2 (i.1,j.2).2.2 p.1 p.2 *
     bilatOnShift M e (j.1,i.2).1.1 (j.1,i.2).2.1 (j.1,i.2).1.2 (j.1,i.2).2.2 p.1 p.2)) =
      ∑ p : C × D, r p*f (T p) from
    Finset.sum_congr rfl (fun p _ => congrArg (r p * ·)
      ((global_phase_cancels M hp e b hb hq p (i.1,j.2) (j.1,i.2)).trans (hf p).symm))]
  rw [hsum, div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  simp only [f,diagonAmp,Zsign, LinearMap.toAddMonoidHom_coe]
  by_cases h₁ : i.1 = j.2 <;> by_cases h₂ : j.1 = i.2 <;> simp [h₁,h₂,eq_comm]
end
end DAG.RibbonMaskTransport
end PartDensityConnect

section PartTraceIsometry
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
namespace DAG.RibbonMaskTransport
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A two-sided change of physical orthonormal basis preserves the complex
trace norm, allowing different source and target index types. -/
private theorem trace_pt_change_basis (M : Matrix I I ℂ) (U : Matrix J I ℂ)
    (hU : Uᴴ*U = 1) :
    let N := U*M*Uᴴ
    ((CFC.sqrt (Nᴴ*N)).trace).re = ((CFC.sqrt (Mᴴ*M)).trace).re := by
  dsimp only
  let R := CFC.sqrt (Mᴴ*M)
  have hm : 0 ≤ Mᴴ*M := Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self M)
  have hr : 0 ≤ R := CFC.sqrt_nonneg _
  have hsq : R*R = Mᴴ*M := CFC.sqrt_mul_sqrt_self _ hm
  have hn : 0 ≤ U*R*Uᴴ := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hr).mul_mul_conjTranspose_same U)
  have move (Q P : Matrix I I ℂ) :
      (U*Q*Uᴴ)*(U*P*Uᴴ) = U*(Q*P)*Uᴴ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have hpos : (U*R*Uᴴ)*(U*R*Uᴴ) = (U*M*Uᴴ)ᴴ*(U*M*Uᴴ) := by
    rw [move,hsq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc U Mᴴ Uᴴ, move]
  rw [CFC.sqrt_unique hpos hn, Matrix.trace_mul_comm (U*R) Uᴴ,← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul]

end
end DAG.RibbonMaskTransport
end PartTraceIsometry

section PartLocalPT
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
noncomputable section
variable {A B X Y : Type*}
def swapSecond (A B : Type*) : ((A × B) × (A × B)) ≃ ((A × B) × (A × B)) where
  toFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  left_inv := by rintro ⟨⟨a,b⟩,c,d⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,c,d⟩; rfl

private theorem tensor_pt_covariant [Fintype A] [Fintype B]
    (M : Matrix (A × B) (A × B) ℂ) (U : Matrix X A ℂ) (V : Matrix Y B ℂ) :
    partialTranspose ((U ⊗ₖ V)*M*(U ⊗ₖ V)ᴴ) =
      (U ⊗ₖ V.map star)*partialTranspose M*(U ⊗ₖ V.map star)ᴴ := by
  ext i j
  simp only [partialTranspose,Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply, star_mul, star_star]
  let f (p : (A × B) × (A × B)) : ℂ :=
    (U i.1 p.2.1 * V j.2 p.2.2 * M p.2 p.1) * (star (V i.2 p.1.2) * star (U j.1 p.1.1))
  let g (p : (A × B) × (A × B)) : ℂ :=
    (U i.1 p.2.1 * star (V i.2 p.2.2) * M (p.2.1,p.1.2) (p.1.1,p.2.2)) *
      (V j.2 p.1.2 * star (U j.1 p.1.1))
  change (∑ a : A × B, ∑ b : A × B, f (a,b)) = ∑ a : A × B, ∑ b : A × B, g (a,b)
  rw [← Fintype.sum_prod_type f, ← Fintype.sum_prod_type g, ← Equiv.sum_comp (swapSecond A B) f]
  apply Finset.sum_congr rfl
  rintro ⟨⟨a,b⟩,c,d⟩ _
  simp only [f,g,swapSecond,Equiv.coe_fn_mk]
  ring

theorem tensor_pt_invariant
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
    (M : Matrix (A × B) (A × B) ℂ) (U : Matrix X A ℂ) (V : Matrix Y B ℂ)
    (hU : Uᴴ*U = 1) (hV : (V.map star)ᴴ*(V.map star) = 1) :
    let T := partialTranspose ((U ⊗ₖ V)*M*(U ⊗ₖ V)ᴴ)
    let S := partialTranspose M
    ((CFC.sqrt (Tᴴ*T)).trace).re = ((CFC.sqrt (Sᴴ*S)).trace).re := by
  dsimp only
  rw [tensor_pt_covariant]
  apply trace_pt_change_basis
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU,hV,one_kronecker_one]

end
end DAG.RibbonMaskTransport
end PartLocalPT

section PartOrthogonal
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Matrix Module
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Fintype U]

def realWalsh (L : U →+ (V →+ K)) : Matrix U V ℂ :=
  fun u v => ((sign (L u v) / Real.sqrt (Fintype.card U:ℝ) : ℝ) : ℂ)

theorem walsh_isometry (L : U →+ (V →+ K))
    (detect : ∀ v w, (∀ u, L u v = L u w) → v = w) :
    (realWalsh L)ᴴ*realWalsh L = 1 := by
  have hN : (0:ℝ) < Fintype.card U := by positivity
  have hsN : Real.sqrt (Fintype.card U:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
  ext v w
  let f : U →+ K := {
    toFun := fun u => L u v + L u w
    map_zero' := by simp
    map_add' := by intro a b; simp only [map_add,AddMonoidHom.add_apply]; abel }
  have hterm (u : U) :
      star (realWalsh L u v)*realWalsh L u w = ((sign (f u)/(Fintype.card U:ℝ) : ℝ) : ℂ) := by
    simp only [realWalsh,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hN.le, ← sign_mul]
    rfl
  have hzero : (∀ u, f u = 0) ↔ v=w := by
    constructor
    · intro h
      apply detect
      intro u
      exact (show L u v + L u w = 0 from h u) |> fun hh => by
        have hs : L u w + L u w = 0 := by
          rw [← two_mul, show (2:K)=0 by decide, zero_mul]
        exact add_left_cancel (show L u w + L u v = L u w + L u w by rw [add_comm (L u w) (L u v),hh,hs])
    · rintro rfl u
      change L u v + L u v = 0
      rw [← two_mul, show (2:K)=0 by decide, zero_mul]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply,hterm,← Complex.ofReal_sum,← Finset.sum_div]
  rw [D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_sum]
  simp_rw [hzero]
  by_cases h : v=w
  · subst w; simp [hN.ne']
  · simp [h]

end
end DAG.RibbonMaskTransport
end PartOrthogonal
