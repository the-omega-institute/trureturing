/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/MarkedRecorderProfile
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/MarkedRecorderProfile
   mirror-E: none(waiver:symbolic-finite-character-transport)
   anchors: []
   utility: none
   digest: Exact physical versus residual recorder profiles, branch probabilities and weighted norm. -/

import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile.MarkedRecorderCoordinates
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile.ResidualSpectralTransport

/-!
Omega original.

Identical branch probabilities and exact flagged partial-transpose profile after residual compression.
-/

section PartRawAmplitude
open scoped BigOperators Classical
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype A] [Fintype B] [Fintype X]

def bornAmp (M : PhaseBlocks A B C D) (a : A) (b : B) (c : C) (d : D) : ℝ :=
  Zsign (total M a b c d)/Real.sqrt ((Fintype.card A:ℝ)*Fintype.card B)

private theorem actual_normalized_right_walsh (M : PhaseBlocks A B C D) (hc : Fintype.card A = Fintype.card B)
      (x z : A) (c : C) (d : D) :
  (∑ y : B, (realWalsh M.P z y).re * bornAmp M x y c d) =
    recordedFourier M x z c d/Real.sqrt (Fintype.card A:ℝ) := by
  have ha : (0:ℝ) < Fintype.card A := by positivity
  have hb : (0:ℝ) < Fintype.card B := by positivity
  have he (y : B) : (realWalsh M.P z y).re*bornAmp M x y c d =
    ((Zsign (total M x y c d)*Zsign (M.P z y))/(Fintype.card B:ℝ))/Real.sqrt (Fintype.card A:ℝ) := by
    simp only [realWalsh,Complex.ofReal_re,bornAmp]
    rw [Real.sqrt_mul ha.le]
    have hsa := (Real.sqrt_pos.mpr ha).ne'
    have hsb := (Real.sqrt_pos.mpr hb).ne'
    field_simp [hsa,hsb,hb.ne']
    simp only [hc]
    calc
      _ = Zsign (M.P z y)*Zsign (total M x y c d)*(Fintype.card B:ℝ) := by ring
      _ = Zsign (M.P z y)*Zsign (total M x y c d)*Real.sqrt (Fintype.card B:ℝ)^2 := by rw [Real.sq_sqrt hb.le]
      _ = _ := by ring
  simp_rw [he,← Finset.sum_div]
  rfl

omit [Fintype X] in
private theorem normalizing_congruence {n m : ℝ} (hn : 0 < n) (hm : 0 < m) (a b c : ℝ) :
    (a/Real.sqrt n)*(b/Real.sqrt n)*(c/Real.sqrt m) = (a*b*c/n)/Real.sqrt m := by
  have hsn := (Real.sqrt_pos.mpr hn).ne'
  have hsm := (Real.sqrt_pos.mpr hm).ne'
  field_simp [hsn,hsm,hn.ne']
  rw [Real.sq_sqrt hn.le]
  ring

private theorem actual_normalized_double_walsh (M : PhaseBlocks A B C D) (hc : Fintype.card A = Fintype.card B)
    (e : X × Y ≃+ A) (u u' : X →+ K) (v v' : Y) (c : C) (d : D) :
    (∑ x : X, ∑ z : X, (Zsign (u x)/Real.sqrt (Fintype.card X:ℝ)) *
      (Zsign (u' z)/Real.sqrt (Fintype.card X:ℝ)) *
      (∑ y : B,(realWalsh M.P (e (z,v')) y).re*bornAmp M (e (x,v)) y c d)) =
      bilatOnShift M e u u' v v' c d / Real.sqrt (Fintype.card A:ℝ) := by
  simp_rw [actual_normalized_right_walsh M hc, normalizing_congruence
    (show (0:ℝ) < Fintype.card X by positivity) (show (0:ℝ) < Fintype.card A by positivity),
    ← Finset.sum_div]
  rfl

end
end DAG.RibbonMaskTransport
end PartRawAmplitude

section PartRawDensity
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype A] [Fintype B] [Fintype X] [Fintype C] [Fintype D]
  [Fintype (BasisOut X Y)]

/-- Explicit normalized transformation of the raw branch, with three
    independent binary Walsh factors and one untouched spectator factor. -/
def fromBorn (M : PhaseBlocks A B C D) (e : X × Y ≃+ A)
    (i : BasisOut X Y × BasisOut X Y) (p : C × D) : ℝ :=
  ∑ x : X, ∑ z : X, (Zsign (i.1.1 x)/Real.sqrt (Fintype.card X:ℝ)) *
    (Zsign (i.2.1 z)/Real.sqrt (Fintype.card X:ℝ)) *
    (∑ y : B, (realWalsh M.P (e (z,i.2.2)) y).re*bornAmp M (e (x,i.1.2)) y p.1 p.2)

def rawTransformedDensity (M : PhaseBlocks A B C D) (e : X × Y ≃+ A)
    (r : C × D → ℝ) : Matrix (BasisOut X Y × BasisOut X Y) (BasisOut X Y × BasisOut X Y) ℂ :=
  fun i j => (( (∑ p : C × D, r p*(fromBorn M e i p*fromBorn M e j p))/(∑ p,r p) : ℝ) : ℂ)

private theorem raw_density_normalization
    (M : PhaseBlocks A B C D) (e : X × Y ≃+ A)
    (hc : Fintype.card A = Fintype.card B)
    (hG : Fintype.card A = Fintype.card (BasisOut X Y)) (r : C × D → ℝ) :
    partialTranspose (rawTransformedDensity M e r) = actualWalshPT M e r := by
  have h (i : BasisOut X Y × BasisOut X Y) (p : C × D) :
      fromBorn M e i p =
        bilatOnShift M e i.1.1 i.2.1 i.1.2 i.2.2 p.1 p.2 / Real.sqrt (Fintype.card A:ℝ) :=
    actual_normalized_double_walsh M hc e _ _ _ _ _ _
  ext i j
  simp only [partialTranspose,rawTransformedDensity,actualWalshPT,h,div_mul_div_comm, ← pow_two]
  rw [Real.sq_sqrt (by positivity),hG]
  apply congrArg Complex.ofReal
  simp_rw [← mul_div_assoc, ← Finset.sum_div, div_div]

end
end DAG.RibbonMaskTransport
end PartRawDensity

section PartRawOperator
open scoped BigOperators ComplexOrder MatrixOrder Classical Kronecker
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype C] [Fintype D] [Fintype (X →+ K)]

def castChart (X : Type*) [AddCommGroup X] : (X →+ K) →+ (X →+ K) := AddMonoidHom.id _

def shiftMatrix (e : X × Y ≃+ A) : Matrix (BasisOut X Y) A ℂ :=
  fun i a => if (e.symm a).2 = i.2 then realWalsh (castChart X) i.1 (e.symm a).1 else 0

def rawBornVector (M : PhaseBlocks A B C D) (p : C × D) : A × B → ℂ :=
  fun i => ((bornAmp M i.1 i.2 p.1 p.2 : ℝ) : ℂ)

omit [Fintype A] [Fintype Y] in
private theorem shiftMatrix_entry (e : X × Y ≃+ A) (hX : Fintype.card (X →+ K) = Fintype.card X) (i : BasisOut X Y) (x : X) (y : Y) :
    shiftMatrix e i (e (x,y)) =
      if y = i.2 then ((Zsign (i.1 x)/Real.sqrt (Fintype.card X:ℝ) : ℝ) : ℂ) else 0 := by
  simp [shiftMatrix, realWalsh, castChart,hX, Zsign]

def bornRecord (M : PhaseBlocks A B C D) (r : C × D → ℝ) :
    Matrix (A × B) (A × B) ℂ :=
  ∑ p, ((r p/(∑ p,r p) : ℝ):ℂ) •
    vecMulVec (rawBornVector M p) (fun j => star (rawBornVector M p j))

omit [Fintype A] [Fintype X] in
private theorem shift_isometry (e : X × Y ≃+ A)
    (hd : ∀ x x' : X, (∀ u : X →+ K, u x = u x') → x = x') :
    (shiftMatrix e)ᴴ*shiftMatrix e = 1 := by
  let H := realWalsh (castChart X)
  have hh : Hᴴ * H = 1 := walsh_isometry _ hd
  ext a b
  rw [Matrix.mul_apply]
  rw [Fintype.sum_prod_type (fun i : BasisOut X Y =>
    (shiftMatrix e)ᴴ a i * shiftMatrix e i b)]
  by_cases hab : (e.symm a).2 = (e.symm b).2
  · simp only [Matrix.conjTranspose_apply,shiftMatrix,hab]
    have hsum (u : X →+ K) :
        (∑ v : Y, star (if (e.symm b).2 = v then H u (e.symm a).1 else 0) *
          (if (e.symm b).2 = v then H u (e.symm b).1 else 0)) =
            star (H u (e.symm a).1)*H u (e.symm b).1 := by
      rw [Finset.sum_eq_single (e.symm b).2]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · simp
    change (∑ u : X →+ K, ∑ v : Y, star (if (e.symm b).2 = v then H u (e.symm a).1 else 0) *
          (if (e.symm b).2 = v then H u (e.symm b).1 else 0)) = _
    simp_rw [hsum]
    change (Hᴴ*H) (e.symm a).1 (e.symm b).1 = _
    rw [hh]
    have he : (e.symm a).1 = (e.symm b).1 ↔ a=b := by
      constructor
      · intro h; exact e.symm.injective (Prod.ext h hab)
      · rintro rfl; rfl
    simp [Matrix.one_apply,he]
  · have hne : a ≠ b := fun h => hab (congrArg (fun x => (e.symm x).2) h)
    rw [Matrix.one_apply_ne hne]
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    by_cases h : (e.symm a).2=v
    · have h' : (e.symm b).2 ≠ v := fun j => hab (h.trans j.symm)
      simp [Matrix.conjTranspose_apply,shiftMatrix,h,h']
    · simp [Matrix.conjTranspose_apply,shiftMatrix,h]

end
end DAG.RibbonMaskTransport
end PartRawOperator

section PartMixConj
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Matrix
namespace DAG.RibbonMaskTransport
noncomputable section
variable {I J O : Type*} [Fintype I] [Fintype O]

def mixture (r : O → ℝ) (v : O → I → ℂ) : Matrix I I ℂ :=
  ∑ p, ((r p/(∑ p,r p) : ℝ):ℂ) •
    vecMulVec (v p) (fun j => star (v p j))

private theorem mixture_conj (r : O → ℝ) (v : O → I → ℂ) (U : Matrix J I ℂ) :
    U*mixture r v*Uᴴ = mixture r (fun p => U *ᵥ v p) := by
  unfold mixture
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  congr 2
  funext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul]

omit [Fintype I] in
private theorem mixture_of_real (r : O → ℝ) (v : O → I → ℝ) (i j : I) :
    mixture r (fun p i => (v p i : ℂ)) i j =
    (( (∑ p, r p*(v p i*v p j))/(∑ p,r p) : ℝ) : ℂ) := by
  simp only [mixture,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
    Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  simp_rw [div_mul_eq_mul_div,←Finset.sum_div]

end
end DAG.RibbonMaskTransport
end PartMixConj

section PartOperatorWiring
open scoped BigOperators ComplexOrder MatrixOrder Classical Kronecker
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype C] [Fintype D] [Fintype (X →+ K)]

omit [Fintype C] [Fintype D] in
private theorem right_matrix_vector (M : PhaseBlocks A B C D) (p : C × D) (a z : A) :
    (((1 : Matrix A A ℂ) ⊗ₖ realWalsh M.P) *ᵥ rawBornVector M p) (a,z) =
     (( (∑ y : B,(realWalsh M.P z y).re*bornAmp M a y p.1 p.2) : ℝ):ℂ) := by
  simp only [Matrix.mulVec,dotProduct]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul,rawBornVector,
      realWalsh,Complex.ofReal_re,← Complex.ofReal_mul,Complex.ofReal_sum]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro y _
    simp [Matrix.one_apply_ne (Ne.symm hk)]
  · simp

omit [Fintype C] [Fintype D] in
set_option backward.isDefEq.respectTransparency false in
private theorem local_operator_vector (M : PhaseBlocks A B C D) (e : X × Y ≃+ A)
    (hX : Fintype.card (X →+ K) = Fintype.card X) (p : C × D)
    (i : BasisOut X Y × BasisOut X Y) :
    (((shiftMatrix e) ⊗ₖ ((shiftMatrix e)*realWalsh M.P)) *ᵥ rawBornVector M p) i =
      (fromBorn M e i p : ℂ) := by
  have he := Matrix.mul_kronecker_mul (shiftMatrix e) (1 : Matrix A A ℂ)
      (shiftMatrix e) (realWalsh M.P)
  rw [Matrix.mul_one] at he
  rw [he,← Matrix.mulVec_mulVec]
  let v := ((1 : Matrix A A ℂ) ⊗ₖ realWalsh M.P) *ᵥ rawBornVector M p
  change ((shiftMatrix e ⊗ₖ shiftMatrix e) *ᵥ v) i = _
  rw [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp (e.toEquiv.prodCongr e.toEquiv)]
  simp only [Equiv.prodCongr_apply,Prod.map_apply,Fintype.sum_prod_type]
  let h (u : X →+ K) (x : X) : ℂ :=
    ((Zsign (u x)/Real.sqrt (Fintype.card X:ℝ) : ℝ) : ℂ)
  let S (x z : X) (y t : Y) :=
    ((if y = i.1.2 then h i.1.1 x else 0) * (if t = i.2.2 then h i.2.1 z else 0)) *
      v (e (x,y),e (z,t))
  have hterm (x z : X) (y t : Y) :
      (shiftMatrix e ⊗ₖ shiftMatrix e) i (e (x,y),e (z,t))*v (e (x,y),e (z,t)) =
      S x z y t := by
    change (shiftMatrix e i.1 (e (x,y))*shiftMatrix e i.2 (e (z,t)))*v (e (x,y),e (z,t)) = _
    rw [shiftMatrix_entry e hX,shiftMatrix_entry e hX]
  change (∑ x : X, ∑ y : Y, ∑ z : X, ∑ t : Y,
    (shiftMatrix e ⊗ₖ shiftMatrix e) i (e (x,y),e (z,t))*v (e (x,y),e (z,t))) = _
  have hh :
      (∑ x : X, ∑ y : Y, ∑ z : X, ∑ t : Y,
        (shiftMatrix e ⊗ₖ shiftMatrix e) i (e (x,y),e (z,t))*v (e (x,y),e (z,t))) =
      ∑ x : X, ∑ y : Y, ∑ z : X, ∑ t : Y, S x z y t := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro t _
    exact hterm x z y t
  rw [hh]
  have t_zero (x z : X) (y : Y) :
      (∑ t : Y, S x z y t) = S x z y i.2.2 := by
    rw [Finset.sum_eq_single i.2.2]
    · intro t _ ht
      simp [S,ht]
    · simp
  simp_rw [t_zero]
  have y_zero (x : X) :
      (∑ y : Y, ∑ z : X, S x z y i.2.2) = ∑ z : X, S x z i.1.2 i.2.2 := by
    rw [Finset.sum_eq_single i.1.2]
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro z _
      simp [S,hy]
    · simp
  simp_rw [y_zero]
  simp only [S,ite_true]
  change (∑ x : X, ∑ z : X, (h i.1.1 x*h i.2.1 z)*v (e (x,i.1.2),e (z,i.2.2))) = _
  have hv (x z : X) : v (e (x,i.1.2),e (z,i.2.2)) =
      ((∑ b : B,(realWalsh M.P (e (z,i.2.2)) b).re*
         bornAmp M (e (x,i.1.2)) b p.1 p.2 : ℝ):ℂ) :=
    right_matrix_vector M p _ _
  simp_rw [hv]
  simp only [h, ← Complex.ofReal_mul, ← Complex.ofReal_sum, fromBorn]

private theorem rawTransformedDensity_is_local (M : PhaseBlocks A B C D) (e : X × Y ≃+ A)
    (hX : Fintype.card (X →+ K) = Fintype.card X) (r : C × D → ℝ) :
    let U := shiftMatrix e ⊗ₖ (shiftMatrix e * realWalsh M.P)
    rawTransformedDensity M e r = U*bornRecord M r*Uᴴ := by
  dsimp only
  let U := shiftMatrix e ⊗ₖ (shiftMatrix e * realWalsh M.P)
  change _ = U * mixture r (rawBornVector M) * Uᴴ
  rw [mixture_conj]
  dsimp only [U]
  rw [show (fun p : C × D =>
      (shiftMatrix e ⊗ₖ (shiftMatrix e * realWalsh M.P)) *ᵥ rawBornVector M p) =
    (fun p i => (fromBorn M e i p : ℂ)) from
    funext (fun p => funext (local_operator_vector M e hX p))]
  ext i j
  exact (mixture_of_real r (fun p i => fromBorn M e i p) i j).symm

end
end DAG.RibbonMaskTransport
end PartOperatorWiring

section PartDualDetect
open scoped BigOperators Classical
open Module
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section

variable (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

private theorem all_binary_chars_detect (x y : V) (h : ∀ u : V →+ K, u x = u y) : x = y := by
  let b := Module.finBasis (ZMod 2) V
  apply b.repr.injective
  ext i
  exact h (b.coord i).toAddMonoidHom

private theorem all_binary_chars_card [Fintype V] [Fintype (V →+ K)] :
    Fintype.card (V →+ K) = Fintype.card V := by
  let b := Module.finBasis (ZMod 2) V
  let e₁ : (V →+ K) ≃ Dual (ZMod 2) V := (AddMonoidHom.toZModLinearMapEquiv 2).toEquiv
  exact Fintype.card_congr (e₁.trans (b.dualBasis.equivFun.toEquiv.trans b.equivFun.toEquiv.symm))

end
end DAG.RibbonMaskTransport
end PartDualDetect

section PartBornPhysicalBound
open scoped BigOperators ComplexOrder MatrixOrder Classical Kronecker
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype C] [Fintype D] [Fintype (X →+ K)] [Fintype (B →+ K)]
  [Module (ZMod 2) X] [FiniteDimensional (ZMod 2) X]
  [Module (ZMod 2) B] [FiniteDimensional (ZMod 2) B]
  [Module (ZMod 2) C] [Module (ZMod 2) D]
  [Module (ZMod 2) (BasisOut X Y)] [FiniteDimensional (ZMod 2) (BasisOut X Y)]

omit [Fintype B] [Fintype C] [Fintype D] [Fintype (B →+ K)] [Module (ZMod 2) B] [FiniteDimensional (ZMod 2) B] [Module (ZMod 2) C] [Module (ZMod 2) D] in
private theorem fixed_star_walsh (M : PhaseBlocks A B C D) (a : A) (b : B) :
    star (realWalsh M.P a b) = realWalsh M.P a b := by
  simp [realWalsh]

omit [Fintype A] [Fintype X] [Fintype Y] [Module (ZMod 2) X] [FiniteDimensional (ZMod 2) X] [Module (ZMod 2) (BasisOut X Y)] [FiniteDimensional (ZMod 2) (BasisOut X Y)] in
private theorem fixed_star_shift (e : X × Y ≃+ A) (i : BasisOut X Y) (a : A) :
    star (shiftMatrix e i a) = shiftMatrix e i a := by
  by_cases h : (e.symm a).2=i.2 <;> simp [shiftMatrix,h,realWalsh]

omit [Fintype B] [Fintype X] [Fintype Y] [Fintype C] [Fintype D] [Fintype (B →+ K)]
  [Module (ZMod 2) X] [FiniteDimensional (ZMod 2) X] [Module (ZMod 2) B]
  [FiniteDimensional (ZMod 2) B] [Module (ZMod 2) C] [Module (ZMod 2) D]
  [Module (ZMod 2) (BasisOut X Y)] [FiniteDimensional (ZMod 2) (BasisOut X Y)] in
private theorem fixed_star_right (M : PhaseBlocks A B C D) (e : X × Y ≃+ A) :
    ((shiftMatrix e)*realWalsh M.P).map star = (shiftMatrix e)*realWalsh M.P := by
  ext i b
  simp only [Matrix.map_apply, Matrix.mul_apply,star_sum, star_mul, fixed_star_shift, fixed_star_walsh,
    mul_comm (realWalsh M.P _ _)]

set_option backward.isDefEq.respectTransparency false in
omit [Fintype (B →+ K)] [Module (ZMod 2) C] [Module (ZMod 2) D] [Module (ZMod 2) (BasisOut X Y)] [FiniteDimensional (ZMod 2) (BasisOut X Y)] in
private theorem born_trace_equivalence (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (e : X × Y ≃+ A) (r : C × D → ℝ) :
    let S := partialTranspose (bornRecord M r)
    let T := partialTranspose (rawTransformedDensity M e r)
    ((CFC.sqrt (Sᴴ*S)).trace).re = ((CFC.sqrt (Tᴴ*T)).trace).re := by
  let U := shiftMatrix e
  let W := realWalsh M.P
  have hU : Uᴴ*U = 1 := shift_isometry e (all_binary_chars_detect X)
  have hW : Wᴴ*W = 1 := by
    apply walsh_isometry
    intro x y h
    apply all_binary_chars_detect B
    intro l
    obtain ⟨k,rfl⟩ := hp.2 l
    exact h k
  have hV : ((U*W).map star)ᴴ*((U*W).map star) = 1 := by
    change (((shiftMatrix e)*realWalsh M.P).map star)ᴴ*(((shiftMatrix e)*realWalsh M.P).map star)=_
    rw [fixed_star_right M e]
    change (U*W)ᴴ*(U*W)=_
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U W, hU, Matrix.one_mul,hW]
  dsimp only
  rw [rawTransformedDensity_is_local M e (all_binary_chars_card X) r]
  exact (tensor_pt_invariant (bornRecord M r) U (U*W) hU hV).symm

end
end DAG.RibbonMaskTransport
end PartBornPhysicalBound

section PartLowerTransfer
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Module Matrix
namespace DAG.RibbonMaskTransport
noncomputable section
variable {G A V : Type*} [AddCommGroup G] [Module (ZMod 2) G] [FiniteDimensional (ZMod 2) G] [Fintype G] [DecidableEq G]
  [AddCommGroup A] [Fintype A] [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  [Fintype (Dual (ZMod 2) V)]

omit [DecidableEq G] in
private theorem fibre_pullback_constant {B : Type*} [AddCommGroup B]
    (T : A →+ B) [Fintype ↥T.ker] (ht : Function.Surjective T) (q : B → ℝ) (b : B) :
    fibreWeight T (fun p => q (T p)) b = q b := by
  unfold fibreWeight
  have h : (∑ p ∈ Finset.univ with T p = b, q (T p)) =
      ∑ p ∈ Finset.univ with T p = b, q b := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [h,Finset.sum_const,nsmul_eq_mul,card_of_filter T ht]
  have : Nonempty ↥T.ker := ⟨0⟩
  have hz : (Fintype.card ↥T.ker:ℝ) ≠ 0 := by positivity
  field_simp

end
end DAG.RibbonMaskTransport
end PartLowerTransfer

section PartFibrePull
open scoped BigOperators Classical
namespace DAG.RibbonMaskTransport
noncomputable section
variable {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B]
private theorem fibre_pullback_fun (T : A →+ B) [Fintype ↥T.ker] (ht : Function.Surjective T) (q : B → ℝ) :
    fibreWeight T (q ∘ T) = q :=
  funext (fibre_pullback_constant T ht q)

end
end DAG.RibbonMaskTransport
end PartFibrePull

section PartProfileIdentity
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype C] [Fintype D] [Fintype (X →+ K)] [Fintype (B →+ K)]
  [Module K X] [FiniteDimensional K X] [Module K B] [FiniteDimensional K B]
  [Module K C] [Module K D] [Module K (BasisOut X Y)] [FiniteDimensional K (BasisOut X Y)]

/-- The actual Born probability of a (possibly stochastic) record. -/
def rawFlagProb (M : PhaseBlocks A B C D) (r : C × D → ℝ) : ℝ :=
  ∑ p : C × D, outcomeMass M p.1 p.2 * r p

/-- Bayes weights, before cancellation of the uniform raw Born prior. -/
def actualBornRecord (M : PhaseBlocks A B C D) (r : C × D → ℝ) : Matrix (A × B) (A × B) ℂ :=
  ∑ p : C × D, (↑(outcomeMass M p.1 p.2*r p/rawFlagProb M r):ℂ) •
    vecMulVec (rawBornVector M p) (fun j => star (rawBornVector M p j))

omit [Fintype (B →+ K)] [Module K B] [FiniteDimensional K B] [Module K C] [Module K D] in
private theorem born_flag_uniform_prior (M : PhaseBlocks A B C D) (r : C × D → ℝ) :
    rawFlagProb M r =
      (∑ p,r p)/(Fintype.card (C × D):ℝ) := by
  simp_rw [rawFlagProb,outcomeMass_eq,←Finset.mul_sum,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,mul_comm]

omit [Fintype (B →+ K)] [Module K B] [FiniteDimensional K B] [Module K C] [Module K D] in
private theorem actual_bayes_to_bornRecord (M : PhaseBlocks A B C D) (r : C × D → ℝ) (hr : 0 < ∑ p,r p) :
    actualBornRecord M r = bornRecord M r := by
  unfold actualBornRecord bornRecord
  apply Finset.sum_congr rfl
  intro p _
  rw [born_flag_uniform_prior,outcomeMass_eq,Fintype.card_prod,Nat.cast_mul]
  have hC : (Fintype.card C:ℝ) ≠ 0 := by positivity
  have hD : (Fintype.card D:ℝ) ≠ 0 := by positivity
  congr 2
  field_simp [hC,hD,hr.ne']

set_option backward.isDefEq.respectTransparency false in
private theorem exact_born_profile (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (e : X × Y ≃+ A) (b : C →+ X)
    (hb : ∀ c, shift M hp c=e (b c,0)) (hq : ∀ x d, M.Q (e (x,0)) d=0)
    [Fintype (residualImage M e b)] [Fintype ↥(residualPush M e b).ker]
    [Fintype (Dual K (residualImage M e b))]
    [Fintype ↥(evalResidual (residualImage M e b)).toAddMonoidHom.ker]
    (r : C × D → ℝ) (hr : 0 < ∑ p,r p) :
    let T := residualPush M e b
    let H := residualImage M e b
    let q := fibreWeight T r
    let N := partialTranspose (actualBornRecord M r)
    rawFlagProb M r=(∑ v,q v)/(Fintype.card H:ℝ) ∧
    ((CFC.sqrt (Nᴴ*N)).trace).re =
      (Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ) *
      ((∑ l : Dual K H, |∑ v : H, sign (l v)*q v|)/(∑ v,q v)) := by
  let H := residualImage M e b
  let T : (C × D) →+ H := residualPush M e b
  let q (v : H) := fibreWeight T r v
  have ht := residualPush_surj M e b
  have hmass : (∑ p,r p) = (Fintype.card ↥T.ker:ℝ)*∑ a : H,q a := by
    simpa [q] using push_integrand (B := H) T r (fun _ => 1)
  have hcard := sum_uniform_push (A:=C×D) (B:=H) T ht (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_one] at hcard
  let _ : Nonempty ↥T.ker := ⟨0⟩
  have hk : (0:ℝ) < Fintype.card ↥T.ker := by positivity
  have hH : (0:ℝ) < Fintype.card H := by positivity
  have hn : 0 < ∑ v : H,q v := by rw [hmass] at hr; exact pos_of_mul_pos_right hr hk.le
  constructor
  · change _ = (∑ v : H,q v)/(Fintype.card H:ℝ)
    rw [born_flag_uniform_prior,hmass,hcard]
    field_simp [hk.ne',hH.ne']
  · have hc : Fintype.card A = Fintype.card B :=
      (Fintype.card_congr (AddEquiv.ofBijective M.P hp).toEquiv).trans (all_binary_chars_card B)
    have hG : Fintype.card A = Fintype.card (BasisOut X Y) := by
      change _ = Fintype.card ((X →+ K) × Y)
      rw [←Fintype.card_congr e.toEquiv,Fintype.card_prod,Fintype.card_prod,all_binary_chars_card X]
    rw [actual_bayes_to_bornRecord M r hr,born_trace_equivalence M hp e r,
      raw_density_normalization M e hc hG,actualWalsh_fibre M hp e b hb hq r hr]
    rw [compressed_partial_transpose H q hn]
    rw [DAG.StochasticCube.conditional_trace (fun v : H => fun x : Dual K H =>
      sign (x v)) q (fun v a b => D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_mul (a v) (b v)) hn]
    rfl

end
end DAG.RibbonMaskTransport
end PartProfileIdentity

section PartRecorderSurj
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Module Matrix
namespace DAG.RibbonMaskTransport
noncomputable section
variable {R H F : Type*} [AddCommGroup R] [AddCommGroup H] [Fintype R] [Fintype H] [Fintype F]

omit [Fintype H] in
/-- Exactly the residual stochastic laws are realized. The lift is a right
    inverse of projection, not a bijection of all redundant raw laws. -/
private theorem uniform_record_simplex
    (T : R →+ H) [Fintype ↥T.ker] (ht : Function.Surjective T) :
    (∀ r : F → R → ℝ, (∀ f p, 0 ≤ r f p ∧ r f p ≤ 1) → (∀ p, ∑ f,r f p=1) →
        (∀ f a, 0 ≤ fibreWeight T (r f) a ∧ fibreWeight T (r f) a ≤ 1) ∧
        (∀ a, ∑ f,fibreWeight T (r f) a=1)) ∧
    (∀ q : F → H → ℝ, (∀ f a, 0 ≤ q f a ∧ q f a ≤ 1) → (∀ a, ∑ f,q f a=1) →
      ∃ r : F → R → ℝ, (∀ f p, 0 ≤ r f p ∧ r f p ≤ 1) ∧ (∀ p, ∑ f,r f p=1) ∧
        (∀ f, fibreWeight T (r f)=q f)) := by
  refine ⟨?_,?_⟩
  · intro r h₀ h₁
    exact ⟨fun f a => fibreWeight_interval T ht (r f) (h₀ f) a,
      fun a => normalised_record_after_push T ht r h₁ a⟩
  · intro q h₀ h₁
    refine ⟨fun f => q f ∘ T,fun f p => h₀ f (T p),fun p => h₁ (T p), ?_⟩
    · intro f; exact fibre_pullback_fun T ht (q f)

end
end DAG.RibbonMaskTransport
end PartRecorderSurj

section PartSignedEndpoint
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.SignedBouquetMomentReconstruction
open D5.S3.Combinatorics.PerfectMatchings.SignedBouquetBoundary (D)
noncomputable section

@[instance_reducible] def homFinite (V : Type*) [AddCommGroup V] [Fintype V] :
    Fintype (V →+ K) :=
  Fintype.ofInjective (fun f : V →+ K => (f : V → K)) DFunLike.coe_injective

@[instance_reducible] def dualFinite (V : Type*) [AddCommGroup V] [Module K V] [Fintype V] :
    Fintype (Dual K V) :=
  Fintype.ofInjective (fun f : Dual K V => (f : V → K)) DFunLike.coe_injective

variable {A C X Y : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup X] [AddCommGroup Y]
  [Module K A] [Module K C] [Module K X] [Module K Y]
  [FiniteDimensional K A] [FiniteDimensional K X] [FiniteDimensional K Y]
  [Fintype A] [Fintype C] [Fintype X] [Fintype Y]

def sameMaskProfile (M : PhaseBlocks A A C C) (e : X×Y ≃+ A) (b : C→+X) : Prop :=
  letI : Fintype (X →+ K) := homFinite X
  letI : Fintype (A →+ K) := homFinite A
  let H := residualImage M e b
  let T : (C×C) →+ H := residualPush M e b
  letI : Fintype (Dual K (BasisOut X Y)) := dualFinite _
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype (Dual K H) := dualFinite (↥H)
  letI : Fintype ↥T.ker := Fintype.ofFinite _
  letI : Fintype ↥(evalResidual H).toAddMonoidHom.ker := Fintype.ofFinite _
  ∀ r : C×C→ℝ, (0 < ∑ p,r p) →
      let q := fibreWeight T r
      let N := partialTranspose (actualBornRecord M r)
      rawFlagProb M r=(∑ v,q v)/(Fintype.card H:ℝ) ∧
      ((CFC.sqrt (Nᴴ*N)).trace).re =
        (Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ) *
        ((∑ l : Dual K H, |∑ v : H, sign (l v)*q v|)/(∑ v,q v))

private theorem checked_mask_profile (M : PhaseBlocks A A C C) (hp : Function.Bijective M.P)
    (e : X×Y ≃+ A) (b : C→+X)
    (hb : ∀ c, shift M hp c=e (b c,0)) (hq : ∀ x d, M.Q (e (x,0)) d=0) :
    sameMaskProfile M e b := by
  let _ : Fintype (X →+ K) := homFinite X
  let _ : Fintype (A →+ K) := homFinite A
  let H := residualImage M e b
  let T : (C×C) →+ H := residualPush M e b
  let _ : Fintype (Dual K (BasisOut X Y)) := dualFinite _
  let _ : Fintype H := Fintype.ofFinite _
  let _ : Fintype (Dual K H) := dualFinite (↥H)
  let _ : Fintype ↥T.ker := Fintype.ofFinite _
  let _ : Fintype ↥(evalResidual H).toAddMonoidHom.ker := Fintype.ofFinite _
  unfold sameMaskProfile
  dsimp only
  intro r hr
  exact exact_born_profile M hp e b hb hq r hr

/-- The retained/removed mask blocks come from the actual signed-bouquet
    bilinear chart. No certificate of Bell phases is required. -/
private theorem signed_mask_computed_profile
    {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (a c : I → D n) (t : I → Bool) (S : Finset I)
    (hp : Function.Bijective (mask (signedBilin a c t) S).P)
    (hiso : ∀ r s, (mask (signedBilin a c t) S).Q (shift _ hp r) s=0) :
    let M := mask (signedBilin a c t) S
    let X := (shiftLin M hp).range
    ∃ (Y : Submodule K (Bits S)) (e : X×Y ≃+ Bits S) (b : Bits Sᶜ →+ X),
      Function.Surjective b ∧ (∀ r, shift M hp r=e (b r,0)) ∧
      (∀ x s, M.Q (e (x,0)) s=0) ∧ sameMaskProfile M e b := by
  let M := mask (signedBilin a c t) S
  obtain ⟨Y,e,b,hs,hb,hq⟩ := nondegenerate_split_from_mask M hp hiso
  exact ⟨Y,e,b,hs,hb,hq,checked_mask_profile M hp e b hb hq⟩

end
end DAG.RibbonMaskTransport
end PartSignedEndpoint

section PartWeightedProfile
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype C] [Fintype D] [Fintype (X →+ K)] [Fintype (B →+ K)]
  [Module K X] [FiniteDimensional K X] [Module K B] [FiniteDimensional K B]
  [Module K C] [Module K D] [Module K (BasisOut X Y)] [FiniteDimensional K (BasisOut X Y)]

def flaggedContribution (M : PhaseBlocks A B C D) (r : C×D → ℝ) : ℝ :=
  let N := partialTranspose (actualBornRecord M r)
  rawFlagProb M r*((CFC.sqrt (Nᴴ*N)).trace).re

set_option backward.isDefEq.respectTransparency false in
private theorem weighted_profile_every_branch (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (e : X×Y ≃+ A) (b : C→+X)
    (hb : ∀ c, shift M hp c=e (b c,0)) (hq : ∀ x d, M.Q (e (x,0)) d=0)
    [Fintype (residualImage M e b)] [Fintype ↥(residualPush M e b).ker]
    [Fintype (Dual K (residualImage M e b))]
    [Fintype ↥(evalResidual (residualImage M e b)).toAddMonoidHom.ker]
    (r : C×D→ℝ) (hn : ∀ p, 0 ≤ r p) :
    let T := residualPush M e b
    let H := residualImage M e b
    let q := fibreWeight T r
    flaggedContribution M r =
      ((Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ)/(Fintype.card H:ℝ)) *
      (∑ l : Dual K H, |∑ v : H, sign (l v)*q v|) := by
  let H := residualImage M e b
  let T : (C × D) →+ H := residualPush M e b
  let q (v : H) := fibreWeight T r v
  have ht : Function.Surjective T := residualPush_surj M e b
  have hmass : (∑ p,r p) = (Fintype.card ↥T.ker:ℝ)*∑ a : H,q a := by
    simpa [q] using push_integrand (B := H) T r (fun _ => 1)
  let _ : Nonempty ↥T.ker := ⟨0⟩
  have hk : (0:ℝ) < Fintype.card ↥T.ker := by positivity
  have hH : (0:ℝ) < Fintype.card H := by positivity
  dsimp only
  by_cases hr : 0 < ∑ p,r p
  · have hpos : 0 < ∑ v : H,q v := by
      rw [hmass] at hr
      exact pos_of_mul_pos_right hr hk.le
    obtain ⟨hP,hN⟩ := exact_born_profile M hp e b hb hq r hr
    unfold flaggedContribution
    dsimp only
    rw [hP,hN]
    field_simp [hpos.ne',hH.ne']
    have hnz : (∑ v : H, fibreWeight T r v) ≠ 0 := hpos.ne'
    exact mul_div_cancel_left₀ _ hnz
  · have hzero : ∑ p,r p=0 := le_antisymm (le_of_not_gt hr) (Finset.sum_nonneg fun p _=>hn p)
    have hr0 (p : C×D) : r p=0 := by
      have hle := Finset.single_le_sum (s:=Finset.univ) (f:=r) (fun z _=>hn z) (Finset.mem_univ p)
      rw [hzero] at hle
      exact le_antisymm hle (hn p)
    have hq0 (v : H) : q v=0 := by unfold q fibreWeight; simp [hr0]
    have hP : rawFlagProb M r=0 := by rw [born_flag_uniform_prior,hzero,zero_div]
    unfold flaggedContribution
    dsimp only
    rw [hP,zero_mul]
    change 0 = _ * (∑ l : Dual K H, |∑ v : H, sign (l v)*q v|)
    simp [hq0]

end
end DAG.RibbonMaskTransport
end PartWeightedProfile

section PartProfileRange
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
noncomputable section
variable {A B C D X Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup X] [AddCommGroup Y] [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype C] [Fintype D] [Fintype (X →+ K)] [Fintype (B →+ K)]
  [Module K X] [FiniteDimensional K X] [Module K B] [FiniteDimensional K B]
  [Module K C] [Module K D] [Module K (BasisOut X Y)] [FiniteDimensional K (BasisOut X Y)]

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- For any finite alphabet, physical branch profiles and residual profiles
have exactly the same range after a single explicit spectator rescaling.
Includes empty outcomes and gives an inverse on the observable profile. -/
private theorem complete_flag_profile_range (M : PhaseBlocks A B C D) (hp : Function.Bijective M.P)
    (e : X×Y ≃+ A) (b : C→+X)
    (hb : ∀ c, shift M hp c=e (b c,0)) (hq : ∀ x d, M.Q (e (x,0)) d=0)
    [Fintype (residualImage M e b)] [Fintype ↥(residualPush M e b).ker]
    [Fintype (Dual K (residualImage M e b))]
    [Fintype ↥(evalResidual (residualImage M e b)).toAddMonoidHom.ker]
    {F : Type*} [Fintype F] (profile : F → ℝ×ℝ) :
    let H := residualImage M e b
    let k := (Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ)/(Fintype.card H:ℝ)
    (∃ r : F→C×D→ℝ, (∀ f p, 0 ≤ r f p ∧ r f p ≤ 1) ∧ (∀ p, ∑ f,r f p=1) ∧
       (∀ f, profile f = (rawFlagProb M (r f), flaggedContribution M (r f)))) ↔
    (∃ q : F→H→ℝ, (∀ f v, 0 ≤ q f v ∧ q f v ≤ 1) ∧ (∀ v, ∑ f,q f v=1) ∧
      (∀ f, profile f = ((∑ v,q f v)/(Fintype.card H:ℝ),
        k*(∑ l : Dual K H, |∑ v : H,sign (l v)*q f v|)))) := by
  let H := residualImage M e b
  let T : (C×D)→+H := residualPush M e b
  have ht : Function.Surjective T := residualPush_surj M e b
  have hP (r : C×D→ℝ) :
      rawFlagProb M r = (∑ v : H,fibreWeight T r v)/(Fintype.card H:ℝ) := by
    have hmass : (∑ p,r p) = (Fintype.card ↥T.ker:ℝ)*∑ a : H,fibreWeight T r a := by
      simpa using push_integrand (B:=H) T r (fun _ => 1)
    have hcard := sum_uniform_push (A:=C×D) (B:=H) T ht (fun _ => 1)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcard
    let _ : Nonempty ↥T.ker := ⟨0⟩
    have hk : (0:ℝ) < Fintype.card ↥T.ker := by positivity
    have hH : (0:ℝ) < Fintype.card H := by positivity
    rw [born_flag_uniform_prior,hmass,hcard]
    field_simp [hk.ne',hH.ne']
  constructor
  · rintro ⟨r,h0,h1,hpr⟩
    obtain ⟨hq0,hq1⟩ := (uniform_record_simplex (R:=C×D) (H:=↥H) (F:=F) T ht).1 r h0 h1
    let q (f : F) (a : H) := fibreWeight T (r f) a
    refine ⟨q,?_,?_,?_⟩
    · exact hq0
    · exact hq1
    intro f
    rw [hpr f,hP,weighted_profile_every_branch M hp e b hb hq (r f) (fun p=>(h0 f p).1)]
  · rintro ⟨q,h0,h1,hpr⟩
    obtain ⟨r,hr0,hr1,hφ⟩ := (uniform_record_simplex (R:=C×D) (H:=↥H) (F:=F) T ht).2 q h0 h1
    refine ⟨r,hr0,hr1,?_⟩
    intro f
    rw [hpr f,hP,weighted_profile_every_branch M hp e b hb hq (r f) (fun p=>(hr0 f p).1)]
    let P (w : H→ℝ) : ℝ×ℝ :=
      ((∑ v,w v)/(Fintype.card H:ℝ),
      ((Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ)/(Fintype.card H:ℝ)) *
        (∑ l : Dual K H, |∑ v : H,sign (l v)*w v|))
    change P (q f) = P (fibreWeight T (r f))
    exact congrArg P (hφ f).symm

end
end DAG.RibbonMaskTransport
end PartProfileRange

section PartSignedRange
open scoped BigOperators ComplexOrder MatrixOrder Classical
open Module Matrix
namespace DAG.RibbonMaskTransport
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonStateActions (SignedMarkedChart)
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.SignedBouquetMomentReconstruction
open D5.S3.Combinatorics.PerfectMatchings.SignedBouquetBoundary (D)
noncomputable section

variable {A C X Y : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup X] [AddCommGroup Y]
  [Module K A] [Module K C] [Module K X] [Module K Y]
  [FiniteDimensional K A] [FiniteDimensional K X] [FiniteDimensional K Y]
  [Fintype A] [Fintype C] [Fintype X] [Fintype Y]

/-- Numeric branch profiles on the original trace norm, not a selected
set of encoders, exactly match the residual simplex at every alphabet size. -/
def sameMaskFullRange (M : PhaseBlocks A A C C) (e : X×Y ≃+ A) (b : C→+X) : Prop :=
  letI : Fintype (X →+ K) := homFinite X
  letI : Fintype (A →+ K) := homFinite A
  let H := residualImage M e b
  let T : (C×C) →+ H := residualPush M e b
  letI : Fintype (Dual K (BasisOut X Y)) := dualFinite _
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype (Dual K H) := dualFinite (↥H)
  letI : Fintype ↥T.ker := Fintype.ofFinite _
  letI : Fintype ↥(evalResidual H).toAddMonoidHom.ker := Fintype.ofFinite _
  ∀ (F : Type*) [Fintype F] (profile : F → ℝ×ℝ),
    let k := (Fintype.card ↥(evalResidual H).toAddMonoidHom.ker:ℝ)/(Fintype.card H:ℝ)
    (∃ r : F→C×C→ℝ, (∀ f p, 0 ≤ r f p ∧ r f p ≤ 1) ∧ (∀ p, ∑ f,r f p=1) ∧
        (∀ f, profile f = (rawFlagProb M (r f), flaggedContribution M (r f)))) ↔
    (∃ q : F→H→ℝ, (∀ f v, 0 ≤ q f v ∧ q f v ≤ 1) ∧ (∀ v, ∑ f,q f v=1) ∧
        (∀ f, profile f = ((∑ v,q f v)/(Fintype.card H:ℝ),
          k*(∑ l : Dual K H, |∑ v : H,sign (l v)*q f v|))))

theorem checked_mask_full_range (M : PhaseBlocks A A C C) (hp : Function.Bijective M.P)
    (e : X×Y ≃+ A) (b : C→+X)
    (hb : ∀ c, shift M hp c=e (b c,0)) (hq : ∀ x d, M.Q (e (x,0)) d=0) :
    sameMaskFullRange M e b := by
  let _ : Fintype (X →+ K) := homFinite X
  let _ : Fintype (A →+ K) := homFinite A
  let H := residualImage M e b
  let T : (C×C) →+ H := residualPush M e b
  let _ : Fintype (Dual K (BasisOut X Y)) := dualFinite _
  let _ : Fintype H := Fintype.ofFinite _
  let _ : Fintype (Dual K H) := dualFinite (↥H)
  let _ : Fintype ↥T.ker := Fintype.ofFinite _
  let _ : Fintype ↥(evalResidual H).toAddMonoidHom.ker := Fintype.ofFinite _
  unfold sameMaskFullRange
  dsimp only
  intro F instF profile
  exact complete_flag_profile_range M hp e b hb hq profile

theorem signed_mask_actual_profile_range
    {Z I : Type*} [Fintype I] [DecidableEq I]
    {G A alt : Z → Z} {support : I → Z → Prop}
    (W : SignedMarkedChart G A alt I support) (S : Finset I)
    (hp : Function.Bijective (mask (signedBilin W.ports.a W.ports.b W.twist) S).P)
    (hiso : ∀ r s, (mask (signedBilin W.ports.a W.ports.b W.twist) S).Q
      (shift _ hp r) s=0) :
    let M := mask (signedBilin W.ports.a W.ports.b W.twist) S
    let X := (shiftLin M hp).range
    ∃ (Y : Submodule K (Bits S)) (e : X×Y ≃+ Bits S) (b : Bits Sᶜ →+ X),
      Function.Surjective b ∧ (∀ r, shift M hp r=e (b r,0)) ∧
      (∀ x s, M.Q (e (x,0)) s=0) ∧ sameMaskProfile M e b ∧ sameMaskFullRange M e b := by
  let M := mask (signedBilin W.ports.a W.ports.b W.twist) S
  obtain ⟨Y,e,b,hs,hb,hq,hprof⟩ := signed_mask_computed_profile W.ports.a W.ports.b W.twist S hp hiso
  exact ⟨Y,e,b,hs,hb,hq,hprof,checked_mask_full_range M hp e b hb hq⟩

end
end DAG.RibbonMaskTransport
end PartSignedRange
