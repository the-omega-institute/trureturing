/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/AttainableSets
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/AttainableSets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Physical readout sets are compact polynomial factor images and are semialgebraic at fixed child size. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.DensityReading
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Algebra.MvPolynomial.Eval
import D5.S3.Geometry.AlgebraicBoundary.TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import D5.S3.Geometry.AlgebraicBoundary.TauCeti.Geometry.RealAlgebraic.CAD.Existence

open Matrix Set
open scoped BigOperators ComplexOrder ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

variable {I H : Type*} [Fintype I] [Fintype H]

noncomputable def factorReading (B : Matrix (I × H) (I × H) ℂ) (i j : I) : ℝ :=
  frobeniusSquare (block (B*Bᴴ) i j)

def unitFactors (I H : Type*) [Fintype I] [Fintype H] :
    Set (Matrix (I × H) (I × H) ℂ) :=
  {B | frobeniusSquare (B*Bᴴ) = 1}

private theorem factor_image_eq :
    factorReading (I := I) (H := H) '' unitFactors I H =
      {p | DensityAttainable (H := H) p} := by
  ext p
  constructor
  · rintro ⟨B, energy, rfl⟩
    have sum := total_gram_trace B
    change frobeniusSquare (B*Bᴴ) = 1 at energy
    have total : ∑ i, ∑ j, factorReading B i j = 1 := by
      simp only [factorReading, squared_blocks_total, energy]
    exact gram_to_density total (gramFactor B) (gramFactor_positive B) (gramFactor_rank B)
      (fun i j => (block_gram_trace B i j).symm)
  · intro hp
    obtain ⟨G,positive,rank_bound,reads⟩ := density_to_gram hp
    choose F hF using fun i => factor_at_rank (H := H) (G i) (positive i) (rank_bound i)
    let B : Matrix (I × H) (I × H) ℂ := fun v k => F v.1 v.2 k
    have g_eq (i : I) : gramFactor B i = G i := hF i
    have read : factorReading B = p := by
      funext i j
      rw [factorReading, block_gram_trace, g_eq i, g_eq j, reads]
    have total := density_reading_total hp
    refine ⟨B, ?_, read⟩
    change frobeniusSquare (B*Bᴴ) = 1
    rw [← squared_blocks_total]
    change (∑ i, ∑ j, factorReading B i j) = 1
    rw [read]
    exact total

private theorem factor_norm_bound (B : Matrix (I × H) (I × H) ℂ) (h : B ∈ unitFactors I H)
    (a k : I × H) : ‖B a k‖ ≤ 1 := by
  let Y := B*Bᴴ
  have sum := Finset.single_le_sum (s := Finset.univ)
    (f := fun a => ∑ b, Complex.normSq (Y a b))
    (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
  have d := Finset.single_le_sum (s := Finset.univ)
    (f := fun b => Complex.normSq (Y a b)) (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
  have hi : Complex.normSq (Y a a) ≤ 1 := (d.trans sum).trans_eq h
  have diag : (Y a a).re = ∑ x, Complex.normSq (B a x) := by
    change (∑ x, B a x * star (B a x)).re = _
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    change (B a x * conj (B a x)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re]
  have coord : Complex.normSq (B a k) ≤ (Y a a).re := by
    rw [diag]
    apply Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _)
    exact Finset.mem_univ _
  have normalized : (Y a a).re ≤ 1 := by
    change (Y a a).re * (Y a a).re + (Y a a).im * (Y a a).im ≤ 1 at hi
    nlinarith [sq_nonneg ((Y a a).re - 1), sq_nonneg (Y a a).im]
  have combined := coord.trans normalized
  rw [← Complex.sq_norm] at combined
  nlinarith [norm_nonneg (B a k), sq_nonneg (‖B a k‖-1)]

private theorem continuous_frobenius {A C : Type*} [Fintype A] [Fintype C] :
    Continuous (frobeniusSquare (A := A) (C := C)) := by
  unfold frobeniusSquare
  fun_prop

private theorem continuous_gram :
    Continuous (fun B : Matrix (I × H) (I × H) ℂ => B*Bᴴ) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  fun_prop

private theorem unit_factors_compact : IsCompact (unitFactors I H) := by
  let box : Set (Matrix (I × H) (I × H) ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall 0 1
  have compactBox : IsCompact box := by
    apply isCompact_univ_pi
    intro _
    apply isCompact_univ_pi
    intro _
    exact isCompact_closedBall _ _
  apply compactBox.of_isClosed_subset
  · exact isClosed_eq (continuous_frobenius.comp continuous_gram) continuous_const
  · intro B h a _ b _
    simpa only [Metric.mem_closedBall, dist_zero_right] using factor_norm_bound B h a b

theorem attainable_compact : IsCompact {p | DensityAttainable (H := H) (I := I) p} := by
  rw [← factor_image_eq]
  apply unit_factors_compact.image
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold factorReading
  apply continuous_frobenius.comp
  have hBlock : Continuous (fun Y : Matrix (I × H) (I × H) ℂ => block Y i j) := by
    unfold block Matrix.submatrix
    fun_prop
  exact hBlock.comp continuous_gram

end D5.S3.Quantum.AURICOmega.RetainedChildReadout

open Matrix MvPolynomial
open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

variable {I H : Type*} [Fintype I] [Fintype H]

abbrev FactorCoord (I H : Type*) := (I × H) × (I × H) × Bool
abbrev TableCoord (I : Type*) := I × I
abbrev AllCoord (I H : Type*) := FactorCoord I H ⊕ TableCoord I

private noncomputable def coordinate (row col : I × H) (imag : Bool) :
    MvPolynomial (AllCoord I H) ℝ := X (.inl (row,col,imag))

noncomputable def loadFactor (x : AllCoord I H → ℝ) : Matrix (I × H) (I × H) ℂ :=
  fun a b => ⟨x (.inl (a,b,false)),x (.inl (a,b,true))⟩

noncomputable def loadTable (x : AllCoord I H → ℝ) (i j : I) : ℝ := x (.inr (i,j))

private noncomputable def entryReal (a b : I × H) : MvPolynomial (AllCoord I H) ℝ :=
  ∑ k, (coordinate a k false * coordinate b k false +
    coordinate a k true * coordinate b k true)

private noncomputable def entryImag (a b : I × H) : MvPolynomial (AllCoord I H) ℝ :=
  ∑ k, (coordinate a k true * coordinate b k false -
    coordinate a k false * coordinate b k true)

private theorem evaluate_real (x : AllCoord I H → ℝ) (a b : I × H) :
    eval x (entryReal a b) = ((loadFactor x * (loadFactor x)ᴴ) a b).re := by
  unfold entryReal coordinate
  simp only [map_sum, map_add, map_mul, eval_X, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, mul_neg, sub_neg_eq_add]
  rfl

private theorem evaluate_imag (x : AllCoord I H → ℝ) (a b : I × H) :
    eval x (entryImag a b) = ((loadFactor x * (loadFactor x)ᴴ) a b).im := by
  unfold entryImag coordinate
  simp only [map_sum, map_sub, map_mul, eval_X, Matrix.mul_apply, conjTranspose_apply,
    Complex.im_sum, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    mul_neg, add_comm, ← sub_eq_add_neg]
  rfl

private noncomputable def entrySquare (a b : I × H) : MvPolynomial (AllCoord I H) ℝ :=
  entryReal a b ^ 2 + entryImag a b ^ 2

private theorem evaluate_square (x : AllCoord I H → ℝ) (a b : I × H) :
    eval x (entrySquare a b) = Complex.normSq ((loadFactor x * (loadFactor x)ᴴ) a b) := by
  unfold entrySquare
  rw [map_add, map_pow, map_pow, evaluate_real, evaluate_imag, Complex.normSq_apply]
  ring

noncomputable def energyPolynomial : MvPolynomial (AllCoord I H) ℝ :=
  ∑ a : I × H, ∑ b : I × H, entrySquare a b

noncomputable def readingPolynomial (i j : I) : MvPolynomial (AllCoord I H) ℝ :=
  ∑ a : H, ∑ b : H, entrySquare (i,a) (j,b)

private theorem evaluate_energy (x : AllCoord I H → ℝ) :
    eval x energyPolynomial = frobeniusSquare (loadFactor x * (loadFactor x)ᴴ) := by
  simp only [energyPolynomial, map_sum, evaluate_square, frobeniusSquare]

private theorem evaluate_reading (x : AllCoord I H → ℝ) (i j : I) :
    eval x (readingPolynomial (H := H) i j) = factorReading (loadFactor x) i j := by
  simp only [readingPolynomial, map_sum, evaluate_square, factorReading, frobeniusSquare,
    block, submatrix_apply]

/-- The graph of the normalized physical table uses one polynomial equation
for the energy and one for every table entry. -/
private theorem graph_of_factor_polynomials (x : AllCoord I H → ℝ) :
    (eval x energyPolynomial = 1 ∧
      ∀ ij : I × I, eval x (readingPolynomial (H := H) ij.1 ij.2) = x (.inr ij)) ↔
    loadFactor x ∈ unitFactors I H ∧ factorReading (loadFactor x) = loadTable x := by
  rw [evaluate_energy]
  simp_rw [evaluate_reading]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,funext fun i => funext fun j => b (i,j)⟩
  · rintro ⟨a,b⟩
    exact ⟨a,fun ij => congrFun (congrFun b ij.1) ij.2⟩

end D5.S3.Quantum.AURICOmega.RetainedChildReadout

open Matrix MvPolynomial Set TauCeti

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

variable {I H : Type*} [Fintype I] [Fintype H]

private def polynomialGraph (I H : Type*) [Fintype I] [Fintype H] :
    Set (AllCoord I H → ℝ) :=
  {x | eval x energyPolynomial = 1 ∧ ∀ ij : I × I,
    eval x (readingPolynomial (H := H) ij.1 ij.2) = x (.inr ij)}

private theorem graph_semialgebraic : IsSemialgebraic (polynomialGraph I H) := by
  have energy : IsSemialgebraic {x : AllCoord I H → ℝ | eval x energyPolynomial = 1} := by
    simpa using isSemialgebraic_eval_eq (energyPolynomial (I := I) (H := H))
      (1 : MvPolynomial (AllCoord I H) ℝ)
  have readings : IsSemialgebraic (⋂ ij : I × I,
      {x : AllCoord I H → ℝ | eval x (readingPolynomial (H := H) ij.1 ij.2) = x (.inr ij)}) := by
    apply IsSemialgebraic.iInter
    intro ij
    simpa using isSemialgebraic_eval_eq (readingPolynomial (H := H) ij.1 ij.2)
      (X (.inr ij))
  convert energy.inter readings using 1
  ext x
  simp [polynomialGraph]

/-- Keeping just the output coordinates of the polynomial graph is the
semialgebraic set of attainable physical tables. -/
theorem attainable_semialgebraic :
    IsSemialgebraic {p : (I × I) → ℝ | DensityAttainable (H := H) (fun i j => p (i,j))} := by
  have projected := (graph_semialgebraic (I := I) (H := H)).image_comp_inr
  suffices eq :
      ((fun x : AllCoord I H → ℝ => x ∘ Sum.inr) '' polynomialGraph I H) =
        {p : (I × I) → ℝ | DensityAttainable (H := H) (fun i j => p (i,j))} by
    rwa [← eq]
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨unit,reading⟩ := (graph_of_factor_polynomials x).1 hx
    have member : loadTable x ∈ factorReading '' unitFactors I H :=
      ⟨loadFactor x, unit, reading⟩
    rw [factor_image_eq] at member
    exact member
  · intro hp
    change DensityAttainable (H := H) (fun i j => p (i,j)) at hp
    have h : (fun i j => p (i,j)) ∈ factorReading '' unitFactors I H := by
      rwa [factor_image_eq]
    obtain ⟨B,unit,reading⟩ := h
    let x : AllCoord I H → ℝ := Sum.elim
      (fun z => if z.2.2 then (B z.1 z.2.1).im else (B z.1 z.2.1).re) p
    have xb : loadFactor x = B := by
      ext i j
      simp [x, loadFactor]
    have xp : loadTable x = fun i j => p (i,j) := rfl
    refine ⟨x, (graph_of_factor_polynomials x).2 ?_,rfl⟩
    rw [xb,xp]
    exact ⟨unit,reading⟩

end D5.S3.Quantum.AURICOmega.RetainedChildReadout
