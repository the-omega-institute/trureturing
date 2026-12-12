/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/Axes
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/Axes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational endpoint projectors yield three anticommuting axes and weighted trace moments. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational.SupportProjection
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

section

open Matrix
open scoped BigOperators

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev QSquare (ι : Type*) := Matrix ι ι ℚ

omit [Fintype ι] in
private theorem four_cancel {A : QSquare ι} (h : (4 : ℕ) • A = 0) : A = 0 := by
  have converted : (4 : ℚ) • A = 0 := by exact_mod_cast h
  exact (smul_eq_zero.mp converted).resolve_left (by norm_num)

private theorem four_axis_squares (P U V W : QSquare ι)
    (ppp : (U+V+W)^2 = P) (pmm : (U-V-W)^2 = P)
    (mpm : (-U+V-W)^2 = P) (mmp : (-U-V+W)^2 = P) :
    U*V + V*U = 0 ∧ U*W + W*U = 0 ∧ V*W + W*V = 0 ∧
      U^2 + V^2 + W^2 = P := by
  refine ⟨four_cancel ?_, four_cancel ?_, four_cancel ?_, ?_⟩
  · calc
      (4 : ℕ) • (U*V + V*U) = (U+V+W)^2 + (-U-V+W)^2 -
          ((U-V-W)^2 + (-U+V-W)^2) := by noncomm_ring
      _ = 0 := by rw [ppp,pmm,mpm,mmp,sub_self]
  · calc
      (4 : ℕ) • (U*W + W*U) = (U+V+W)^2 + (-U+V-W)^2 -
          ((U-V-W)^2 + (-U-V+W)^2) := by noncomm_ring
      _ = 0 := by rw [ppp,pmm,mpm,mmp,sub_self]
  · calc
      (4 : ℕ) • (V*W + W*V) = (U+V+W)^2 + (U-V-W)^2 -
          ((-U+V-W)^2 + (-U-V+W)^2) := by noncomm_ring
      _ = 0 := by rw [ppp,pmm,mpm,mmp,sub_self]
  · have sum : (4 : ℕ) • (U^2 + V^2 + W^2 - P) = 0 := by
      calc
        _ = (U+V+W)^2 + (U-V-W)^2 + (-U+V-W)^2 + (-U-V+W)^2 -
            (4 : ℕ) • P := by noncomm_ring
        _ = 0 := by rw [ppp,pmm,mpm,mmp]; abel
    exact sub_eq_zero.mp (four_cancel sum)

def tetraAxis (P : QSquare ι) (E : Fin 4 → QSquare ι) (i : Fin 4) : QSquare ι :=
  E 0 + E i - P

private theorem projection_sign_square (P A : QSquare ι)
    (pp : P^2 = P) (aa : A^2 = A) (pa : P*A = A) (ap : A*P = A) :
    (A+A-P)^2 = P := by
  rw [pow_two] at pp aa
  calc
    (A+A-P)^2 = A*A+A*A+A*A+A*A - (A*P+A*P+P*A+P*A) + P*P := by noncomm_ring
    _ = P := by rw [pp,aa,pa,ap]; abel

private theorem tetra_axes_rational (P : QSquare ι) (E : Fin 4 → QSquare ι)
    (pp : P^2 = P) (ee : ∀ i, (E i)^2 = E i)
    (pe : ∀ i, P*E i = E i) (ep : ∀ i, E i*P = E i)
    (balanced : ∑ i : Fin 4, E i = (2 : ℕ) • P) :
    let U := tetraAxis P E 1
    let V := tetraAxis P E 2
    let W := tetraAxis P E 3
    U*V + V*U = 0 ∧ U*W + W*U = 0 ∧ V*W + W*V = 0 ∧
      U^2 + V^2 + W^2 = P := by
  let U := tetraAxis P E 1
  let V := tetraAxis P E 2
  let W := tetraAxis P E 3
  have sum : E 0 + E 1 + E 2 + E 3 = P + P := by
    simpa only [Fin.sum_univ_four, two_nsmul, add_assoc] using balanced
  have sq (i : Fin 4) : (E i+E i-P)^2 = P :=
    projection_sign_square P (E i) pp (ee i) (pe i) (ep i)
  have h0 : U+V+W = E 0+E 0-P := by
    calc
      _ = (E 0+E 1+E 2+E 3) + E 0+E 0-(P+P+P) := by dsimp [U,V,W,tetraAxis]; abel
      _ = _ := by rw [sum]; abel
  have h1 : U-V-W = E 1+E 1-P := by
    calc
      _ = E 1+E 1+P-(E 0+E 1+E 2+E 3) := by dsimp [U,V,W,tetraAxis]; abel
      _ = _ := by rw [sum]; abel
  have h2 : -U+V-W = E 2+E 2-P := by
    calc
      _ = E 2+E 2+P-(E 0+E 1+E 2+E 3) := by dsimp [U,V,W,tetraAxis]; abel
      _ = _ := by rw [sum]; abel
  have h3 : -U-V+W = E 3+E 3-P := by
    calc
      _ = E 3+E 3+P-(E 0+E 1+E 2+E 3) := by dsimp [U,V,W,tetraAxis]; abel
      _ = _ := by rw [sum]; abel
  exact four_axis_squares P U V W (h0 ▸ sq 0) (h1 ▸ sq 1) (h2 ▸ sq 2) (h3 ▸ sq 3)

private theorem tetra_axis_weighted_moments (P T A B : QSquare ι)
    (pp : P^2 = P) (aa : A^2 = A) (bb : B^2 = B)
    (ap : A*P = A) (pa : P*A = A) (bp : B*P = B) (pb : P*B = B)
    (supported : T*P = T)
    (aMean : trace (T*A) = trace T / 2) (bMean : trace (T*B) = trace T / 2)
    (ab : trace (T*(A*B)) = trace T / 6) (ba : trace (T*(B*A)) = trace T / 6) :
    trace (T*(A+B-P)) = 0 ∧ trace (T*(A+B-P)^2) = trace T / 3 := by
  rw [pow_two] at pp aa bb
  have sq : (A+B-P)^2 = A*B+B*A-A-B+P := by
    calc
      _ = A*B+B*A+A*A+B*B - (A*P+P*A+B*P+P*B) + P*P := by noncomm_ring
      _ = _ := by rw [aa,bb,pp,ap,pa,bp,pb]; abel
  constructor
  · simp only [mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_add, supported, aMean, bMean]
    ring
  · rw [sq]
    simp only [mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_add, supported, aMean, bMean, ab, ba]
    ring

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix
open scoped BigOperators ComplexOrder
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [Fintype H] [DecidableEq H]

abbrev TetraJoint (H K : Type*) := Matrix (CellLabel × H) (CellLabel × H) K

def rationalParentSelector (a : CellLabel) : TetraJoint H ℚ :=
  diagonal fun i => if i.1 = a then 1 else 0

private noncomputable def complexify : TetraJoint H ℚ →+* TetraJoint H ℂ :=
  (Rat.castHom ℂ).mapMatrix

private theorem complexify_injective : Function.Injective (complexify (H := H)) := by
  intro A B h
  ext i j
  have eq := congrFun₂ h i j
  change ((A i j : ℚ) : ℂ) = (B i j : ℂ) at eq
  exact_mod_cast eq

private theorem complexify_selector (a : CellLabel) :
    complexify (rationalParentSelector (H := H) a) = parentSelector a := by
  ext i j
  by_cases eq : i = j
  · subst j
    by_cases selected : i.1 = a <;>
      simp [complexify, rationalParentSelector, parentSelector, selected]
  · simp [complexify, rationalParentSelector, parentSelector, Matrix.diagonal_apply_ne _ eq]

private theorem complexify_scale (t : ℚ) (Y : TetraJoint H ℚ) :
    complexify (t • Y) = (t : ℝ) • complexify Y := by
  ext i j
  change (((t * Y i j : ℚ) : ℂ)) = _
  rw [Matrix.smul_apply, Complex.real_smul, Rat.cast_mul, Complex.ofReal_ratCast]
  rfl

private theorem rational_unscaled_support_relations (Y : TetraJoint H ℚ)
    (positive : (complexify Y).PosSemidef)
    (read : densityReading (complexify Y) = parameterTable 0) :
    (∀ i : Fin 4, Y*(rationalParentSelector (i,false)+rationalParentSelector (i,true))*Y =
      (1/4 : ℚ) • (Y*Y)) ∧
    (∀ a : CellLabel, Commute (Y*rationalParentSelector a*Y) Y) ∧
    (∀ i : Fin 4, Y*rationalParentSelector (i,false)*Y*rationalParentSelector (i,true)*Y = 0) ∧
    (∑ i : Fin 4, Y*rationalParentSelector (i,false)*Y) = (1/2 : ℚ) • (Y*Y) := by
  let C := complexify Y
  obtain ⟨A, hA⟩ := factor_at_rank (H := Fin C.rank) C positive (by simp)
  let B := Aᴴ
  have hB : B*Bᴴ = C := by simpa only [B, Matrix.conjTranspose_conjTranspose] using hA
  have readB : densityReading (B*Bᴴ) = parameterTable 0 := by rw [hB]; exact read
  obtain ⟨pairs, commutes, orthogonal, plus⟩ :=
    tetra_unscaled_support_relations B readB
  simp only [hB] at pairs commutes orthogonal plus
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply complexify_injective
    simpa [map_mul, map_add, complexify_selector, complexify_scale, C] using pairs i
  · intro a
    show (Y*rationalParentSelector a*Y)*Y = Y*(Y*rationalParentSelector a*Y)
    apply complexify_injective
    simpa [map_mul, complexify_selector, C] using (commutes a).eq
  · intro i
    apply complexify_injective
    simpa [map_mul, map_zero, complexify_selector, C] using orthogonal i
  · apply complexify_injective
    simpa [map_sum, map_mul, complexify_selector, complexify_scale, C] using plus

private theorem rational_parent_pair_rank (i : Fin 4) :
    (rationalParentSelector (H := H) (i,false) + rationalParentSelector (i,true)).rank =
      2 * Fintype.card H := by
  classical
  let f : CellLabel × H → ℚ := fun x =>
    (if x.1 = (i,false) then 1 else 0) + (if x.1 = (i,true) then 1 else 0)
  unfold rationalParentSelector
  rw [Matrix.diagonal_add]
  change (diagonal f).rank = _
  rw [Matrix.rank_diagonal]
  have selected (a : CellLabel × H) : f a ≠ 0 ↔ a.1.1 = i := by
    rcases a with ⟨⟨j,b⟩,h⟩
    cases b <;> by_cases same : j = i <;> simp [f, same]
  let e : {a // f a ≠ 0} ≃ Bool × H :=
    { toFun := fun a => (a.val.1.2,a.val.2)
      invFun := fun a => ⟨((i,a.1),a.2), (selected _).2 rfl⟩
      left_inv := by
        rintro ⟨⟨⟨j,b⟩,h⟩, hf⟩
        have same : j = i := (selected ((j,b),h)).1 hf
        subst j
        rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]

private theorem rational_tetrahedral_rank (Y : TetraJoint H ℚ) (symm : Yᵀ = Y)
    (positive : (complexify Y).PosSemidef)
    (read : densityReading (complexify Y) = parameterTable 0) :
    Y.rank ≤ 2 * Fintype.card H := by
  obtain ⟨pair, _, _, _⟩ := rational_unscaled_support_relations Y positive read
  have rYY : (Y*Y).rank = Y.rank := by
    simpa only [symm] using Matrix.rank_transpose_mul_self Y
  have scaledRank : ((1/4 : ℚ) • (Y*Y)).rank = Y.rank := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1/4 : ℚ) ≠ 0)), rYY]
  rw [← scaledRank, ← pair 0]
  exact (Matrix.rank_mul_le_left _ _).trans <|
    (Matrix.rank_mul_le_right _ _).trans_eq (rational_parent_pair_rank (H := H) 0)

private theorem rational_tetrahedral_projectors_with_rank (Y : TetraJoint H ℚ) (symm : Yᵀ = Y)
    (positive : (complexify Y).PosSemidef)
    (read : densityReading (complexify Y) = parameterTable 0) :
    ∃ P : TetraJoint H ℚ, Pᵀ = P ∧ P^2 = P ∧
      P*Y = Y ∧ Y*P = Y ∧ P.rank = Y.rank ∧ P.rank ≤ 2 * Fintype.card H ∧
      let E := fun a : CellLabel => (4 : ℚ) • (P*rationalParentSelector a*P)
      (∀ a, (E a)ᵀ = E a ∧ (E a)^2 = E a ∧ Commute (E a) Y) ∧
      (∀ i : Fin 4, E (i,false) + E (i,true) = P) ∧
      (∑ i : Fin 4, E (i,false)) = (2 : ℚ) • P := by
  obtain ⟨P, hP, idem, hPY, hYP, rank⟩ := rational_support_projection Y symm
  obtain ⟨Q, hQY, hYQ⟩ := support_inverse Y P idem hPY hYP rank
  let C := complexify Y
  let Pc := complexify P
  let Qc := complexify Q
  obtain ⟨A, hA⟩ := factor_at_rank (H := Fin C.rank) C positive (by simp)
  let B := Aᴴ
  have hB : B*Bᴴ = C := by simpa only [B, Matrix.conjTranspose_conjTranspose] using hA
  have readB : densityReading (B*Bᴴ) = parameterTable 0 := by rw [hB]; exact read
  have hc (M : TetraJoint H ℚ) : (complexify M)ᴴ = complexify Mᵀ := by
    ext i j
    change star ((M j i : ℚ) : ℂ) = (M j i : ℂ)
    rw [← Complex.ofReal_ratCast]
    simp
  have compressed := compressed_tetrahedral_projectors B Pc Qc readB
    (by simpa [Pc, map_pow, pow_two] using congrArg complexify idem)
    (by change (complexify P)ᴴ = complexify P; rw [hc,hP])
    (by simpa [hB, C, Pc, map_mul] using congrArg complexify hPY)
    (by simpa [hB, C, Pc, map_mul] using congrArg complexify hYP)
    (by simpa [hB, C, Pc, Qc, map_mul] using congrArg complexify hQY)
    (by simpa [hB, C, Pc, Qc, map_mul] using congrArg complexify hYQ)
  rw [hB] at compressed
  obtain ⟨properties, complements, balance⟩ := compressed
  refine ⟨P,hP,idem,hPY,hYP, rank, rank.trans_le (rational_tetrahedral_rank Y symm positive read),
    ?_, ?_, ?_⟩
  · intro a
    let e : TetraJoint H ℚ := (4 : ℚ) • (P*rationalParentSelector a*P)
    have cast : complexify e = (4 : ℝ) • (Pc*parentSelector a*Pc) := by
      norm_num [e, Pc, complexify_scale, map_mul, complexify_selector]
    obtain ⟨herm, sq, commutes⟩ := properties a
    refine ⟨complexify_injective ?_, complexify_injective ?_, ?_⟩
    · rw [← hc, cast]
      exact herm.eq
    · rw [map_pow, cast]
      exact sq
    · show e*Y = Y*e
      apply complexify_injective
      rw [map_mul, map_mul, cast]
      exact commutes.eq
  · intro i
    apply complexify_injective
    simpa [complexify_scale, map_mul, map_add, complexify_selector, Pc] using complements i
  · apply complexify_injective
    simpa [complexify_scale, map_sum, map_mul, complexify_selector, Pc] using balance

private theorem complexify_trace (A : TetraJoint H ℚ) :
    (trace (complexify A)).re = ((trace A : ℚ) : ℝ) := by
  change (∑ i, ((A i i : ℚ) : ℂ)).re = ((∑ i, A i i : ℚ) : ℝ)
  simp

theorem rational_weighted_pairing (Y P : TetraJoint H ℚ)
    (positive : (complexify Y).PosSemidef)
    (read : densityReading (complexify Y) = parameterTable 0)
    (hPY : P*Y = Y) (hYP : Y*P = Y)
    (E : CellLabel → TetraJoint H ℚ)
    (compressed : ∀ a, E a = (4 : ℚ) • (P*rationalParentSelector a*P))
    (commutes : ∀ a, Commute (E a) Y) (a b : CellLabel) :
    ((trace (Y*Y*E a*E b) : ℚ) : ℝ) =
      16 * ((trace (Y*Y) : ℚ) : ℝ) * parameterTable 0 a b := by
  let YC := complexify Y
  let PC := complexify P
  let EC (a : CellLabel) := complexify (E a)
  obtain ⟨A, hA⟩ := factor_at_rank (H := Fin YC.rank) YC positive (by simp)
  let B := Aᴴ
  have hB : B*Bᴴ = YC := by simpa only [B, Matrix.conjTranspose_conjTranspose] using hA
  have readB : densityReading (B*Bᴴ) = parameterTable 0 := by rw [hB]; exact read
  have left : PC*(B*Bᴴ) = B*Bᴴ := by
    simpa [hB,YC,PC,map_mul] using congrArg complexify hPY
  have right : (B*Bᴴ)*PC = B*Bᴴ := by
    simpa [hB,YC,PC,map_mul] using congrArg complexify hYP
  have compressedC (c : CellLabel) : EC c = (4 : ℝ) • (PC*parentSelector c*PC) := by
    norm_num [EC,PC,compressed,complexify_scale,map_mul,complexify_selector]
  have commuteC (c : CellLabel) : Commute (EC c) (B*Bᴴ) := by
    show EC c*(B*Bᴴ) = (B*Bᴴ)*EC c
    simpa [EC,YC,hB,map_mul] using congrArg complexify (commutes c).eq
  have paired := tetra_weighted_pairing B PC readB left right EC compressedC commuteC a b
  dsimp only at paired
  rw [hB] at paired
  rw [← complexify_trace, ← complexify_trace]
  simpa only [map_mul, YC, EC] using paired


/-- The three signed axes act on the rational support and realize the endpoint's moments. -/
theorem rational_tetrahedral_axes_with_rank (Y : TetraJoint H ℚ) (symm : Yᵀ = Y)
    (positive : (complexify Y).PosSemidef)
    (read : densityReading (complexify Y) = parameterTable 0) :
    ∃ P : TetraJoint H ℚ, Pᵀ = P ∧ P^2 = P ∧ P*Y = Y ∧ Y*P = Y ∧
      P.rank = Y.rank ∧ P.rank ≤ 2 * Fintype.card H ∧
      let E (i : Fin 4) := (4 : ℚ) • (P*rationalParentSelector (i,false)*P)
      let U := tetraAxis P E 1
      let V := tetraAxis P E 2
      let W := tetraAxis P E 3
      (∀ a : CellLabel, let Pₐ := (4 : ℚ) • (P*rationalParentSelector a*P)
        Pₐᵀ = Pₐ ∧ Pₐ^2 = Pₐ ∧ Commute Pₐ Y) ∧
      (∀ i, (E i)^2 = E i) ∧
      (∀ i, P * tetraAxis P E i = tetraAxis P E i ∧ tetraAxis P E i * P = tetraAxis P E i ∧
        (tetraAxis P E i)ᵀ = tetraAxis P E i ∧ Commute (tetraAxis P E i) Y) ∧
      (U*V + V*U = 0 ∧ U*W + W*U = 0 ∧ V*W + W*V = 0 ∧ U^2+V^2+W^2 = P) ∧
      ∀ i, i ≠ 0 → trace (Y*Y*tetraAxis P E i) = 0 ∧
        trace (Y*Y*(tetraAxis P E i)^2) = trace (Y*Y) / 3 := by
  obtain ⟨P,hP,idem,hPY,hYP,hRank,rank,prop,comp,bal⟩ := rational_tetrahedral_projectors_with_rank Y symm positive read
  let F (a : CellLabel) := (4 : ℚ) • (P*rationalParentSelector a*P)
  let E (i : Fin 4) := F (i,false)
  have pp : P*P = P := by simpa only [pow_two] using idem
  have pe (i : Fin 4) : P*E i = E i := by
    simp only [E,F,Matrix.mul_smul,← Matrix.mul_assoc,pp]
  have ep (i : Fin 4) : E i*P = E i := by
    simp only [E,F,Matrix.smul_mul,Matrix.mul_assoc,pp]
  have ee (i : Fin 4) : (E i)^2 = E i := (prop (i,false)).2.1
  have yy : (Y*Y)*P = Y*Y := by rw [Matrix.mul_assoc,hYP]
  have balanced : ∑ i, E i = (2 : ℕ) • P := by
    rw [two_nsmul, ← two_smul ℚ]
    exact bal
  have paired (i j : Fin 4) : trace (Y*Y*(E i*E j)) =
      trace (Y*Y) / (if i = j then 2 else 6) := by
    have obs := rational_weighted_pairing Y P positive read hPY hYP F (fun _ => rfl)
      (fun a => (prop a).2.2) (i,false) (j,false)
    rw [Matrix.mul_assoc (Y*Y)] at obs
    by_cases same : i = j
    · subst j
      simp only [ite_true]
      apply Rat.cast_injective (α := ℝ)
      push_cast
      change ((trace (Y*Y*(F (i,false)*F (i,false))) : ℚ) : ℝ) = _
      rw [obs]
      norm_num [parameterTable] <;> ring
    · simp only [same, ite_false]
      apply Rat.cast_injective (α := ℝ)
      push_cast
      change ((trace (Y*Y*(F (i,false)*F (j,false))) : ℚ) : ℝ) = _
      rw [obs]
      norm_num [parameterTable, same] <;> ring
  have means (i : Fin 4) : trace (Y*Y*E i) = trace (Y*Y) / 2 := by
    have same := paired i i
    have product : E i * E i = E i := by simpa only [pow_two] using ee i
    simpa only [product, ite_true] using same
  refine ⟨P,hP,idem,hPY,hYP,hRank,rank,prop,ee,?_,tetra_axes_rational P E idem ee pe ep balanced,?_⟩
  · intro i
    have commuteP : Commute P Y := hPY.trans hYP.symm
    change P * tetraAxis P E i = tetraAxis P E i ∧ tetraAxis P E i * P = tetraAxis P E i ∧
      (tetraAxis P E i)ᵀ = tetraAxis P E i ∧ Commute (tetraAxis P E i) Y
    have herm (j : Fin 4) : (E j)ᵀ = E j := (prop (j,false)).1
    refine ⟨?_,?_,?_,?_⟩
    · simp only [tetraAxis, mul_sub, mul_add, pe, pp]
    · simp only [tetraAxis, sub_mul, add_mul, ep, pp]
    · simp only [tetraAxis, Matrix.transpose_sub, Matrix.transpose_add, hP, herm]
    · exact (((prop (0,false)).2.2.add_left (prop (i,false)).2.2).sub_left commuteP)
  · intro i nonzero
    have forward := paired 0 i
    have backward := paired i 0
    simp only [Ne.symm nonzero, nonzero, ite_false] at forward backward
    exact tetra_axis_weighted_moments P (Y*Y) (E 0) (E i) idem (ee 0) (ee i)
      (ep 0) (pe 0) (ep i) (pe i) yy (means 0) (means i) forward backward

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open scoped InnerProductSpace

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem orthogonal_from_signed_eigenvalues (A : H →ₗ[ℝ] H) (symm : A.IsSymmetric)
    {x y : H} {a b : ℝ} (hx : A x = a • x) (hy : A y = b • y) (hne : a ≠ b) :
    ⟪x,y⟫_ℝ = 0 := by
  have h := symm x y
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right] at h
  have t : (a-b)*⟪x,y⟫_ℝ = 0 := by rw [sub_mul,h,sub_self]
  exact (mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr hne)

private theorem commutes_apply {A B : H →ₗ[ℝ] H} (h : Commute A B) (v : H) :
    A (B v) = B (A v) := DFunLike.congr_fun h.eq v

private theorem anticommutes_apply {A B : H →ₗ[ℝ] H} (h : A*B + B*A = 0) (v : H) :
    A (B v) = -B (A v) := by
  exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h v)

def axisQuartet (B C : H →ₗ[ℝ] H) (v : H) : Fin 4 → H :=
  ![v, B v, C v, B (C v)]

/-- The joint eigenspace of three nonzero anticommuting axes contains four orthogonal vectors. -/
private theorem axis_quartet_independent (A B C : H →ₗ[ℝ] H) (v : H) (a b c : ℝ)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hC : C.IsSymmetric)
    (AB : A*B + B*A = 0) (AC : A*C + C*A = 0) (BC : B*C + C*B = 0)
    (eig : A v = a • v) (bSq : B (B v) = b • v) (cSq : C (C v) = c • v)
    (bs : Commute (B^2) C) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    LinearIndependent ℝ (axisQuartet B C v) := by
  have nonB : B v ≠ 0 := by
    intro zero
    exact hv ((smul_eq_zero.mp (by simpa [zero] using bSq.symm)).resolve_left hb)
  have nonC : C v ≠ 0 := by
    intro zero
    exact hv ((smul_eq_zero.mp (by simpa [zero] using cSq.symm)).resolve_left hc)
  have nonBC : B (C v) ≠ 0 := by
    intro zero
    have square := commutes_apply bs v
    change B (B (C v)) = C (B (B v)) at square
    rw [zero, map_zero, bSq, map_smul] at square
    exact nonC ((smul_eq_zero.mp square.symm).resolve_left hb)
  have eB : A (B v) = (-a) • B v := by
    rw [anticommutes_apply AB, eig, map_smul, neg_smul]
  have eC : A (C v) = (-a) • C v := by
    rw [anticommutes_apply AC, eig, map_smul, neg_smul]
  have eBC : A (B (C v)) = a • B (C v) := by
    rw [anticommutes_apply AB, eC, map_smul, neg_smul, neg_neg]
  have signs : a ≠ -a := by
    intro same
    apply ha
    linarith
  have zero01 := orthogonal_from_signed_eigenvalues A hA eig eB signs
  have zero02 := orthogonal_from_signed_eigenvalues A hA eig eC signs
  have zero13 := orthogonal_from_signed_eigenvalues A hA eB eBC signs.symm
  have zero23 := orthogonal_from_signed_eigenvalues A hA eC eBC signs.symm
  have zero03 : ⟪v,B (C v)⟫_ℝ = 0 := by
    have skew : ⟪v,B (C v)⟫_ℝ = -⟪v,B (C v)⟫_ℝ := calc
      ⟪v,B (C v)⟫_ℝ = ⟪B v,C v⟫_ℝ := (hB v (C v)).symm
      _ = ⟪C (B v),v⟫_ℝ := (hC (B v) v).symm
      _ = _ := by rw [← neg_eq_iff_eq_neg.mpr (anticommutes_apply BC v), inner_neg_left, real_inner_comm]
    linarith
  have zero12 : ⟪B v,C v⟫_ℝ = 0 := (hB _ _).trans zero03
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro i
    fin_cases i <;> simp [axisQuartet, hv, nonB, nonC, nonBC]
  · intro i j distinct
    have forward (i j : Fin 4) (h : i < j) : ⟪axisQuartet B C v i,axisQuartet B C v j⟫_ℝ = 0 := by
      fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at h
      all_goals
        first
        | exact zero01
        | exact zero02
        | exact zero03
        | exact zero12
        | exact zero13
        | exact zero23
    rcases lt_or_gt_of_ne distinct with h | h
    · exact forward i j h
    · rw [real_inner_comm]
      exact forward j i h

private theorem scalar_of_commutes_axis_quartet [FiniteDimensional ℝ H] (B C D : H →ₗ[ℝ] H)
    (v : H) (d : ℝ) (dim : Module.finrank ℝ H ≤ 4)
    (LI : LinearIndependent ℝ (axisQuartet B C v))
    (DB : Commute D B) (DC : Commute D C) (eig : D v = d • v) :
    D = d • (1 : H →ₗ[ℝ] H) := by
  have ge : 4 ≤ Module.finrank ℝ H := by simpa using LI.fintype_card_le_finrank
  have card : Fintype.card (Fin 4) = Module.finrank ℝ H := by simp [(le_antisymm dim ge).symm]
  let basis := basisOfLinearIndependentOfCardEqFinrank LI card
  apply basis.ext
  intro i
  have h : basis i = axisQuartet B C v i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank LI card) i
  rw [h]
  change D (axisQuartet B C v i) = d • axisQuartet B C v i
  have b (w : H) (e : D w = d • w) : D (B w) = d • B w := by
    rw [commutes_apply DB, e, map_smul]
  have c : D (C v) = d • C v := by rw [commutes_apply DC, eig, map_smul]
  fin_cases i
  · exact eig
  · exact b v eig
  · exact c
  · exact b (C v) c

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open scoped InnerProductSpace Function
open Module.End

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [FiniteDimensional ℝ H]

/-- A symmetric map preserving a nonzero subspace has an eigenvector in that subspace. -/
private theorem eigenvector_in_invariant (A : H →ₗ[ℝ] H) (hA : A.IsSymmetric)
    (S : Submodule ℝ H) (nonzero : S ≠ ⊥)
    (invariant : ∀ x ∈ S, A x ∈ S) :
    ∃ a : ℝ, ∃ v ∈ S, v ≠ 0 ∧ A v = a • v := by
  have inv : ∀ x : H, x ∈ S → A x ∈ S := invariant
  let R := A.restrict inv
  have symmetric : R.IsSymmetric := fun x y => hA (x : H) (y : H)
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr nonzero
  have positive : 0 < Module.finrank ℝ S := Module.finrank_pos
  let i : Fin (Module.finrank ℝ S) := ⟨0,positive⟩
  let v := symmetric.eigenvectorBasis rfl i
  let a := symmetric.eigenvalues rfl i
  obtain ⟨eig,ne⟩ := symmetric.hasEigenvector_eigenvectorBasis rfl i
  refine ⟨a,(v : H),v.property,?_,?_⟩
  · intro impossible
    exact ne (Subtype.ext impossible)
  · exact congrArg Subtype.val (mem_eigenspace_iff.mp eig)

/-- A map commuting with each member of a family preserves each joint eigenspace. -/
theorem joint_eigenspace_invariant {ι : Type*} (T : ι → H →ₗ[ℝ] H) (μ : ι → ℝ)
    (A : H →ₗ[ℝ] H) (commutes : ∀ i, Commute A (T i)) :
    ∀ x ∈ ⨅ i, eigenspace (T i) (μ i), A x ∈ ⨅ i, eigenspace (T i) (μ i) := by
  intro x hx
  rw [Submodule.mem_iInf] at hx ⊢
  intro i
  rw [mem_eigenspace_iff]
  have eigen := mem_eigenspace_iff.mp (hx i)
  have c : A (T i x) = T i (A x) := DFunLike.congr_fun (commutes i).eq x
  rw [← c,eigen,map_smul]

omit [FiniteDimensional ℝ H] in
theorem anticommute_square_commutes (A B : H →ₗ[ℝ] H) (h : A*B + B*A = 0) :
    Commute (A^2) B := by
  have e : A*B = -(B*A) := eq_neg_of_add_eq_zero_left h
  show A^2 * B = B * A^2
  calc
    A^2 * B = A*(A*B) := by noncomm_ring
    _ = A*(-(B*A)) := congrArg (fun X => A*X) e
    _ = -(A*B)*A := by noncomm_ring
    _ = -(-(B*A))*A := congrArg (fun X => -X*A) e
    _ = B*A^2 := by noncomm_ring

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open scoped InnerProductSpace
open Module.End

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [FiniteDimensional ℝ H]

/-- If all three axes are active on a common square eigenspace, that block occupies
the whole four-dimensional support. Any commuting map scalar on the block
is then scalar on the entire support. -/
theorem full_axis_block_forces_scalars (A B C D : H →ₗ[ℝ] H)
    (S : Submodule ℝ H) (a b c d : ℝ) (dim : Module.finrank ℝ H ≤ 4)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hC : C.IsSymmetric)
    (AB : A*B + B*A = 0) (AC : A*C + C*A = 0) (BC : B*C + C*B = 0)
    (DB : Commute D B) (DC : Commute D C)
    (support : S ≠ ⊥) (stable : ∀ x ∈ S, A x ∈ S)
    (σ : ∀ x ∈ S, A (A x) = a • x ∧ B (B x) = b • x ∧ C (C x) = c • x ∧ D x = d • x)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Module.finrank ℝ H = 4 ∧
      A^2 = a • (1 : H →ₗ[ℝ] H) ∧ B^2 = b • (1 : H →ₗ[ℝ] H) ∧
      C^2 = c • (1 : H →ₗ[ℝ] H) ∧ D = d • (1 : H →ₗ[ℝ] H) := by
  obtain ⟨eigenvalue,v,vs,hv,eig⟩ := eigenvector_in_invariant A hA S support stable
  obtain ⟨sa,sb,sc,sd⟩ := σ v vs
  have hEigenvalue : eigenvalue ≠ 0 := by
    intro zero
    rw [zero, zero_smul] at eig
    rw [eig,map_zero] at sa
    exact hv ((smul_eq_zero.mp sa.symm).resolve_left ha)
  have A2B := anticommute_square_commutes A B AB
  have A2C := anticommute_square_commutes A C AC
  have B2C := anticommute_square_commutes B C BC
  have CB : C*B+B*C = 0 := by rw [add_comm,BC]
  have C2B := anticommute_square_commutes C B CB
  have independent := axis_quartet_independent A B C v eigenvalue b c hA hB hC AB AC BC
    eig sb sc B2C hv hEigenvalue hb hc
  have atLeast : 4 ≤ Module.finrank ℝ H := by simpa using independent.fintype_card_le_finrank
  exact ⟨le_antisymm dim atLeast, scalar_of_commutes_axis_quartet B C (A^2) v a dim independent A2B A2C sa,
    scalar_of_commutes_axis_quartet B C (B^2) v b dim independent (Commute.pow_left rfl 2) B2C sb,
    scalar_of_commutes_axis_quartet B C (C^2) v c dim independent C2B (Commute.pow_left rfl 2) sc,
    scalar_of_commutes_axis_quartet B C D v d dim independent DB DC sd⟩

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end

section

open Matrix

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem idempotent_trace_eq_rank {K : Type*} [Field K]
    (P : Matrix ι ι K) (idem : P * P = P) : trace P = (P.rank : K) := by
  let b := Pi.basisFun K ι
  let A := Matrix.toLin b b P
  have idemA : A.comp A = A := by
    change (Matrix.toLin b b P).comp (Matrix.toLin b b P) = Matrix.toLin b b P
    rw [← Matrix.toLin_mul b b b, idem]
  have proj : LinearMap.IsProj (LinearMap.range A) A := by
    constructor
    · intro x
      exact ⟨x,rfl⟩
    · rintro x ⟨y,rfl⟩
      exact DFunLike.congr_fun idemA y
  have ht := LinearMap.IsProj.trace proj
  rw [LinearMap.trace_eq_matrix_trace K b] at ht
  have left : LinearMap.toMatrix b b A = P := (LinearMap.toMatrix b b).apply_symm_apply P
  rw [left] at ht
  rw [Matrix.rank_eq_finrank_range_toLin P b b]
  exact ht

noncomputable def realMatrix : Matrix ι ι ℚ →+* Matrix ι ι ℝ :=
  (Rat.castHom ℝ).mapMatrix

theorem real_idempotent_rank (P : Matrix ι ι ℚ) (idem : P * P = P) :
    (realMatrix P).rank = P.rank := by
  have realIdem : realMatrix P * realMatrix P = realMatrix P := by
    rw [← map_mul,idem]
  have equality : trace (realMatrix P) = ((trace P : ℚ) : ℝ) := by
    change (∑ i, (P i i : ℝ)) = ((∑ i, P i i : ℚ) : ℝ)
    push_cast
    rfl
  rw [idempotent_trace_eq_rank P idem, idempotent_trace_eq_rank _ realIdem] at equality
  exact_mod_cast equality

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

end
