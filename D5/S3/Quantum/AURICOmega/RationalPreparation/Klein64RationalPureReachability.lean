/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/Klein64RationalPureReachability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational rank-one inputs to the Klein64 channel have a three-square reachability criterion. Preparations of rank at most two attain the full rational density-input image. -/

import D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
import D5.S3.Quantum.AURICOmega.RationalGramCospectral
import D5.S3.Quantum.Entanglement.Marginals.RationalQubitMixedEndpoint
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability

open scoped Quaternion Matrix
open Klein64TwoSheetPurity
open RationalGramCospectral (seven_not_three_rational_squares)
open D5.S3.Quantum.Entanglement.Marginals.RationalQubitMixedEndpoint (four_rational_squares)

namespace PureCoordinates

/-- The partial trace coordinates of the rational line spanned by two
quaternion rows. The denominator is the squared length of the eight-vector. -/
private def projects (v w : ℍ[ℚ]) (x z : ℚ) : Prop :=
  let d := Quaternion.normSq v + Quaternion.normSq w
  d ≠ 0 ∧ 2 * (w * star v).re = x*d ∧
    Quaternion.normSq v - Quaternion.normSq w = z*d

/-- The pure rational image consists precisely of the rational disk points
whose radial deficit is represented by the ternary sum of squares. -/
private theorem image_iff (x z : ℚ) : (∃ v w, projects v w x z) ↔
    ∃ i j k : ℚ, x^2 + z^2 + i^2 + j^2 + k^2 = 1 := by
  constructor
  · rintro ⟨v, w, hd, hx, hz⟩
    let d := Quaternion.normSq v + Quaternion.normSq w
    let p := w * star v
    have prod : p.re^2 + p.imI^2 + p.imJ^2 + p.imK^2 =
        Quaternion.normSq w * Quaternion.normSq v := by
      rw [← Quaternion.normSq_def', show p = w * star v from rfl, map_mul,
        Quaternion.normSq_star]
    have ex : x = 2*p.re/d := (eq_div_iff (show d ≠ 0 from hd)).mpr hx.symm
    have ez : z = (Quaternion.normSq v - Quaternion.normSq w)/d :=
      (eq_div_iff (show d ≠ 0 from hd)).mpr hz.symm
    refine ⟨2*p.imI/d, 2*p.imJ/d, 2*p.imK/d, ?_⟩
    rw [ex, ez]
    field_simp [show d ≠ 0 from hd]
    dsimp only [d]
    nlinarith only [prod]
  · rintro ⟨i,j,k,h⟩
    by_cases boundary : 1 + z = 0
    · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg i, sq_nonneg j, sq_nonneg k, sq_nonneg (z+1)]
      have hz : z = -1 := by linarith
      subst x
      subst z
      exact ⟨0,1,by norm_num [projects]⟩
    · let v : ℍ[ℚ] := ⟨1+z,0,0,0⟩
      let w : ℍ[ℚ] := ⟨x,i,j,k⟩
      have d : Quaternion.normSq v + Quaternion.normSq w = 2*(1+z) := by
        simp only [Quaternion.normSq_def',v,w]
        nlinarith only [h]
      refine ⟨v,w,?_⟩
      change _ ≠ 0 ∧ _ = _ ∧ _ = _
      rw [d]
      refine ⟨mul_ne_zero (by norm_num) boundary, ?_, ?_⟩
      · simp [v,w]
        ring
      · simp only [Quaternion.normSq_def',v,w]
        nlinarith only [h]

end PureCoordinates

namespace PureMatrix

private def coords (v : ℍ[ℚ]) : Axis → ℚ := ![v.re, v.imI, v.imJ, v.imK]

private def rows (v w : ℍ[ℚ]) (i : Index) : ℚ := if i.1 then coords w i.2 else coords v i.2

private def lengthSq (f : Index → ℚ) : ℚ := ∑ i, f i ^ 2

private def density (f : Index → ℚ) : State := (lengthSq f)⁻¹ • Matrix.vecMulVec f f

private theorem row_norm (v w : ℍ[ℚ]) :
    lengthSq (rows v w) = Quaternion.normSq v + Quaternion.normSq w := by
  simp [lengthSq, Fintype.sum_prod_type, Fin.sum_univ_four, rows, coords,
    Quaternion.normSq_def', add_comm]

private theorem row_surj (f : Index → ℚ) : ∃ v w : ℍ[ℚ], rows v w = f := by
  let q (s : Bool) : ℍ[ℚ] := ⟨f (s,0), f (s,1), f (s,2), f (s,3)⟩
  refine ⟨q false,q true,?_⟩
  funext ⟨s,i⟩
  cases s <;> fin_cases i <;> rfl

private theorem nonzero_norm (f : Index → ℚ) : lengthSq f ≠ 0 ↔ f ≠ 0 := by
  classical
  have nh : ∀ i, 0 ≤ f i ^ 2 := fun _ => sq_nonneg _
  have h : lengthSq f = 0 ↔ f = 0 := by
    rw [lengthSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nh i)]
    simp [funext_iff]
  exact not_congr h

private theorem valid_density (f : Index → ℚ) (hf : f ≠ 0) :
    (density f).PosSemidef ∧ (density f).trace = 1 := by
  have hd := (nonzero_norm f).mpr hf
  have hn : 0 ≤ lengthSq f := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  constructor
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact Matrix.IsHermitian.ext (fun i j => by simp [density, Matrix.vecMulVec_apply, mul_comm])
    · intro u
      simp only [density, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, star_trivial,
        dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm f u]
      exact mul_nonneg (inv_nonneg.mpr hn) (mul_self_nonneg _)
  · rw [density, Matrix.trace_smul]
    change (lengthSq f)⁻¹ * (∑ i, f i * f i) = 1
    simp only [← sq]
    exact inv_mul_cancel₀ hd

private def carries (M : State) (x z : ℚ) : Prop :=
  2 * sheetTrace M false true = x ∧
    sheetTrace M false false - sheetTrace M true true = z

private theorem matrix_projects (v w : ℍ[ℚ]) (x z : ℚ) :
    PureCoordinates.projects v w x z ↔
      rows v w ≠ 0 ∧ carries (density (rows v w)) x z := by
  let f := rows v w
  let d := Quaternion.normSq v + Quaternion.normSq w
  have h (a b : Bool) : sheetTrace (density f) a b =
      (lengthSq f)⁻¹ * ∑ i : Axis, f (a,i) * f (b,i) := by
    change (∑ i : Axis, (lengthSq f)⁻¹ * (f (a,i)*f (b,i))) = _
    rw [Finset.mul_sum]
  have sumFF : (∑ i : Axis, f (false,i) * f (false,i)) = Quaternion.normSq v := by
    simp [f,rows,coords,Fin.sum_univ_four,Quaternion.normSq_def', sq]
  have sumTT : (∑ i : Axis, f (true,i) * f (true,i)) = Quaternion.normSq w := by
    simp [f,rows,coords,Fin.sum_univ_four,Quaternion.normSq_def', sq]
  have sumFT : (∑ i : Axis, f (false,i) * f (true,i)) = (w*star v).re := by
    simp [f,rows,coords,Fin.sum_univ_four]
    ring
  change (d ≠ 0 ∧ _ ∧ _) ↔ f ≠ 0 ∧ carries _ _ _
  rw [← nonzero_norm f, carries, h, h, h, sumFF, sumTT, sumFT]
  change (d ≠ 0 ∧ _ ∧ _) ↔ lengthSq (rows v w) ≠ 0 ∧ _ ∧ _
  simp only [f, row_norm]
  change (d ≠ 0 ∧ _ ∧ _) ↔ d ≠ 0 ∧ 2*(d⁻¹ * (w*star v).re) = x ∧
    d⁻¹ * Quaternion.normSq v - d⁻¹ * Quaternion.normSq w = z
  apply and_congr_right
  intro hd
  constructor
  · rintro ⟨hx,hz⟩
    constructor <;> field_simp [hd] <;> linarith
  · rintro ⟨hx,hz⟩
    field_simp [hd] at hx hz
    exact ⟨by linarith,by linarith⟩

private theorem image_iff (x z : ℚ) :
    (∃ f : Index → ℚ, f ≠ 0 ∧ carries (density f) x z) ↔
      ∃ i j k : ℚ, x^2 + z^2 + i^2 + j^2 + k^2 = 1 := by
  rw [← PureCoordinates.image_iff]
  constructor
  · rintro ⟨f,hf,hc⟩
    obtain ⟨v,w,rfl⟩ := row_surj f
    exact ⟨v,w,(matrix_projects v w x z).mpr ⟨hf,hc⟩⟩
  · rintro ⟨v,w,h⟩
    exact ⟨rows v w,(matrix_projects v w x z).mp h⟩

private theorem pivot (M : State) (h : M.trace = 1) : ∃ k, M k k ≠ 0 := by
  by_contra! hn
  have hz : M.trace = 0 := by
    change (∑ i, M i i) = 0
    simp [hn]
  linarith

theorem rank_positive (M : State) (h : M.trace = 1) : 1 ≤ M.rank := by
  obtain ⟨k,hk⟩ := pivot M h
  let a : Fin 1 → Index := fun _ => k
  let S := M.submatrix a a
  have det : S.det ≠ 0 := by simpa [S,Matrix.det_fin_one,a] using hk
  have rc := Matrix.rank_of_det_ne_zero det
  have mono := M.rank_submatrix_le a a
  change S.rank ≤ _ at mono
  simpa [rc] using mono

private theorem minors (M : State) (hr : M.rank ≤ 1) (i j k : Index) :
    M i j * M k k = M i k * M k j := by
  let a : Fin 2 → Index := ![i,k]
  let b : Fin 2 → Index := ![j,k]
  let S := M.submatrix a b
  have hm := (M.rank_submatrix_le a b).trans hr
  change S.rank ≤ 1 at hm
  have z : S.det = 0 := by
    by_contra hn
    have h := Matrix.rank_of_det_ne_zero hn
    simp only [Fintype.card_fin] at h
    omega
  rw [Matrix.det_fin_two] at z
  exact sub_eq_zero.mp z

/-- Rank, positivity and unit trace characterize exactly the rational projective lines. -/
private theorem intrinsic_iff (M : State) :
    (M.PosSemidef ∧ M.trace = 1 ∧ M.rank = 1) ↔
      ∃ f : Index → ℚ, f ≠ 0 ∧ density f = M := by
  constructor
  · rintro ⟨hp,ht,hr⟩
    obtain ⟨k,hk⟩ := pivot M ht
    let f : Index → ℚ := fun i => M i k
    have hf : f ≠ 0 := by
      intro hz
      exact hk (congrFun hz k)
    have sym := Matrix.isHermitian_iff_isSymm.mp hp.isHermitian
    have mm (i j : Index) : M i j * M k k = f i * f j := by
      simpa [f, sym.apply j k] using minors M hr.le i j k
    have hn : lengthSq f = M k k := by
      calc
        lengthSq f = ∑ i, M i i * M k k := Finset.sum_congr rfl (fun i _ => by simpa [sq] using (mm i i).symm)
        _ = M.trace * M k k := (Finset.sum_mul ..).symm
        _ = M k k := by rw [ht,one_mul]
    refine ⟨f,hf,?_⟩
    ext i j
    change (lengthSq f)⁻¹ * (f i * f j) = M i j
    rw [hn, ← mm, mul_left_comm, inv_mul_cancel₀ hk, mul_one]
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨hp,ht⟩ := valid_density f hf
    refine ⟨hp,ht,le_antisymm ?_ (rank_positive _ ht)⟩
    have hn : lengthSq f ≠ 0 := by
      intro hz
      simp [density,hz] at ht
    rw [density, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hn))]
    exact Matrix.rank_vecMulVec_le f f

end PureMatrix

open PureMatrix

private theorem sheet_of_pure {f : Index → ℚ} (hf : f ≠ 0) {x z : ℚ} (hc : carries (density f) x z) :
    sheetTrace (density f) = sheet x z := by
  obtain ⟨psd, ht⟩ := valid_density f hf
  obtain ⟨x',z',hs⟩ := coordinates psd ht
  rcases hc with ⟨hx,hz⟩
  rw [hs] at hx hz
  simp [sheet] at hx hz
  have ex : x' = x := by linarith
  have ez : z' = z := by linarith
  simpa [ex,ez] using hs

/-- The sheet partial traces of normalized nonzero rational outer products
are exactly the two-by-two sheets with a three-square rational deficit. -/
theorem rational_pure_sheet_marginal (x z : ℚ) :
    (∃ f : Index → ℚ, f ≠ 0 ∧
      sheetTrace ((∑ i, f i ^ 2)⁻¹ • Matrix.vecMulVec f f) = sheet x z) ↔
      ∃ i j k : ℚ, 1 - x ^ 2 - z ^ 2 = i ^ 2 + j ^ 2 + k ^ 2 := by
  change (∃ f : Index → ℚ, f ≠ 0 ∧ sheetTrace (density f) = sheet x z) ↔ _
  constructor
  · rintro ⟨f, hf, h⟩
    have hc : carries (density f) x z := by
      rw [carries, h]
      constructor <;> simp [sheet] <;> ring
    obtain ⟨i, j, k, hs⟩ := (PureMatrix.image_iff x z).mp ⟨f, hf, hc⟩
    exact ⟨i, j, k, by linarith only [hs]⟩
  · rintro ⟨i, j, k, hs⟩
    obtain ⟨f, hf, hc⟩ := (PureMatrix.image_iff x z).mpr
      ⟨i, j, k, by linarith only [hs]⟩
    exact ⟨f, hf, sheet_of_pure hf hc⟩

/-- Actual outputs from an arbitrary nonzero rational projective input at every positive depth. -/
private theorem pure_reachability (r : ℚ) (k : ℕ) (N : State) :
    (∃ f : Index → ℚ, f ≠ 0 ∧ (step r)^[k+1] (density f) = N) ↔
      ∃ x z : ℚ, (∃ i j l : ℚ, x^2 + z^2 + i^2 + j^2 + l^2 = 1) ∧
        N = output (r^(k+1)*x) ((-1:ℚ)^(k+1)*z) := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    let x := 2 * sheetTrace (density f) false true
    let z := sheetTrace (density f) false false - sheetTrace (density f) true true
    have h : carries (density f) x z := ⟨rfl,rfl⟩
    exact ⟨x,z,(PureMatrix.image_iff x z).mp ⟨f,hf,h⟩, positive_iterate (sheet_of_pure hf h) r k⟩
  · rintro ⟨x,z,hs,rfl⟩
    obtain ⟨f,hf,h⟩ := (PureMatrix.image_iff x z).mpr hs
    exact ⟨f,hf,positive_iterate (sheet_of_pure hf h) r k⟩

/-- Intrinsic rank-one density operators at arbitrary positive iteration depth. -/
theorem rank_one_reachability (r : ℚ) (k : ℕ) (N : State) :
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank = 1 ∧ (step r)^[k+1] M = N) ↔
      ∃ x z : ℚ, (∃ i j l : ℚ, x^2 + z^2 + i^2 + j^2 + l^2 = 1) ∧
        N = output (r^(k+1)*x) ((-1:ℚ)^(k+1)*z) := by
  rw [← pure_reachability]
  constructor
  · rintro ⟨M,hp,ht,hr,hm⟩
    obtain ⟨f,hf,rfl⟩ := (PureMatrix.intrinsic_iff M).mp ⟨hp,ht,hr⟩
    exact ⟨f,hf,hm⟩
  · rintro ⟨f,hf,h⟩
    obtain ⟨hp,ht,hr⟩ := (PureMatrix.intrinsic_iff _).mpr ⟨f,hf,rfl⟩
    exact ⟨PureMatrix.density f,hp,ht,hr,h⟩

/-- At every positive depth and every nonzero retention, a fixed target
separates mixed rational density inputs from rational rank-one density inputs. -/
theorem strict_mixed_pure (r : ℚ) (hr : r ≠ 0) (k : ℕ) :
    let N := output (3*r^(k+1)/4) 0
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ (step r)^[k+1] M = N) ∧
    ¬ (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank = 1 ∧ (step r)^[k+1] M = N) := by
  dsimp only
  have hn : r^(k+1) ≠ 0 := pow_ne_zero _ hr
  constructor
  · exact (image_disk r k).mpr ⟨3/4, 0, by norm_num, by congr 1 <;> ring⟩
  · intro e
    obtain ⟨x,z,⟨i,j,l,hs⟩,h⟩ := (rank_one_reachability r k _).mp e
    have ec : (3*r^(k+1)/4, (0:ℚ)) = (r^(k+1)*x, (-1:ℚ)^(k+1)*z) := inject_output h
    have hx := congrArg Prod.fst ec
    have hz := congrArg Prod.snd ec
    dsimp at hx hz
    have hx' : x = 3/4 := by
      apply mul_left_cancel₀ hn
      rw [← hx]
      ring
    have hz' : z = 0 := (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (by norm_num))
    rw [hx',hz'] at hs
    apply seven_not_three_rational_squares (4*i) (4*j) (4*l)
    nlinarith only [hs]

/-- Complete dephasing preserves the full mixed-input segment even for
rational rank-one input preparations. The equality is an eight-matrix identity. -/
theorem zero_retention_segment (k : ℕ) (N : State) :
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank = 1 ∧ (step 0)^[k+1] M = N) ↔
    ∃ Z : ℚ, Z^2 ≤ 1 ∧ N = output 0 Z := by
  constructor
  · rintro ⟨M,hm,ht,_,hN⟩
    obtain ⟨X,Z,he,hseg⟩ := (two_sheet_reachability 0 k N).mp ⟨M,hm,ht,hN⟩
    simp only [↓reduceIte] at hseg
    exact ⟨Z,hseg.2,hseg.1 ▸ he⟩
  · rintro ⟨Z,h,rfl⟩
    let s : ℚ := (-1:ℚ)^(k+1)
    have hsq : s^2 = 1 := by
      dsimp only [s]
      rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
    let z := s*Z
    have hz : z^2 = Z^2 := by simp only [z, mul_pow, hsq, one_mul]
    obtain ⟨x,i,j,l,hfour⟩ :=
      four_rational_squares
        (1-Z^2) (by linarith)
    apply (rank_one_reachability 0 k _).mpr
    refine ⟨x,z,⟨i,j,l,?_⟩,?_⟩
    · rw [hz]
      linarith only [hfour]
    · have back : s*z = Z := by rw [show s*z=s^2*Z by dsimp [z]; ring, hsq, one_mul]
      change output 0 Z = output _ (s*z)
      simp [back]

private theorem rank_two_witness (x z : ℚ) (h : x^2 + z^2 ≤ 1) :
    ∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank ≤ 2 ∧ sheetTrace M = sheet x z := by
  obtain ⟨hp, ht, hs⟩ := sheetLift_correct x z h
  refine ⟨sheetLift x z, hp, ht, ?_, hs⟩
  unfold sheetLift
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
  exact ((sheet x z).rank_submatrix_le (Prod.fst : Index → Bool) Prod.fst).trans (by
    simpa using (sheet x z).rank_le_card_width)

/-- Every reachable target has a rational preparation of rank at most two. -/
theorem rank_at_most_two_suffices (r : ℚ) (k : ℕ) (N : State) :
    (∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ (step r)^[k+1] M = N) ↔
      ∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank ≤ 2 ∧ (step r)^[k+1] M = N := by
  constructor
  · intro h
    obtain ⟨x,z,hd,rfl⟩ := (image_disk r k).mp h
    obtain ⟨M,hp,ht,hr,hs⟩ := rank_two_witness x z hd
    exact ⟨M,hp,ht,hr,positive_iterate hs r k⟩
  · rintro ⟨M,hp,ht,_,hs⟩
    exact ⟨M,hp,ht,hs⟩

end D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
