/- GID: D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTSharp
   generality: I
   mirror-B: D5/B/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTSharp
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp realignment bound and continuous attainment for Pauli-diagonal PPT states. -/

import D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTTomography
import D5.S3.Quantum.Entanglement.Witness.RealignmentSchurBound
import D5.S3.Quantum.Entanglement.PermutationCriteria.BellBlocks
import D5.S3.Quantum.Schatten.MatrixSimilarity
import D5.S3.Quantum.ProcessReconstruction.EdgeRecordQueryChannels

/-!
# The sharp CCNR bound for two-qubit Pauli-diagonal PPT probes

This treats the restricted Bell Pauli-diagonal class for the PPT question in
Singh, arXiv:2605.19182v3, Section VI, final paragraph. The Bell and transpose
tests use the lattice coordinates of Müller-Hermes, arXiv:2006.14543v1,
Definition 4.1. The bound uses six-sign averaging.

The coefficients `t` are expectations of the unnormalized paired Pauli
observables. The density expansion divides by 16. Realignment in local
Hilbert–Schmidt orthonormal bases has signed diagonal entries `t / 4`.
-/

noncomputable section

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open D5.S3.Quantum.Dynamics.KickedIsingNegativityRefutation (partialTranspose)
open D5.S3.Quantum.Entanglement.Witness.RealignmentSchurBound
  (realign singularVector singularVector_eq_sqrt_rowGram)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)
open D5.S3.Quantum.Entanglement.PermutationCriteria.NormInvariance (traceNorm_two_isometries)
open private latticeProjector_paired latticeProjector_psd latticeProjector_trace
  pt_diagonalProbe transposeSign two_qubit_orth twoQubitPauli_involution
  expectation_smul
  from D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTTomography
open private traceNorm_real_diagonal
  from D5.S3.Quantum.ProcessReconstruction.EdgeRecordQueryChannels

namespace D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTTomography

/-- For a symmetric zero-diagonal array, each unoriented edge is counted once. -/
private def edgeTotal (f : Fin 6 → Fin 6 → ℝ) : ℝ := (∑ i, ∑ j, f i j) / 2

/-- The Bell positivity and partial-transpose tests in six vertex coordinates. -/
private def SixSignTests (c : Fin 6 → Fin 6 → ℝ) : Prop :=
  ∀ z : Fin 6 → ℝ, (∀ i, z i * z i = 1) →
    0 ≤ 1 + (∏ i, z i) * edgeTotal (fun i j => c i j * z i * z j)

private theorem edgeTotal_expand (f : Fin 6 → Fin 6 → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    edgeTotal f =
      f 0 1 + (f 0 2 + f 0 3 + f 0 4 + f 0 5) +
        (f 1 2 + f 1 3 + f 1 4 + f 1 5) +
        (f 2 3 + f 2 4 + f 2 5 + f 4 5 + f 3 5 + f 3 4) := by
  simp only [edgeTotal, Fin.sum_univ_six, hd,
    hs 1 0, hs 2 0, hs 2 1, hs 3 0, hs 3 1, hs 3 2,
    hs 4 0, hs 4 1, hs 4 2, hs 4 3, hs 5 0, hs 5 1, hs 5 2, hs 5 3, hs 5 4]
  ring

private theorem sign_mul {a b : ℝ} (ha : a * a = 1) (hb : b * b = 1) :
    (a * b) * (a * b) = 1 := by
  calc
    _ = (a * a) * (b * b) := by ring
    _ = 1 := by rw [ha, hb, one_mul]

private theorem abs_sign {a : ℝ} (ha : a * a = 1) : |a| = 1 := by
  rcases mul_self_eq_one_iff.mp ha with rfl | rfl <;> norm_num

private def aligningSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem aligningSign_sq (x : ℝ) : aligningSign x * aligningSign x = 1 := by
  unfold aligningSign
  split <;> norm_num

private theorem mul_aligningSign (x : ℝ) : x * aligningSign x = |x| := by
  unfold aligningSign
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

private theorem sum_abs_le_abs_add_add_abs_sub (a b : ℝ) :
    |a| + |b| ≤ |a + b| + |a - b| := by
  have h₁ := abs_add_le (a + b) (a - b)
  have h₂ := abs_sub (a + b) (a - b)
  have htwo : |(2 : ℝ)| = 2 := by norm_num
  rw [show a + b + (a - b) = 2 * a by ring, abs_mul, htwo] at h₁
  rw [show a + b - (a - b) = 2 * b by ring, abs_mul, htwo] at h₂
  linarith only [h₁, h₂]

private theorem fixed_edge_bound (c : Fin 6 → Fin 6 → ℝ)
    (hs : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0) (ht : SixSignTests c) :
    edgeTotal (fun i j => |c i j|) ≤ 4 + 3 * |c 0 1| := by
  let r := c 0 1
  let A := fun x y z w : ℝ => c 0 2 * x + c 0 3 * y + c 0 4 * z + c 0 5 * w
  let B := fun x y z w : ℝ => c 1 2 * x + c 1 3 * y + c 1 4 * z + c 1 5 * w
  let C := fun x y z w : ℝ =>
    c 2 3 * x * y + c 2 4 * x * z + c 2 5 * x * w +
      c 4 5 * z * w + c 3 5 * y * w + c 3 4 * y * z
  have average (x y z w : ℝ) (hx : x * x = 1) (hy : y * y = 1)
      (hz : z * z = 1) (hw : w * w = 1) :
      |A x y z w| ≤ 1 + (x * y * z * w) * r ∧
      |B x y z w| ≤ 1 + (x * y * z * w) * r ∧
      |C x y z w| ≤ 1 + (x * y * z * w) * r := by
    let p := x * y * z * w
    have hp : p * p = 1 := sign_mul (sign_mul (sign_mul hx hy) hz) hw
    have test (a b : ℝ) (ha : a * a = 1) (hb : b * b = 1) :
        0 ≤ 1 + p * r + p * (b * A x y z w + a * B x y z w + a * b * C x y z w) := by
      let v : Fin 6 → ℝ := ![a, b, x, y, z, w]
      have hv (i : Fin 6) : v i * v i = 1 := by
        fin_cases i <;> simp [v, ha, hb, hx, hy, hz, hw]
      have h := ht v hv
      have he : (edgeTotal fun i j => c i j * v i * v j) =
          r * a * b + a * A x y z w + b * B x y z w + C x y z w := by
        rw [edgeTotal_expand _ (fun i j => by rw [hs i j]; ring) (fun i => by simp [hd])]
        simp [v, r, A, B, C] <;> ring
      have hprod : (∏ i, v i) = a * b * p := by
        simp [Fin.prod_univ_succ, v, p] <;> ring
      have collapse :
          a * b * p * (r * a * b + a * A x y z w + b * B x y z w + C x y z w) =
            p * r + p * (b * A x y z w + a * B x y z w + a * b * C x y z w) := by
        calc
          _ = p * ((a * a) * (b * b) * r + (a * a) * b * A x y z w +
              a * (b * b) * B x y z w + a * b * C x y z w) := by ring
          _ = _ := by rw [ha, hb]; ring
      rw [hprod, he, collapse] at h
      simpa only [add_assoc] using h
    have hpp := test 1 1 (by norm_num) (by norm_num)
    have hpm := test 1 (-1) (by norm_num) (by norm_num)
    have hmp := test (-1) 1 (by norm_num) (by norm_num)
    have hmm := test (-1) (-1) (by norm_num) (by norm_num)
    have unscale (s : ℝ) (h : |p * s| ≤ 1 + p * r) : |s| ≤ 1 + p * r := by
      simpa only [abs_mul, abs_sign hp, one_mul] using h
    norm_num [mul_add, mul_sub, mul_neg, neg_mul] at hpp hpm hmp hmm
    -- Average signs in the first pair, then average at fixed pair product.
    refine ⟨unscale _ (abs_le.mpr ⟨?_, ?_⟩), unscale _ (abs_le.mpr ⟨?_, ?_⟩),
      unscale _ (abs_le.mpr ⟨?_, ?_⟩)⟩ <;>
      linarith only [hpp, hpm, hmp, hmm]
  have incident (L : Fin 6) (hL : L = 0 ∨ L = 1) :
      |c L 2| + |c L 3| + |c L 4| + |c L 5| ≤ 1 + |r| := by
    let x := aligningSign (c L 2)
    let y := aligningSign (c L 3)
    let z := aligningSign (c L 4)
    let w := aligningSign (c L 5)
    let p := x * y * z * w
    have hp : p * p = 1 := sign_mul (sign_mul (sign_mul
      (aligningSign_sq _) (aligningSign_sq _)) (aligningSign_sq _)) (aligningSign_sq _)
    have hb := average x y z w (aligningSign_sq _) (aligningSign_sq _)
      (aligningSign_sq _) (aligningSign_sq _)
    have hlin : |c L 2 * x + c L 3 * y + c L 4 * z + c L 5 * w| ≤ 1 + p * r := by
      rcases hL with rfl | rfl
      · exact hb.1
      · exact hb.2.1
    have hr : p * r ≤ |r| := by
      simpa only [abs_mul, abs_sign hp, one_mul] using le_abs_self (p * r)
    have hsum : |(|c L 2| + |c L 3| + |c L 4| + |c L 5|)| ≤ 1 + p * r := by
      simpa only [x, y, z, w, mul_aligningSign] using hlin
    exact (le_abs_self _).trans (hsum.trans (by linarith only [hr]))
  have opposite (p : ℝ) (hp : p * p = 1) :
      |c 2 3 + p * c 4 5| + |c 2 4 + p * c 3 5| + |c 2 5 + p * c 3 4| ≤
        1 + p * r := by
    let a := c 2 3 + p * c 4 5
    let b := c 2 4 + p * c 3 5
    let d := c 2 5 + p * c 3 4
    let u := aligningSign a
    let v := aligningSign b
    let w := aligningSign d
    let k := p * u * v * w
    have hu : u * u = 1 := aligningSign_sq _
    have hv : v * v = 1 := aligningSign_sq _
    have hw : w * w = 1 := aligningSign_sq _
    have hk : k * k = 1 := sign_mul (sign_mul (sign_mul hp hu) hv) hw
    let y := k * u
    let z := k * v
    let s := k * w
    have hy : y * y = 1 := sign_mul hk hu
    have hz : z * z = 1 := sign_mul hk hv
    have hs' : s * s = 1 := sign_mul hk hw
    -- A common sign flip realizes the required product of the three edge signs.
    have hprod : y * z * s = p := by
      calc
        _ = (k * k) * k * u * v * w := by dsimp only [y, z, s]; ring
        _ = p := by
          rw [hk, one_mul]
          calc
            _ = p * (u * u) * (v * v) * (w * w) := by dsimp only [k]; ring
            _ = _ := by simp [hu, hv, hw]
    have hys : z * s = p * y := by
      rw [← hprod]
      calc
        _ = (y * y) * z * s := by rw [hy, one_mul]
        _ = _ := by ring
    have hzs : y * s = p * z := by
      rw [← hprod]
      calc
        _ = (z * z) * y * s := by rw [hz, one_mul]
        _ = _ := by ring
    have hss : y * z = p * s := by
      rw [← hprod]
      calc
        _ = (s * s) * y * z := by rw [hs', one_mul]
        _ = _ := by ring
    have hC : C 1 y z s = k * (|a| + |b| + |d|) := by
      calc
        _ = a * y + b * z + d * s := by
          simp only [C, mul_assoc, hys, hzs, hss, a, b, d]
          ring
        _ = _ := by
          rw [show a * y + b * z + d * s = k * (a * u + b * v + d * w) by
            dsimp only [y, z, s]
            ring]
          simp only [u, v, w, mul_aligningSign]
    have h := (average 1 y z s (by norm_num) hy hz hs').2.2
    simpa only [hC, abs_mul, abs_sign hk, one_mul, hprod,
      abs_of_nonneg (by positivity : 0 ≤ |a| + |b| + |d|)] using h
  have hplus := opposite 1 (by norm_num)
  have hminus := opposite (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hplus hminus
  rw [edgeTotal_expand _ (fun i j => congrArg abs (hs i j)) (fun i => by simp [hd])]
  have hleft := incident 0 (Or.inl rfl)
  have hright := incident 1 (Or.inr rfl)
  dsimp only [r] at hleft hright hplus hminus
  linarith only [hleft, hright, hplus, hminus,
    sum_abs_le_abs_add_add_abs_sub (c 2 3) (c 4 5),
    sum_abs_le_abs_add_add_abs_sub (c 2 4) (c 3 5),
    sum_abs_le_abs_add_add_abs_sub (c 2 5) (c 3 4)]

private theorem edgeTotal_perm (f : Fin 6 → Fin 6 → ℝ) (e : Equiv.Perm (Fin 6)) :
    edgeTotal (fun i j => f (e i) (e j)) = edgeTotal f := by
  unfold edgeTotal
  apply congrArg (fun x : ℝ => x / 2)
  calc
    (∑ i, ∑ j, f (e i) (e j)) = ∑ i, ∑ j, f (e i) j :=
      Finset.sum_congr rfl (fun i _ => Equiv.sum_comp e (fun j => f (e i) j))
    _ = _ := Equiv.sum_comp e (fun i => ∑ j, f i j)

/-- Six-sign averaging bounds the edge mass in terms of any chosen edge. -/
private theorem sixSign_bound (c : Fin 6 → Fin 6 → ℝ)
    (hs : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0) (ht : SixSignTests c)
    (i j : Fin 6) (hij : i ≠ j) :
    edgeTotal (fun a b => |c a b|) ≤ 4 + 3 * |c i j| := by
  let e₀ := Equiv.swap (0 : Fin 6) i
  let e₁ := Equiv.swap (e₀ 1) j
  let e := e₀.trans e₁
  have h₀ : e 0 = i := by
    have hne : i ≠ e₀ 1 := by
      rw [← Equiv.swap_apply_left (0 : Fin 6) i]
      exact fun h => (by decide : (0 : Fin 6) ≠ 1) (e₀.injective h)
    change e₁ (e₀ 0) = i
    rw [show e₀ 0 = i from Equiv.swap_apply_left ..]
    exact Equiv.swap_apply_of_ne_of_ne hne hij
  have h₁ : e 1 = j := Equiv.swap_apply_left _ _
  have he : SixSignTests (fun a b => c (e a) (e b)) := by
    intro z hz
    let v := fun a => z (e.symm a)
    have hv := ht v (fun a => hz (e.symm a))
    rw [show (∏ a, v a) = ∏ a, z a from Equiv.prod_comp e.symm z] at hv
    rw [← edgeTotal_perm _ e] at hv
    simpa only [v, Equiv.symm_apply_apply] using hv
  have h := fixed_edge_bound _ (fun a b => hs (e a) (e b)) (fun a => hd (e a)) he
  rwa [edgeTotal_perm (fun a b => |c a b|) e, h₀, h₁] at h

/-- The two-element representatives of the nonzero even subsets modulo
complement, in the Bell label order I, Z, X, Y on each qubit. -/
private def edgeLabel : Fin 6 → Fin 6 → BellLabel :=
  ![![(0,0), (0,1), (0,2), (1,3), (2,3), (3,3)],
    ![(0,1), (0,0), (0,3), (1,2), (2,2), (3,2)],
    ![(0,2), (0,3), (0,0), (1,1), (2,1), (3,1)],
    ![(1,3), (1,2), (1,1), (0,0), (3,0), (2,0)],
    ![(2,3), (2,2), (2,1), (3,0), (0,0), (1,0)],
    ![(3,3), (3,2), (3,1), (2,0), (1,0), (0,0)]]

private theorem edgeLabel_symm : ∀ i j, edgeLabel i j = edgeLabel j i := by decide +kernel

private theorem edgeLabel_surj :
    ∀ s : BellLabel, s ≠ (0, 0) → ∃ i j, i ≠ j ∧ edgeLabel i j = s := by decide +kernel

private theorem edgeTotal_labels (f : BellLabel → ℝ) :
    edgeTotal (fun i j => if i = j then 0 else f (edgeLabel i j)) =
      (∑ s, f s) - f (0, 0) := by
  rw [edgeTotal_expand _ (fun i j => by
    by_cases h : i = j
    · subst j
      rfl
    · simp [h, Ne.symm h, edgeLabel_symm i j]) (fun i => ite_eq_left rfl)]
  norm_num [edgeLabel, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring

private def bitSign (b : Bool) : ℤ := if b then -1 else 1

private def charInt (s t : Fin 4) : ℤ :=
  if s = 0 ∨ t = 0 ∨ s = t then 1 else -1

private def transposeSignInt (s : Fin 4) : ℤ := if s = 3 then -1 else 1

private def bellSign (s t : BellLabel) : ℝ := bellCharacter s.1 t.1 * bellCharacter s.2 t.2

private def ptSign (s : BellLabel) : ℝ := transposeSign s.1 * transposeSign s.2

private def labelOfBits (z x : Bool) : Fin 4 :=
  if z then (if x then 3 else 2) else (if x then 1 else 0)

/-- Read the first four edges at vertex zero as two pairs of Bell characters.
The odd branch includes the transpose signs on those edges. -/
private def vertexBellLabel (v : Fin 6 → Bool) : BellLabel :=
  let odd := decide ((∏ k, bitSign (v k)) ≠ 1)
  let z₂ := Bool.xor (Bool.xor (v 0) (v 1)) odd
  let x₂ := Bool.xor (Bool.xor (v 0) (v 2)) odd
  let y₂ := Bool.xor z₂ x₂
  let z₁ := Bool.xor (Bool.xor (v 0) (v 3)) y₂
  let x₁ := Bool.xor (Bool.xor (v 0) (v 4)) y₂
  (labelOfBits z₁ x₁, labelOfBits z₂ x₂)

-- The kernel checks the coordinate change across all 64 vertex sign vectors.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Evaluating each sign vector against every edge exceeds the default heartbeat limit.
private theorem bell_coordinates : ∀ v : Fin 6 → Bool,
    let t := vertexBellLabel v
    ∀ i j, i ≠ j →
      (∏ k, bitSign (v k)) * bitSign (v i) * bitSign (v j) =
        (if (∏ k, bitSign (v k)) = 1 then 1 else
          transposeSignInt (edgeLabel i j).1 * transposeSignInt (edgeLabel i j).2) *
        (charInt (edgeLabel i j).1 t.1 * charInt (edgeLabel i j).2 t.2) := by
  decide +kernel

private theorem intCast_char (s t : Fin 4) : (charInt s t : ℝ) = bellCharacter s t := by
  unfold charInt bellCharacter
  split <;> norm_num

private theorem intCast_pt (s : Fin 4) : (transposeSignInt s : ℝ) = transposeSign s := by
  unfold transposeSignInt transposeSign
  split <;> norm_num

private theorem expectation_sum {I J : Type} [Fintype I] [Fintype J]
    (ρ : Matrix J J ℂ) (M : I → Matrix J J ℂ) :
    expectation ρ (∑ i, M i) = ∑ i, expectation ρ (M i) := by
  simp only [expectation, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

private theorem bell_test (coeff : BellLabel → ℝ)
    (hρ : (diagonalProbe twoQubitPauli coeff).PosSemidef) (b : BellLabel) :
    0 ≤ ∑ s, coeff s * bellSign s b := by
  have h : 0 ≤ expectation (diagonalProbe twoQubitPauli coeff) (latticeProjector b) :=
    RHLinalg.trace_mul_nonneg_of_posSemidef hρ (latticeProjector_psd b)
  have hbell : latticeProjector b = ∑ s, (bellSign s b / 16) • paired (twoQubitPauli s) := by
    rw [latticeProjector_paired, diagonalProbe]
    apply Finset.sum_congr rfl
    intro s _
    have hs : (↑(bellSign s b) / (Fintype.card QubitPair : ℂ) ^ 2) =
        (↑(bellSign s b / 16 : ℝ) : ℂ) := by
      norm_num [Fintype.card_prod, Fintype.card_fin, Complex.ofReal_div]
    exact congrArg (fun a : ℂ => a • paired (twoQubitPauli s)) hs
  rw [hbell, expectation_sum] at h
  simp only [expectation_smul, diagonalProbe_correlation _ _ two_qubit_orth] at h
  have hsum :
      (∑ s, (bellSign s b / 16) * coeff s) = (∑ s, coeff s * bellSign s b) / 16 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [hsum] at h
  linarith only [h]

private theorem coefficient_identity (coeff : BellLabel → ℝ)
    (htr : (diagonalProbe twoQubitPauli coeff).trace = 1) : coeff (0, 0) = 1 := by
  rw [← diagonalProbe_correlation twoQubitPauli coeff two_qubit_orth (0, 0)]
  have h : paired (twoQubitPauli (0, 0)) = 1 := by
    change paired ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
    rw [Matrix.one_kronecker_one, paired, Matrix.transpose_one, Matrix.one_kronecker_one]
  simp [h, expectation, htr]

private def edgeCoeff (coeff : BellLabel → ℝ) (i j : Fin 6) : ℝ :=
  if i = j then 0 else coeff (edgeLabel i j)

private theorem edgeTotal_smul (p : ℝ) (f : Fin 6 → Fin 6 → ℝ) :
    p * edgeTotal f = edgeTotal (fun i j => p * f i j) := by
  simp [edgeTotal, ← mul_div_assoc, Finset.mul_sum]

private theorem ppt_sixSign (coeff : BellLabel → ℝ)
    (hρ : (diagonalProbe twoQubitPauli coeff).PosSemidef)
    (hpt : (partialTranspose (diagonalProbe twoQubitPauli coeff)).PosSemidef)
    (h₀ : coeff (0, 0) = 1) : SixSignTests (edgeCoeff coeff) := by
  classical
  intro z hz
  let v (i : Fin 6) : Bool := decide (z i = -1)
  have hv (i : Fin 6) : (bitSign (v i) : ℝ) = z i := by
    rcases mul_self_eq_one_iff.mp (hz i) with h | h <;> norm_num [v, bitSign, h]
  let P : ℤ := ∏ i, bitSign (v i)
  have hP : (P : ℝ) = ∏ i, z i := by simp [P, Int.cast_prod, hv]
  let θ (s : BellLabel) : ℝ := if P = 1 then 1 else ptSign s
  have hθ : (diagonalProbe twoQubitPauli (fun s => θ s * coeff s)).PosSemidef := by
    by_cases hp : P = 1
    · simpa [θ, hp] using hρ
    · rw [show (fun s => θ s * coeff s) = (fun s => ptSign s * coeff s) by
        funext s
        simp [θ, hp]]
      simpa only [pt_diagonalProbe, ptSign] using hpt
  let b := vertexBellLabel v
  have hb := bell_coordinates v
  have hcoord (i j : Fin 6) (hij : i ≠ j) :
      (P : ℝ) * z i * z j = θ (edgeLabel i j) * bellSign (edgeLabel i j) b := by
    have h := congrArg (fun n : ℤ => (n : ℝ)) (hb i j hij)
    change (((P * bitSign (v i) * bitSign (v j) : ℤ) : ℝ)) =
      (((if P = 1 then 1 else transposeSignInt (edgeLabel i j).1 *
        transposeSignInt (edgeLabel i j).2) *
          (charInt (edgeLabel i j).1 b.1 * charInt (edgeLabel i j).2 b.2) : ℤ) : ℝ) at h
    by_cases hp : P = 1 <;>
      simpa [hp, θ, bellSign, ptSign, Int.cast_mul, intCast_char, intCast_pt, hv] using h
  rw [← hP, edgeTotal_smul]
  have hterms : (fun i j => (P : ℝ) * (edgeCoeff coeff i j * z i * z j)) =
      (fun i j => if i = j then 0 else
        (θ (edgeLabel i j) * coeff (edgeLabel i j)) * bellSign (edgeLabel i j) b) := by
    funext i j
    by_cases hij : i = j
    · simp [edgeCoeff, hij]
    · simp only [edgeCoeff, hij, ite_false]
      calc
        _ = coeff (edgeLabel i j) * ((P : ℝ) * z i * z j) := by ring
        _ = _ := by rw [hcoord i j hij]; ring
  rw [hterms, edgeTotal_labels (fun s => θ s * coeff s * bellSign s b)]
  have hunit : θ (0, 0) * coeff (0, 0) * bellSign (0, 0) b = 1 := by
    simp [θ, ptSign, bellSign, transposeSign, bellCharacter, h₀]
  rw [hunit]
  have h := bell_test (fun s => θ s * coeff s) hθ b
  linarith only [h]

/-- The sharp upper bound in normalized Hilbert–Schmidt coordinates. -/
private theorem two_qubit_ppt_coefficient_bound (coeff : BellLabel → ℝ)
    (hρ : (diagonalProbe twoQubitPauli coeff).PosSemidef)
    (hpt : (partialTranspose (diagonalProbe twoQubitPauli coeff)).PosSemidef)
    (htr : (diagonalProbe twoQubitPauli coeff).trace = 1) :
    (∑ s, |coeff s| / 4) ≤ 5 / 4 + 3 * leastDiagonalGain 4 coeff := by
  have h₀ := coefficient_identity coeff htr
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty : (Finset.univ : Finset BellLabel).Nonempty)
    (fun t => |coeff t| / (4 : ℝ))
  change leastDiagonalGain 4 coeff = |coeff s| / (4 : ℝ) at hs
  have hs₀ : s ≠ (0, 0) := by
    intro he
    have hb := two_qubit_diagonal_gain_le coeff hρ hpt htr
    rw [hs, he, h₀, abs_one] at hb
    norm_num at hb
  obtain ⟨i, j, hij, hsij⟩ := edgeLabel_surj s hs₀
  have h := sixSign_bound (edgeCoeff coeff)
    (fun a b => by
      by_cases hab : a = b
      · subst b
        rfl
      · simp [edgeCoeff, hab, Ne.symm hab, edgeLabel_symm a b])
    (fun a => ite_eq_left rfl) (ppt_sixSign coeff hρ hpt h₀) i j hij
  have hmass : (fun a b => |edgeCoeff coeff a b|) =
      (fun a b => if a = b then 0 else |coeff (edgeLabel a b)|) := by
    funext a b
    by_cases h : a = b <;> simp [edgeCoeff, h]
  rw [hmass, edgeTotal_labels (fun s => |coeff s|), h₀, abs_one, edgeCoeff,
    ite_eq_right hij, hsij] at h
  rw [← Finset.sum_div, hs]
  linarith only [h]

private abbrev RealignIndex := QubitPair × QubitPair

private theorem pauli_entry_star (s : BellLabel) (i j : QubitPair) :
    star (twoQubitPauli s i j) = twoQubitPauli s j i :=
  congrArg (fun M : Matrix QubitPair QubitPair ℂ => M j i)
    (twoQubitPauli_involution s).1

private def pauliFrame (e : RealignIndex ≃ BellLabel) :
    Matrix RealignIndex RealignIndex ℂ := fun p j => twoQubitPauli (e j) p.1 p.2 / 2

private theorem pauliFrame_isometry (e : RealignIndex ≃ BellLabel) :
    (pauliFrame e)ᴴ * pauliFrame e = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, pauliFrame, star_div₀, star_ofNat, pauli_entry_star]
  calc
    _ = (twoQubitPauli (e j) * twoQubitPauli (e i)).trace / 4 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      ring
    _ = _ := by
      by_cases h : i = j
      · subst j
        norm_num [two_qubit_orth, Matrix.one_apply, Fintype.card_prod, Fintype.card_fin]
      · have he : e j ≠ e i := fun h' => h (e.injective h'.symm)
        simp [two_qubit_orth, he, h]

private theorem pauli_realignment (e : RealignIndex ≃ BellLabel) (coeff : BellLabel → ℝ) :
    realign (diagonalProbe twoQubitPauli coeff) =
      pauliFrame e * diagonal (fun j => ((coeff (e j) / 4 : ℝ) : ℂ)) * (pauliFrame e)ᴴ := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, pauliFrame,
    star_div₀, star_ofNat, pauli_entry_star, Complex.ofReal_div, Complex.ofReal_ofNat]
  change (∑ s, (↑(coeff s) / (Fintype.card QubitPair : ℂ) ^ 2) •
      paired (twoQubitPauli s)) (p.1, q.1) (p.2, q.2) = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, paired,
    Matrix.kronecker_apply, Matrix.transpose_apply, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [← Equiv.sum_comp e (fun s => (↑(coeff s) / ((2 : ℂ) * 2) ^ 2) *
    (twoQubitPauli s p.1 p.2 * twoQubitPauli s q.2 q.1))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  norm_num
  ring

/-- Realignment has trace norm given by the sum of the normalized Pauli
coefficient magnitudes, and its least singular value is the diagonal gain. -/
private theorem two_qubit_realignment_normalization (coeff : BellLabel → ℝ) :
    let R := realign (diagonalProbe twoQubitPauli coeff)
    traceNorm R = (∑ s, |coeff s| / 4) ∧
      (Finset.univ.inf' Finset.univ_nonempty (singularVector R)) = leastDiagonalGain 4 coeff := by
  let e : RealignIndex ≃ BellLabel := Fintype.equivOfCardEq (by
    norm_num [RealignIndex, QubitPair, BellLabel, Fintype.card_prod, Fintype.card_fin])
  let U := pauliFrame e
  let d (j : RealignIndex) : ℝ := coeff (e j) / 4
  let D := diagonal (fun j => (d j : ℂ))
  let R := realign (diagonalProbe twoQubitPauli coeff)
  have hU : Uᴴ * U = 1 := pauliFrame_isometry e
  have hu : U ∈ Matrix.unitaryGroup RealignIndex ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr hU
  have hR : R = U * D * Uᴴ := pauli_realignment e coeff
  change traceNorm R = _ ∧ Finset.univ.inf' Finset.univ_nonempty (singularVector R) = _
  constructor
  · rw [hR, traceNorm_two_isometries D U U hU hU, traceNorm_real_diagonal]
    simp only [d, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact Equiv.sum_comp e (fun s => |coeff s| / 4)
  · have hD : Dᴴ = D := by simp [D, Matrix.diagonal_conjTranspose]
    have hG : R * Rᴴ = U * diagonal (fun j => ((d j ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      calc
        _ = (U * D) * ((Uᴴ * U) * (D * Uᴴ)) := by
          simp only [hR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hD, Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by simp only [hU, Matrix.one_mul, Matrix.mul_assoc]
        _ = _ := by simp [D, Matrix.diagonal_mul_diagonal, pow_two, ← Complex.ofReal_mul]
    let hH := R.posSemidef_self_mul_conjTranspose.isHermitian
    obtain ⟨σ, hσ⟩ := hH.eigenvalues_eq_of_unitary_similarity_diagonal hu hG
    let f : Fin (Fintype.card RealignIndex) ≃ RealignIndex :=
      Fintype.equivOfCardEq (Fintype.card_fin _)
    let g : RealignIndex ≃ Fin (Fintype.card RealignIndex) := σ.trans f.symm
    have hv (j : RealignIndex) : singularVector R (g j) = |coeff (e j)| / 4 := by
      rw [singularVector_eq_sqrt_rowGram]
      change Real.sqrt (hH.eigenvalues (σ j)) = _
      have hj := congrFun hσ j
      change hH.eigenvalues (σ j) = d j ^ 2 at hj
      rw [hj, Real.sqrt_sq_eq_abs]
      simp [d, abs_div]
    apply le_antisymm
    · apply Finset.le_inf'
      intro s _
      have h := Finset.inf'_le (singularVector R) (Finset.mem_univ (g (e.symm s)))
      change Finset.univ.inf' _ (singularVector R) ≤ |coeff s| / (4 : ℝ)
      simpa only [hv, Equiv.apply_symm_apply] using h
    · apply Finset.le_inf'
      intro i _
      have h := Finset.inf'_le (fun s => |coeff s| / (4 : ℝ)) (Finset.mem_univ (e (g.symm i)))
      rw [← hv (g.symm i), Equiv.apply_symm_apply] at h
      exact h

/-- The sharp trace-norm bound for an actual 4 × 4 Pauli-diagonal PPT
density. The infimum ranges over the sixteen realignment singular values. -/
theorem two_qubit_ppt_realignment_bound (coeff : BellLabel → ℝ)
    (hρ : (diagonalProbe twoQubitPauli coeff).PosSemidef)
    (hpt : (partialTranspose (diagonalProbe twoQubitPauli coeff)).PosSemidef)
    (htr : (diagonalProbe twoQubitPauli coeff).trace = 1) :
    let R := realign (diagonalProbe twoQubitPauli coeff)
    traceNorm R ≤ 5 / 4 + 3 * (Finset.univ.inf' Finset.univ_nonempty (singularVector R)) := by
  dsimp only
  rw [(two_qubit_realignment_normalization coeff).1, (two_qubit_realignment_normalization coeff).2]
  exact two_qubit_ppt_coefficient_bound coeff hρ hpt htr

private theorem diagonalProbe_weighted {I : Type} [Fintype I]
    (w : I → ℝ) (t : I → BellLabel → ℝ) :
    diagonalProbe twoQubitPauli (fun s => ∑ i, w i * t i s) =
      ∑ i, w i • diagonalProbe twoQubitPauli (t i) := by
  ext x y
  simp only [diagonalProbe, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_div, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun s _ => ?_))
  ring

private def boxLabel : Fin 4 → BellLabel := ![(0, 0), (0, 1), (1, 0), (1, 1)]

private def boxCoeff (s : BellLabel) : ℝ := ∑ i, (1 / 4 : ℝ) * bellSign s (boxLabel i)

private theorem box_diagonal :
    diagonalProbe twoQubitPauli boxCoeff = ∑ i, (1 / 4 : ℝ) • latticeProjector (boxLabel i) := by
  unfold boxCoeff
  rw [diagonalProbe_weighted]
  exact Finset.sum_congr rfl (fun i _ => congrArg ((1 / 4 : ℝ) • ·)
    (latticeProjector_paired (boxLabel i)).symm)

private theorem box_pt :
    partialTranspose (diagonalProbe twoQubitPauli boxCoeff) =
      diagonalProbe twoQubitPauli boxCoeff := by
  rw [pt_diagonalProbe]
  congr 1
  funext s
  rcases s with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [boxCoeff, boxLabel, bellSign, bellCharacter, transposeSign, Fin.sum_univ_succ]

private def equalityCoeff (a : ℝ) (s : BellLabel) : ℝ :=
  a * latticeCoefficient witnessSupport s + (1 - a) * boxCoeff s

private theorem equality_coeff_abs (a : ℝ) (ha : 3 / 4 ≤ a) (hb : a ≤ 1) (s : BellLabel) :
    |equalityCoeff a s| =
      if s = (0, 0) then 1 else if s = (0, 1) then 4 * a / 3 - 1
      else if s = (1, 0) ∨ s = (1, 1) then 1 - 2 * a / 3 else a / 3 := by
  rcases s with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [equalityCoeff, latticeCoefficient, witnessSupport, boxCoeff, boxLabel,
      bellSign, bellCharacter, Fin.sum_univ_succ, abs_of_nonneg (by linarith only [ha] : 0 ≤ a)]
  all_goals
    first
    | linarith only [ha, hb]
    | rw [abs_of_nonneg] <;> linarith only [ha, hb]
    | rw [abs_of_nonpos] <;> linarith only [ha, hb]

/-- Mixing the six-Bell witness with the uniform I/Z box attains equality
throughout the interval of least singular values from 0 to 1/12. -/
theorem two_qubit_ppt_realignment_attains (a : ℝ) (ha : 3 / 4 ≤ a) (hb : a ≤ 1) :
    let ρ := diagonalProbe twoQubitPauli (equalityCoeff a)
    let R := realign ρ
    ρ.PosSemidef ∧ (partialTranspose ρ).PosSemidef ∧ ρ.trace = 1 ∧
    traceNorm R = 1 / 2 + a ∧
    Finset.univ.inf' Finset.univ_nonempty (singularVector R) = a / 3 - 1 / 4 := by
  let T := diagonalProbe twoQubitPauli boxCoeff
  have hT : T.PosSemidef := by
    dsimp only [T]
    rw [box_diagonal]
    exact Matrix.posSemidef_sum _ (fun i _ => (latticeProjector_psd (boxLabel i)).smul (by norm_num))
  have hTtr : T.trace = 1 := by
    dsimp only [T]
    rw [box_diagonal]
    norm_num [Matrix.trace_sum, Matrix.trace_smul, latticeProjector_trace,
      Complex.real_smul, Fin.sum_univ_succ]
  have hmix : diagonalProbe twoQubitPauli (equalityCoeff a) = a • sixBellWitness + (1 - a) • T := by
    rw [sixBellWitness_attains.2.2.2.1]
    change diagonalProbe twoQubitPauli
      (fun s => a * latticeCoefficient witnessSupport s + (1 - a) * boxCoeff s) = _
    have h := diagonalProbe_weighted (![a, 1 - a] : Fin 2 → ℝ)
      (![latticeCoefficient witnessSupport, boxCoeff] : Fin 2 → BellLabel → ℝ)
    simpa [T, Fin.sum_univ_two] using h
  obtain ⟨hW, hWpt, hWtr, -, -⟩ := sixBellWitness_attains
  have hpt : partialTranspose (diagonalProbe twoQubitPauli (equalityCoeff a)) =
      a • partialTranspose sixBellWitness + (1 - a) • T := by
    calc
      _ = a • partialTranspose sixBellWitness + (1 - a) • partialTranspose T := by rw [hmix] <;> rfl
      _ = _ := by rw [show partialTranspose T = T from box_pt]
  dsimp only
  have ha₀ : 0 ≤ a := by linarith
  have hb₀ : 0 ≤ 1 - a := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hmix]
    exact (hW.smul ha₀).add (hT.smul hb₀)
  · rw [hpt]
    exact (hWpt.smul ha₀).add (hT.smul hb₀)
  · rw [hmix, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hWtr, hTtr]
    simp [Complex.real_smul] <;> push_cast <;> ring
  · rw [(two_qubit_realignment_normalization (equalityCoeff a)).1]
    simp only [equality_coeff_abs a ha hb, Fintype.sum_prod_type, Fin.sum_univ_succ]
    norm_num <;> ring
  · rw [(two_qubit_realignment_normalization (equalityCoeff a)).2]
    apply le_antisymm
    · have h := Finset.inf'_le (fun s : BellLabel => |equalityCoeff a s| / 4)
        (Finset.mem_univ (0, 1))
      change leastDiagonalGain 4 (equalityCoeff a) ≤ _ at h
      norm_num [equality_coeff_abs a ha hb] at h
      linarith only [h]
    · apply Finset.le_inf'
      intro s _
      rw [equality_coeff_abs a ha hb]
      split_ifs <;> linarith only [ha, hb]

end D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTTomography
