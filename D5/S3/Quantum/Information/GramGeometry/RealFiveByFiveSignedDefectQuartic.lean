/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveSignedDefectQuartic
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveSignedDefectQuartic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive fourth-moment quadrature bounds the selected two-slice Gram determinant pointwise. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases

/-!
# Pointwise signed Gram defect on a four-plane

A positive fourth-moment quadrature with mass one tenth on a chosen axis
refines the retained-moment projector estimate. Its averages of products of
quadratic forms agree with the existing twelve-direction formula. Rotating the
orthonormal frame leaves the projector and the selected sign fixed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators Matrix

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSignedDefectQuartic

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
  (Direction direction average_quadratic_mul)

noncomputable section

/-- The five weights after grouping all sign changes of a quadrature node. -/
private def weight (a : Fin 5) : ℝ :=
  ![1 / 10, 3 / 25, 3 / 25, 3 / 25, 27 / 50] a

/-- Squared coordinates of the five groups. The first atom is distinguished. -/
private def squares (a : Fin 5) (i : Fin 4) : ℝ :=
  (![ (![1, 0, 0, 0] : Fin 4 → ℝ),
      ![1 / 6, 5 / 6, 0, 0],
      ![1 / 6, 0, 5 / 6, 0],
      ![1 / 6, 0, 0, 5 / 6],
      ![1 / 6, 5 / 18, 5 / 18, 5 / 18] ] : Fin 5 → Fin 4 → ℝ) a i

private theorem weight_nonnegative (a : Fin 5) : 0 ≤ weight a := by
  fin_cases a <;> norm_num [weight]

private theorem squares_nonnegative (a : Fin 5) (i : Fin 4) : 0 ≤ squares a i := by
  fin_cases a <;> fin_cases i <;> norm_num [squares]

private theorem squares_sum (a : Fin 5) : ∑ i, squares a i = 1 := by
  fin_cases a <;> norm_num [squares, Fin.sum_univ_four]

/-- The sign-invariant quadrature integrates the fourth coordinate moments. -/
private theorem pair_moment (i j : Fin 4) :
    (∑ a, weight a * (squares a i * squares a j)) =
      if i = j then 1 / 8 else 1 / 24 := by
  fin_cases i <;> fin_cases j <;> norm_num [weight, squares, Fin.sum_univ_five]

private abbrev Vec := Fin 4 → ℝ
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

private def sign (s : Fin 16) (i : Fin 4) : ℤ :=
  if s.val.testBit i.val then -1 else 1

private def evenPattern (i j k l : Fin 4) : Prop :=
  (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)

private instance (i j k l : Fin 4) : Decidable (evenPattern i j k l) := by
  unfold evenPattern
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
-- Kernel reduction enumerates all 4⁴ index tuples and 16 sign patterns.
private theorem sign_sum : ∀ i j k l : Fin 4,
    ∑ s : Fin 16, sign s i * sign s j * sign s k * sign s l =
      if evenPattern i j k l then 16 else 0 := by decide

private def node (a : Fin 5) (s : Fin 16) (i : Fin 4) : ℝ :=
  (sign s i : ℝ) * Real.sqrt (squares a i)

private theorem node_mul_self (a : Fin 5) (s : Fin 16) (i : Fin 4) :
    node a s i * node a s i = squares a i := by
  unfold node sign
  split <;> push_cast <;>
    nlinarith only [Real.mul_self_sqrt (squares_nonnegative a i)]

private theorem node_unit (a : Fin 5) (s : Fin 16) : node a s ⬝ᵥ node a s = 1 := by
  simp only [dotProduct, node_mul_self, squares_sum]

private def avg (F : Vec → ℝ) : ℝ :=
  ∑ a, weight a * ((∑ s, F (node a s)) / 16)

private def delta (i j : Fin 4) : ℝ := if i = j then 1 else 0

private theorem avg_monomial (i j k l : Fin 4) :
    avg (fun x => x i * x j * x k * x l) =
      (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) / 24 := by
  have hsign := congrArg (fun n : ℤ => (n : ℝ)) (sign_sum i j k l)
  push_cast at hsign
  have havg (a : Fin 5) :
      (∑ s, node a s i * node a s j * node a s k * node a s l) / 16 =
        if evenPattern i j k l then
          Real.sqrt (squares a i) * Real.sqrt (squares a j) *
            Real.sqrt (squares a k) * Real.sqrt (squares a l) else 0 := by
    have hfactor (s : Fin 16) :
        node a s i * node a s j * node a s k * node a s l =
          ((sign s i : ℝ) * sign s j * sign s k * sign s l) *
          (Real.sqrt (squares a i) * Real.sqrt (squares a j) *
           Real.sqrt (squares a k) * Real.sqrt (squares a l)) := by
      unfold node
      ring
    simp only [hfactor, ← Finset.sum_mul, hsign]
    split <;> ring
  simp only [avg, havg]
  by_cases hij : i = j
  · subst j
    by_cases hkl : k = l
    · subst l
      have h (a : Fin 5) :
          Real.sqrt (squares a i) * Real.sqrt (squares a i) *
            Real.sqrt (squares a k) * Real.sqrt (squares a k) =
          squares a i * squares a k := by
        rw [mul_assoc (Real.sqrt (squares a i) * Real.sqrt (squares a i)),
          Real.mul_self_sqrt (squares_nonnegative a i),
          Real.mul_self_sqrt (squares_nonnegative a k)]
      simp only [evenPattern, true_and, true_or, ite_true, h, pair_moment, delta]
      by_cases hik : i = k <;> norm_num [hik]
    · simp [evenPattern, delta, hkl]
      by_cases hik : i = k
      · simp [hik, hkl]
      · simp [hik]
  · by_cases hik : i = k
    · subst k
      by_cases hjl : j = l
      · subst l
        have h (a : Fin 5) :
            Real.sqrt (squares a i) * Real.sqrt (squares a j) *
              Real.sqrt (squares a i) * Real.sqrt (squares a j) =
            squares a i * squares a j := by
          nlinarith only [Real.mul_self_sqrt (squares_nonnegative a i),
            Real.mul_self_sqrt (squares_nonnegative a j),
            congrArg₂ (· * ·) (Real.mul_self_sqrt (squares_nonnegative a i))
              (Real.mul_self_sqrt (squares_nonnegative a j))]
        simp [evenPattern, delta, hij, Ne.symm hij, h, pair_moment]
      · simp [evenPattern, delta, hij, Ne.symm hij, hjl]
    · by_cases hil : i = l
      · subst l
        by_cases hjk : j = k
        · subst k
          have h (a : Fin 5) :
              Real.sqrt (squares a i) * Real.sqrt (squares a j) *
                Real.sqrt (squares a j) * Real.sqrt (squares a i) =
              squares a i * squares a j := by
            nlinarith only [congrArg₂ (· * ·) (Real.mul_self_sqrt (squares_nonnegative a i))
              (Real.mul_self_sqrt (squares_nonnegative a j))]
          simp [evenPattern, delta, hij, h, pair_moment]
        · simp [evenPattern, delta, hij, Ne.symm hij, hik, hjk]
      · simp [evenPattern, delta, hij, hik, hil]

private def q (A : M4) (x : Vec) : ℝ := x ⬝ᵥ (A *ᵥ x)

private theorem q_expand (A : M4) (x : Vec) :
    q A x = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [q, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem q_mul_expand (A B : M4) (x : Vec) :
    q A x * q B x = ∑ i, ∑ j, ∑ k, ∑ l,
      (A i j * B k l) * (x i * x j * x k * x l) := by
  simp only [q_expand, Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem avg_sum {ι : Type} [Fintype ι] (g : ι → Vec → ℝ) :
    avg (fun x => ∑ i, g i x) = ∑ i, avg (g i) := by
  simp only [avg, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]

private theorem avg_mul (c : ℝ) (g : Vec → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp only [avg, div_eq_mul_inv, Finset.mul_sum]
  congr 1
  funext a
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

private theorem avg_add (f g : Vec → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div, mul_add]

private theorem avg_sub (f g : Vec → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div, mul_sub]

/-- The positive quadrature and the public twelve-direction average agree on
every product of two quadratic forms, with no symmetry hypothesis. -/
private theorem avg_eq_public (A B : M4) :
    avg (fun x => q A x * q B x) =
      (∑ d : Direction, q A (direction d) * q B (direction d)) / 12 := by
  rw [show (fun x => q A x * q B x) = _ from funext (q_mul_expand A B)]
  simp only [avg_sum, avg_mul, avg_monomial, q, average_quadratic_mul]
  simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib]
  simp only [delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_irrel, Finset.sum_const_zero, trace, diag_apply, Finset.mul_sum, Finset.sum_mul,
    add_left_inj]
  exact Finset.sum_comm

private def axis : Vec := Pi.single 0 1

private theorem node_axis (s : Fin 16) :
    node 0 s = (sign s 0 : ℝ) • axis := by
  ext i
  fin_cases i <;> norm_num [node, squares, axis, Pi.single_apply]

private theorem avg_axis_le (F : Vec → ℝ) (hF : ∀ x, x ⬝ᵥ x = 1 → 0 ≤ F x)
    (haxis : ∀ s, F (node 0 s) = F axis) : F axis / 10 ≤ avg F := by
  have h := Finset.single_le_sum (f := fun a => weight a * ((∑ s, F (node a s)) / 16))
    (s := Finset.univ) (a := (0 : Fin 5))
    (fun a _ => mul_nonneg (weight_nonnegative a)
      (div_nonneg (Finset.sum_nonneg fun s _ => hF _ (node_unit a s)) (by norm_num)))
    (Finset.mem_univ _)
  simpa [avg, weight, haxis, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

private def defect (L S T M N : M4) (s : ℝ) (x : Vec) : ℝ :=
  q L x * q S x - (q M x * q M x + q N x * q N x) -
    s * (2 * (q M x * q N x) + q L x * q T x)

private def moment (A B : M4) : ℝ := A.trace * B.trace + 2 * (A * B).trace

private def cross (L T M N : M4) : ℝ := 2 * moment M N + moment L T

private def slack (L S T M N : M4) : ℝ :=
  moment L S - (moment M M + moment N N) - |cross L T M N|

private def selected (c : ℝ) : ℝ := if 0 ≤ c then 1 else -1

private theorem selected_mul (c : ℝ) : selected c * c = |c| := by
  by_cases hc : 0 ≤ c
  · simp [selected, hc, abs_of_nonneg hc]
  · simp [selected, hc, abs_of_neg (lt_of_not_ge hc)]

private theorem avg_q_mul (A B : M4) (hB : Bᵀ = B) :
    avg (fun x => q A x * q B x) = moment A B / 24 := by
  rw [avg_eq_public]
  have ht : (A * B).trace = ∑ i, ∑ j, A i j * B j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have he : (∑ i, ∑ j, A i j * B i j) = (A * B).trace := by
    rw [ht]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [show B i j = B j i from (congrFun (congrFun hB i) j).symm]
  have h := average_quadratic_mul A B
  rw [he, ← ht] at h
  unfold q moment
  linarith only [h]

private theorem selected_mean (L S T M N : M4)
    (hS : Sᵀ = S) (hT : Tᵀ = T) (hM : Mᵀ = M) (hN : Nᵀ = N) :
    avg (defect L S T M N (selected (cross L T M N))) = slack L S T M N / 24 := by
  unfold defect
  simp only [avg_sub, avg_add, avg_mul, avg_q_mul L S hS, avg_q_mul M M hM,
    avg_q_mul N N hN, avg_q_mul M N hN, avg_q_mul L T hT]
  unfold slack
  rw [← selected_mul (cross L T M N)]
  unfold cross
  ring

private theorem q_smul (A : M4) (x : Vec) (r : ℝ) : q A (r • x) = r^2 * q A x := by
  simp only [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem defect_smul (L S T M N : M4) (s r : ℝ) (x : Vec) :
    defect L S T M N s (r • x) = r^4 * defect L S T M N s x := by
  simp only [defect, q_smul]
  ring

private theorem selected_axis_bound (L S T M N : M4)
    (hS : Sᵀ = S) (hT : Tᵀ = T) (hM : Mᵀ = M) (hN : Nᵀ = N)
    (hn : ∀ x, x ⬝ᵥ x = 1 → 0 ≤ defect L S T M N (selected (cross L T M N)) x) :
    0 ≤ defect L S T M N (selected (cross L T M N)) axis ∧
      defect L S T M N (selected (cross L T M N)) axis ≤ 5 * slack L S T M N / 12 := by
  have h := avg_axis_le _ hn (fun s => by
    rw [node_axis, defect_smul]
    simp only [sign]
    split <;> norm_num)
  rw [selected_mean L S T M N hS hT hM hN] at h
  exact ⟨hn axis (by simp [axis, dotProduct, Pi.single_apply]), by linarith only [h]⟩

private theorem axis_unit : axis ⬝ᵥ axis = 1 := by
  simp [axis, dotProduct, Pi.single_apply]

private theorem unit_first_column (z : Vec) (hz : z ⬝ᵥ z = 1) :
    ∃ U : M4, Uᵀ = U ∧ U * U = 1 ∧ U *ᵥ axis = z := by
  by_cases h : axis = z
  · exact ⟨1, transpose_one, Matrix.one_mul _, by simpa only [one_mulVec] using h⟩
  let w := axis - z
  let d := w ⬝ᵥ w
  have hd : d ≠ 0 := by
    intro he
    apply h
    have hw : w = 0 := dotProduct_self_eq_zero.mp he
    exact sub_eq_zero.mp hw
  have hda : d = 2 * (w ⬝ᵥ axis) := by
    simp only [d, w, sub_dotProduct, dotProduct_sub, dotProduct_comm axis z, hz, axis_unit]
    ring
  let r : ℝ := 2 / d
  have hr : r * d = 2 := by simp [r, hd]
  have hra : r * (w ⬝ᵥ axis) = 1 := by
    rw [hda] at hr
    linarith only [hr]
  let J := vecMulVec w w
  let U : M4 := 1 - r • J
  refine ⟨U, ?_, ?_, ?_⟩
  · simp only [U, J, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
  · have hJ : J * J = d • J := by
      simp only [J, d, vecMulVec_mul_vecMulVec, vecMulVec_smul]
    have hrr : r * (r * d) = r + r := by rw [hr]; ring
    have hh : (r • J) * (r • J) = r • J + r • J := by
      rw [smul_mul_assoc, mul_smul_comm, hJ, smul_smul, smul_smul, mul_assoc, hrr, add_smul]
    change (1 - r • J) * (1 - r • J) = 1
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hh]
    abel
  · have hw : J *ᵥ axis = (w ⬝ᵥ axis) • w := by
      ext i
      simp only [J, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [U, sub_mulVec, one_mulVec, smul_mulVec, hw, smul_smul, hra, one_smul, w]
    abel

-- These cap and compression facts are local counterparts of the retained-moment
-- owner's private lemmas. The owner remains a dependency through its public moment theorem.
private abbrev M5 := Matrix (Fin 5) (Fin 5) ℝ
private abbrev Frame := Matrix (Fin 5) (Fin 4) ℝ
private abbrev Vec5 := Fin 5 → ℝ

private def TwoSliceCap (P W : M5) : Prop :=
  ∀ x y : Vec5, (x ⬝ᵥ (P *ᵥ y)) ^ 2 + (x ⬝ᵥ (W *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)

private noncomputable def defectP (P : M5) : M5 := 1 - P * P
private noncomputable def defectW (H K : M5) : M5 := 1 - H * H - Kᵀ * K
private noncomputable def signedDefect (H K : M5) : M5 := H * K - K * H
private noncomputable def covariance (P H : M5) : M5 := (1 / 2 : ℝ) • (P * H + H * P)
private noncomputable def anisotropy (P K : M5) : M5 := (1 / 2 : ℝ) • (P * K - K * P)

private noncomputable def compress (V : Frame) (A : M5) : M4 := Vᵀ * A * V

private theorem coefficient_minor (P W : M5) (hc : TwoSliceCap P W) (y : Vec5) :
    ((P *ᵥ y) ⬝ᵥ (W *ᵥ y)) ^ 2 ≤
      (y ⬝ᵥ y - (P *ᵥ y) ⬝ᵥ (P *ᵥ y)) * (y ⬝ᵥ y - (W *ᵥ y) ⬝ᵥ (W *ᵥ y)) := by
  let p := P *ᵥ y
  let w := W *ᵥ y
  have hnorm (r : ℝ) : (r • p + w) ⬝ᵥ (r • p + w) ≤ (r^2 + 1) * (y ⬝ᵥ y) := by
    let z := r • p + w
    let q := z ⬝ᵥ z
    have hq : q = r * (z ⬝ᵥ p) + z ⬝ᵥ w := by
      conv_lhs => unfold q; arg 2; unfold z
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hs : q^2 ≤ (r^2 + 1) * ((z ⬝ᵥ p)^2 + (z ⬝ᵥ w)^2) := by
      rw [hq]
      nlinarith only [sq_nonneg (z ⬝ᵥ p - r * (z ⬝ᵥ w))]
    have hh := mul_le_mul_of_nonneg_left (hc z y) (show 0 ≤ r^2 + 1 by positivity)
    have hbound : q^2 ≤ (r^2 + 1) * (q * (y ⬝ᵥ y)) := hs.trans hh
    change q ≤ _
    by_contra! h
    have hy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    have hpos : 0 < q := (mul_nonneg (by positivity) hy).trans_lt h
    exact (not_lt_of_ge hbound) (by
      simpa only [pow_two, mul_left_comm, mul_assoc] using mul_lt_mul_of_pos_left h hpos)
  have hquad (r : ℝ) :
      0 ≤ (y ⬝ᵥ y - p ⬝ᵥ p) * (r * r) + (-2 * (p ⬝ᵥ w)) * r + (y ⬝ᵥ y - w ⬝ᵥ w) := by
    have h := hnorm r
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm w p] at h
    linarith only [h]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  linarith only [hd]

private theorem transpose_cap (P W : M5) (hP : Pᵀ = P) (hc : TwoSliceCap P W) :
    TwoSliceCap P Wᵀ := by
  intro x y
  rw [show x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) by
    simpa only [hP] using dotProduct_transpose_mulVec P x y,
    dotProduct_transpose_mulVec W x y, mul_comm (x ⬝ᵥ x)]
  exact hc y x

private theorem quad_compress (V : Frame) (A : M5) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (compress V A *ᵥ v) = (V *ᵥ v) ⬝ᵥ (A *ᵥ (V *ᵥ v)) := by
  rw [compress, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    ← mulVec_mulVec, dotProduct_comm]

private theorem transpose_compress (V : Frame) (A : M5) (hA : Aᵀ = A) :
    (compress V A)ᵀ = compress V A := by
  simp only [compress, transpose_mul, transpose_transpose, hA, Matrix.mul_assoc]

private noncomputable def projectorMoment (R A B : M5) : ℝ :=
  (R * A * R).trace * (R * B * R).trace + 2 * (R * A * R * B * R).trace

/-- The frame and projector formulas agree for an orthonormal frame. -/
private theorem moment_eq_projector (V : Frame) (hV : Vᵀ * V = 1) (A B : M5) :
    moment (compress V A) (compress V B) = projectorMoment (V * Vᵀ) A B := by
  let R := V * Vᵀ
  have hR : R * R = R := by
    simp only [R, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V Vᵀ, hV]
    rw [Matrix.one_mul]
  have tr (X : M5) : (compress V X).trace = (X * R).trace := by
    simpa only [compress, R, Matrix.mul_assoc] using Matrix.trace_mul_comm Vᵀ (X * V)
  have sandwich (X : M5) : (R * X * R).trace = (X * R).trace := by
    rw [Matrix.trace_mul_cycle, hR, Matrix.trace_mul_comm R X]
  have mul_compress : compress V A * compress V B = compress V (A * R * B) := by
    simp only [compress, R, Matrix.mul_assoc]
  have tr_mul : (R * A * R * B * R).trace = (A * R * B * R).trace := by
    simpa only [Matrix.mul_assoc] using sandwich (A * R * B)
  change moment (compress V A) (compress V B) = projectorMoment R A B
  unfold moment projectorMoment
  rw [mul_compress, tr, tr, tr, sandwich, sandwich, tr_mul]

private def ambientCross (P H K R : M5) : ℝ :=
  2 * projectorMoment R (covariance P H) (anisotropy P K) +
    projectorMoment R (defectP P) (signedDefect H K)

/-- The difference between the two sides of the signed projector moment bound. -/
def signedMomentSlack (P H K R : M5) : ℝ :=
  projectorMoment R (defectP P) (defectW H K) -
    (projectorMoment R (covariance P H) (covariance P H) +
      projectorMoment R (anisotropy P K) (anisotropy P K)) - |ambientCross P H K R|

private def ambientDefect (P H K : M5) (s : ℝ) (y : Vec5) : ℝ :=
  let q₅ := fun A : M5 => y ⬝ᵥ (A *ᵥ y)
  q₅ (defectP P) * q₅ (defectW H K) -
    (q₅ (covariance P H) * q₅ (covariance P H) + q₅ (anisotropy P K) * q₅ (anisotropy P K)) -
    s * (2 * (q₅ (covariance P H) * q₅ (anisotropy P K)) +
      q₅ (defectP P) * q₅ (signedDefect H K))

/-- For either sign, the polynomial is the determinant of the scaled two-column
Gram defect. The columns are P y and (H + s K) y. -/
private theorem ambientDefect_eq_minor (P H K : M5)
    (hP : Pᵀ = P) (hH : Hᵀ = H) (hK : Kᵀ = -K) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (y : Vec5) :
    let p := P *ᵥ y
    let w := (H + s • K) *ᵥ y
    ambientDefect P H K s y =
      (y ⬝ᵥ y - p ⬝ᵥ p) * (y ⬝ᵥ y - w ⬝ᵥ w) - (p ⬝ᵥ w)^2 := by
  let p := P *ᵥ y
  let h := H *ᵥ y
  let k := K *ᵥ y
  have hp (A : M5) : y ⬝ᵥ ((P * A) *ᵥ y) = p ⬝ᵥ (A *ᵥ y) := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hP, dotProduct_comm (A *ᵥ y)]
  have hh (A : M5) : y ⬝ᵥ ((H * A) *ᵥ y) = h ⬝ᵥ (A *ᵥ y) := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hH, dotProduct_comm (A *ᵥ y)]
  have hk (A : M5) : y ⬝ᵥ ((K * A) *ᵥ y) = -(k ⬝ᵥ (A *ᵥ y)) := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hK, neg_mulVec, dotProduct_neg,
      dotProduct_comm (A *ᵥ y)]
  have hk' : y ⬝ᵥ ((Kᵀ * K) *ᵥ y) = k ⬝ᵥ k := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, transpose_transpose]
  change ambientDefect P H K s y =
    (y ⬝ᵥ y - p ⬝ᵥ p) * (y ⬝ᵥ y - ((H + s • K) *ᵥ y) ⬝ᵥ ((H + s • K) *ᵥ y)) -
      (p ⬝ᵥ ((H + s • K) *ᵥ y))^2
  simp only [ambientDefect, covariance, anisotropy, defectP, defectW, signedDefect,
    smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, sub_mulVec, dotProduct_add,
    dotProduct_sub, one_mulVec, hp, hh, hk, hk', show P *ᵥ y = p from rfl,
    show H *ᵥ y = h from rfl, show K *ᵥ y = k from rfl, add_dotProduct, smul_dotProduct,
    dotProduct_comm h p, dotProduct_comm k p, dotProduct_comm k h]
  rcases hs with rfl | rfl <;> ring

private theorem ambientDefect_nonneg (P H K : M5)
    (hP : Pᵀ = P) (hH : Hᵀ = H) (hK : Kᵀ = -K) (hc : TwoSliceCap P (H + K))
    (c : ℝ) (y : Vec5) : 0 ≤ ambientDefect P H K (selected c) y := by
  by_cases h : 0 ≤ c
  · rw [show selected c = 1 by simp [selected, h],
      ambientDefect_eq_minor P H K hP hH hK 1 (Or.inl rfl) y]
    simpa only [one_smul, sub_nonneg] using coefficient_minor P (H + K) hc y
  · rw [show selected c = -1 by simp [selected, h],
      ambientDefect_eq_minor P H K hP hH hK (-1) (Or.inr rfl) y]
    have hm := transpose_cap P (H + K) hP hc
    rw [transpose_add, hH, hK] at hm
    simpa only [neg_one_smul, sub_nonneg] using coefficient_minor P (H + -K) hm y

private theorem unit_frame_bound (P H K : M5)
    (hP : Pᵀ = P) (hH : Hᵀ = H) (hK : Kᵀ = -K) (hc : TwoSliceCap P (H + K))
    (V : Frame) (hV : Vᵀ * V = 1) (z : Vec) (hz : z ⬝ᵥ z = 1) :
    ambientDefect P H K (selected (ambientCross P H K (V * Vᵀ))) (V *ᵥ z) ≤
      5 * signedMomentSlack P H K (V * Vᵀ) / 12 := by
  obtain ⟨U, hUt, hUu, huz⟩ := unit_first_column z hz
  let W := V * U
  have hW : Wᵀ * W = 1 := by
    simp only [W, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V U, hV,
      Matrix.one_mul, hUt, hUu]
  have hR : W * Wᵀ = V * Vᵀ := by
    simp only [W, transpose_mul, hUt, Matrix.mul_assoc, ← Matrix.mul_assoc U U Vᵀ, hUu,
      Matrix.one_mul]
  have hwz : W *ᵥ axis = V *ᵥ z := by
    change (V * U) *ᵥ axis = _
    rw [← mulVec_mulVec, huz]
  let L := compress W (defectP P)
  let S := compress W (defectW H K)
  let T := compress W (signedDefect H K)
  let M := compress W (covariance P H)
  let N := compress W (anisotropy P K)
  have hS : Sᵀ = S := transpose_compress W _ (by
    simp only [defectW, transpose_sub, transpose_one, transpose_mul, hH, transpose_transpose])
  have hT : Tᵀ = T := transpose_compress W _ (by
    simp only [signedDefect, transpose_sub, transpose_mul, hH, hK, neg_mul, mul_neg]
    abel)
  have hM : Mᵀ = M := transpose_compress W _ (by
    simp [covariance, transpose_mul, hP, hH, add_comm])
  have hN : Nᵀ = N := transpose_compress W _ (by
    simp only [anisotropy, transpose_smul, transpose_sub, transpose_mul, hP, hK, neg_mul, mul_neg]
    congr 1
    abel)
  have hcross : cross L T M N = ambientCross P H K (V * Vᵀ) := by
    simp only [cross, ambientCross, L, T, M, N, moment_eq_projector W hW, hR]
  have hslack : slack L S T M N = signedMomentSlack P H K (V * Vᵀ) := by
    simp only [slack, signedMomentSlack, hcross, L, S, M, N, moment_eq_projector W hW, hR]
  have he (x : Vec) :
      defect L S T M N (selected (cross L T M N)) x =
        ambientDefect P H K (selected (ambientCross P H K (V * Vᵀ))) (W *ᵥ x) := by
    simp only [defect, ambientDefect, hcross, q, L, S, T, M, N, quad_compress]
  have hh := selected_axis_bound L S T M N hS hT hM hN
    (fun x _ => (he x).symm ▸ ambientDefect_nonneg P H K hP hH hK hc _ _)
  simpa only [he axis, hwz, hslack] using hh.2

private theorem dot_self_nonneg (z : Vec) : 0 ≤ z ⬝ᵥ z :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)

private theorem ambientDefect_smul (P H K : M5) (s r : ℝ) (y : Vec5) :
    ambientDefect P H K s (r • y) = r^4 * ambientDefect P H K s y := by
  simp only [ambientDefect, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The sign is chosen once from the projector. Every vector in the plane
is V *ᵥ z, and the norm factor is the square of its dot product with itself. -/
private theorem bound_quartic (P H K : Matrix (Fin 5) (Fin 5) ℝ)
    (hP : Pᵀ = P) (hH : Hᵀ = H) (hK : Kᵀ = -K)
    (hc : ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (P *ᵥ y)) ^ 2 + (x ⬝ᵥ ((H + K) *ᵥ y)) ^ 2 ≤
        (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (V : Matrix (Fin 5) (Fin 4) ℝ) (hV : Vᵀ * V = 1) (z : Vec) :
    let s := selected (ambientCross P H K (V * Vᵀ))
    0 ≤ ambientDefect P H K s (V *ᵥ z) ∧
      ambientDefect P H K s (V *ᵥ z) ≤
        5 * signedMomentSlack P H K (V * Vᵀ) * ((V *ᵥ z) ⬝ᵥ (V *ᵥ z))^2 / 12 := by
  intro s
  have hnorm : (V *ᵥ z) ⬝ᵥ (V *ᵥ z) = z ⬝ᵥ z := by
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hV, one_mulVec]
  rw [hnorm]
  refine ⟨ambientDefect_nonneg P H K hP hH hK hc _ _, ?_⟩
  by_cases hz : z = 0
  · simp [hz, ambientDefect]
  let r := Real.sqrt (z ⬝ᵥ z)
  have hr : 0 < r := Real.sqrt_pos.2
    (lt_of_le_of_ne (dot_self_nonneg z) (Ne.symm (fun h => hz (dotProduct_self_eq_zero.mp h))))
  have hr2 : r^2 = z ⬝ᵥ z := Real.sq_sqrt (dot_self_nonneg z)
  let x : Vec := r⁻¹ • z
  have hx : x ⬝ᵥ x = 1 := by
    simp only [x, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hr2]
    field_simp
  have hs : r • x = z := by simp [x, smul_smul, hr.ne']
  have hh := unit_frame_bound P H K hP hH hK hc V hV x hx
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ r ^ 4 by positivity)
  rw [← ambientDefect_smul, ← mulVec_smul, hs] at hh'
  change _ ≤ _
  rw [← hr2]
  convert hh' using 1
  ring

/-- The determinant of the two-column Gram defect at `y = V *ᵥ z`.
The sign is chosen from the projector `V * Vᵀ` and is independent of `z`. -/
def selectedGramDefect (P H K : Matrix (Fin 5) (Fin 5) ℝ)
    (V : Matrix (Fin 5) (Fin 4) ℝ) (z : Fin 4 → ℝ) : ℝ :=
  let s := selected (ambientCross P H K (V * Vᵀ))
  let y := V *ᵥ z
  let p := P *ᵥ y
  let w := (H + s • K) *ᵥ y
  (y ⬝ᵥ y - p ⬝ᵥ p) * (y ⬝ᵥ y - w ⬝ᵥ w) - (p ⬝ᵥ w) ^ 2

/-- The selected Gram defect is nonnegative and at most five twelfths of the
signed moment slack times the fourth power of the vector norm.
The cap is required only for `H + K`. The cap for `H - K` follows by transposition. -/
theorem pointwise_defect_quartic (P H K : Matrix (Fin 5) (Fin 5) ℝ)
    (hP : Pᵀ = P) (hH : Hᵀ = H) (hK : Kᵀ = -K)
    (hc : ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (P *ᵥ y)) ^ 2 + (x ⬝ᵥ ((H + K) *ᵥ y)) ^ 2 ≤
        (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (V : Matrix (Fin 5) (Fin 4) ℝ) (hV : Vᵀ * V = 1) (z : Fin 4 → ℝ) :
    let d := selectedGramDefect P H K V z
    0 ≤ d ∧ d ≤ 5 * signedMomentSlack P H K (V * Vᵀ) *
      ((V *ᵥ z) ⬝ᵥ (V *ᵥ z)) ^ 2 / 12 := by
  have hs : selected (ambientCross P H K (V * Vᵀ)) = 1 ∨
      selected (ambientCross P H K (V * Vᵀ)) = -1 := by
    unfold selected
    split <;> simp
  have h := bound_quartic P H K hP hH hK hc V hV z
  dsimp only at h
  rw [ambientDefect_eq_minor P H K hP hH hK _ hs] at h
  exact h

end

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSignedDefectQuartic
