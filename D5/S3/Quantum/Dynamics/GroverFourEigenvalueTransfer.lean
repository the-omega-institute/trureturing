/- GID: D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer
   mirror-E: none(waiver:noncomputational)
   anchors: []
   utility: none
   digest: The exact four-eigenvalue regular spectrum excludes vertex-type Grover transfer. -/

/-
proof_shape: result: content
escape_witness: in result, transfer forces the zero-eigenspace projector to have
diagonal 1/2, which gives the nonvacuous order-degree equation used with triangle parity.
admission_basis: open-problem-resolution (#38086, Tier 1, Question 6.4)
Direct frozen dependency: D5/S3/Quantum/Dynamics/CubicGroverTwiceOddPeriod.grover
Frozen module statement ID: sha256:6166087f810f8be5f36c41195897a4ed852f1bbf7b4e75206d0cc5bb04fea0e6
Grover declaration statement ID: sha256:cca365b5a9f5b64cec0e39c5d8ba3bffa4ebabf7c875c0d6695d435758ac32d3
The bounded arithmetic is internal to the universal proof. With utility none,
the typed four-slot registration for result remains unfinished under #38086.
-/

import D5.S3.Quantum.Dynamics.CubicGroverTwiceOddPeriod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vertex-type Grover transfer and the four-eigenvalue spectrum -/

set_option autoImplicit false

open Matrix Finset
open scoped BigOperators ComplexConjugate Matrix

noncomputable section

namespace D5.S3.Quantum.Dynamics.GroverFourEigenvalueTransfer

open CubicGroverTwiceOddPeriod (grover)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Terminus incidence normalized by the square root of the terminus degree. -/
private def terminus : Matrix V G.Dart ℂ :=
  fun x a => if x = a.snd then (Real.sqrt (G.degree a.snd : ℝ) : ℂ)⁻¹ else 0

/-- The vertex-type state at x in the arc space, with the terminus convention of §2.1. -/
def vertexTypeState (x : V) : G.Dart → ℂ :=
  (terminus G)ᴴ *ᵥ Pi.single x 1

universe u

/-- The existence assertion in Question 6.4, with the spectrum understood as a set. -/
def claim : Prop :=
  ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (_ : DecidableRel G.Adj) (k : ℕ),
    G.Connected ∧ G.IsRegularOfDegree k ∧
    spectrum ℝ (G.adjMatrix ℂ) = ({(k : ℝ), (k : ℝ) / 2, 0, -(k : ℝ) / 2} : Set ℝ) ∧
    ∃ (x y : V) (t : ℕ) (γ : ℂ),
      x ≠ y ∧ 0 < t ∧ ‖γ‖ = 1 ∧
      (grover G ^ t) *ᵥ vertexTypeState G x = γ • vertexTypeState G y

private def reversal : Matrix G.Dart G.Dart ℂ :=
  fun a b => if a = b.symm then 1 else 0

private lemma reversal_mul {ι : Type*} (M : Matrix G.Dart ι ℂ) (a : G.Dart) (j : ι) :
    (reversal G * M) a j = M a.symm j := by
  classical
  simp only [Matrix.mul_apply, reversal]
  rw [Finset.sum_eq_single a.symm]
  · simp
  · intro b _ hb
    have h : a ≠ b.symm := fun e => hb (by simpa using (congrArg SimpleGraph.Dart.symm e).symm)
    simp [h]
  · simp

private lemma mul_reversal {ι : Type*} (M : Matrix ι G.Dart ℂ) (i : ι) (b : G.Dart) :
    (M * reversal G) i b = M i b.symm := by
  classical
  simp [Matrix.mul_apply, reversal, mul_ite]

private lemma reversal_sq : reversal G * reversal G = 1 := by
  classical
  ext a b
  rw [reversal_mul]
  simp only [reversal, Matrix.one_apply]
  have h : a.symm = b.symm ↔ a = b := SimpleGraph.Dart.symm_involutive.injective.eq_iff
  simp [h]

private lemma incoming_card (v : V) :
    (univ.filter (fun a : G.Dart => a.snd = v)).card = G.degree v := by
  classical
  let reverse : G.Dart ≃ G.Dart :=
    { toFun := SimpleGraph.Dart.symm
      invFun := SimpleGraph.Dart.symm
      left_inv := SimpleGraph.Dart.symm_symm
      right_inv := SimpleGraph.Dart.symm_symm }
  have h := Fintype.sum_equiv reverse
    (fun a => if a.snd = v then (1 : ℕ) else 0)
    (fun a => if a.fst = v then (1 : ℕ) else 0)
    (fun _ => rfl)
  simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    G.dart_fst_fiber_card_eq_degree v, Nat.cast_id] using h

private lemma arc_identities {k : ℕ} (hk : 0 < k) (hr : G.IsRegularOfDegree k) :
    terminus G * (terminus G)ᴴ = 1 ∧
    terminus G * reversal G * (terminus G)ᴴ = (k : ℂ)⁻¹ • G.adjMatrix ℂ ∧
    grover G = reversal G * ((2 : ℂ) • ((terminus G)ᴴ * terminus G) - 1) := by
  classical
  let c : ℂ := (Real.sqrt (k : ℝ) : ℂ)⁻¹
  have hc : c * c = (k : ℂ)⁻¹ := by
    have hs : (Real.sqrt (k : ℝ) : ℂ) * (Real.sqrt (k : ℝ) : ℂ) = (k : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using
        congrArg Complex.ofReal (Real.mul_self_sqrt (show (0 : ℝ) ≤ k by positivity))
    dsimp [c]
    rw [← mul_inv, hs]
  have hcstar : star c = c := by simp [c]
  have hd (v : V) (a : G.Dart) : terminus G v a = if v = a.snd then c else 0 := by
    simp [terminus, hr.degree_eq, c]
  have hda (a : G.Dart) (v : V) : (terminus G)ᴴ a v = if v = a.snd then c else 0 := by
    rw [Matrix.conjTranspose_apply, hd]
    split <;> simp [hcstar]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  refine ⟨?_, ?_, ?_⟩
  · ext v w
    simp only [Matrix.mul_apply, Matrix.one_apply, hd, hda]
    by_cases hvw : v = w
    · subst w
      rw [ite_eq_left rfl]
      calc
        _ = ∑ a : G.Dart with a.snd = v, (k : ℂ)⁻¹ := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : a.snd = v
          · simp [h, hc]
          · simp [h, Ne.symm h]
        _ = _ := by
          rw [Finset.sum_const, incoming_card, hr.degree_eq, nsmul_eq_mul, mul_inv_cancel₀ hkC]
    · rw [ite_eq_right hvw]
      apply Finset.sum_eq_zero
      intro a _
      by_cases h : v = a.snd
      · have h' : w ≠ a.snd := fun e => hvw (h.trans e.symm)
        simp [h, h']
      · simp [h]
  · ext v w
    simp only [Matrix.mul_apply (M := terminus G * reversal G), mul_reversal, hd, hda,
      Matrix.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply]
    change (∑ a : G.Dart, (if v = a.fst then c else 0) *
      (if w = a.snd then c else 0)) = (k : ℂ)⁻¹ * (if G.Adj v w then 1 else 0)
    by_cases hvw : G.Adj v w
    · let a : G.Dart := ⟨(v,w), hvw⟩
      rw [Finset.sum_eq_single a]
      · simp [a, hvw, hc]
      · intro b _ hb
        by_cases h : v = b.fst
        · have h' : w ≠ b.snd := by
            intro e
            apply hb
            exact SimpleGraph.Dart.ext _ _ (Prod.ext h.symm e.symm)
          simp [h, h']
        · simp [h]
      · simp
    · rw [ite_eq_right hvw, mul_zero]
      apply Finset.sum_eq_zero
      intro b _
      by_cases h : v = b.fst
      · have h' : w ≠ b.snd := by
          intro e
          apply hvw
          rw [h, e]
          exact b.adj
        simp [h, h']
      · simp [h]
  · have hdtd (a b : G.Dart) :
        ((terminus G)ᴴ * terminus G) a b =
          if a.snd = b.snd then (k : ℂ)⁻¹ else 0 := by
      simp only [Matrix.mul_apply, hda, hd]
      rw [Finset.sum_eq_single a.snd]
      · simp [hc, mul_ite]
      · intro j _ hj
        simp [hj]
      · simp
    ext a b
    rw [reversal_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hdtd, Matrix.one_apply]
    change grover G a b =
      2 * (if a.fst = b.snd then (k : ℂ)⁻¹ else 0) - (if a.symm = b then 1 else 0)
    have hrev : a.symm = b ↔ a = b.symm := by
      constructor <;> intro h <;> simpa using congrArg SimpleGraph.Dart.symm h
    by_cases hab : b.snd = a.fst
    · have hab' : a.fst = b.snd := hab.symm
      simp only [grover, ite_eq_left hab, hr.degree_eq, hrev, ite_eq_left hab', div_eq_mul_inv]
    · have hnot : a ≠ b.symm := by
        intro h
        apply hab
        exact (congrArg (fun d : G.Dart => d.fst) h).symm
      simp only [grover, hrev, ite_eq_right hab, ite_eq_right (Ne.symm hab),
        ite_eq_right hnot, mul_zero, sub_zero]

/-- The scalar recurrence for the first-kind Chebyshev polynomials. -/
private def cheb {R : Type*} [Ring R] (z : R) : ℕ → R
  | 0 => 1
  | 1 => z
  | t + 2 => 2 * z * cheb z (t + 1) - cheb z t

private lemma cheb_eq_eval (z : ℂ) (t : ℕ) :
    cheb z t = (Polynomial.Chebyshev.T ℂ (t : ℤ)).eval z := by
  induction t using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more t h₀ h₁ =>
    rw [cheb, h₀, h₁]
    simp [Nat.cast_add, Polynomial.Chebyshev.T_add_two]

private lemma arc_compression {k : ℕ} (hk : 0 < k) (hr : G.IsRegularOfDegree k)
    (spectral : (V → ℂ) →ₐ[ℂ] Matrix V V ℂ) (eigenvalue : V → ℂ)
    (hP : (k : ℂ)⁻¹ • G.adjMatrix ℂ = spectral eigenvalue) (t : ℕ) :
    terminus G * grover G ^ t * (terminus G)ᴴ =
      spectral (fun i => (Polynomial.Chebyshev.T ℂ (t : ℤ)).eval (eigenvalue i)) := by
  classical
  let D := terminus G
  let R := reversal G
  let U := grover G
  let P := spectral eigenvalue
  obtain ⟨hDD, hDRD, hU⟩ := arc_identities G hk hr
  change D * Dᴴ = 1 at hDD
  change D * R * Dᴴ = (k : ℂ)⁻¹ • G.adjMatrix ℂ at hDRD
  rw [hP] at hDRD
  change U = R * ((2 : ℂ) • (Dᴴ * D) - 1) at hU
  have hRR : R * R = 1 := reversal_sq G
  have hd : U * Dᴴ = R * Dᴴ := by
    rw [hU, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_assoc Dᴴ D Dᴴ, hDD, Matrix.mul_one, Matrix.one_mul]
    rw [two_smul, add_sub_cancel_right]
  have hd₂ : U ^ 2 * Dᴴ = (2 : ℂ) • ((U * Dᴴ) * P) - Dᴴ := by
    calc
      _ = U * (R * Dᴴ) := by rw [pow_two, Matrix.mul_assoc, hd]
      _ = R * (((2 : ℂ) • (Dᴴ * D) - 1) * (R * Dᴴ)) := by
        rw [hU, Matrix.mul_assoc]
      _ = (2 : ℂ) • (R * ((Dᴴ * D) * (R * Dᴴ))) - R * (R * Dᴴ) := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul]
      _ = _ := by
        rw [← Matrix.mul_assoc R R Dᴴ, hRR, Matrix.one_mul,
          Matrix.mul_assoc Dᴴ D (R * Dᴴ), ← Matrix.mul_assoc D R Dᴴ, hDRD,
          ← Matrix.mul_assoc R Dᴴ P, ← hd]
  have hstep (m : ℕ) :
      D * U ^ (m + 2) * Dᴴ =
        (2 : ℂ) • ((D * U ^ (m + 1) * Dᴴ) * P) - D * U ^ m * Dᴴ := calc
    _ = (D * U ^ m) * (U ^ 2 * Dᴴ) := by rw [pow_add]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hd₂, Matrix.mul_sub, Matrix.mul_smul]
      simp only [pow_add, pow_one, Matrix.mul_assoc]
  change D * U ^ t * Dᴴ = _
  simp_rw [← cheb_eq_eval]
  induction t using Nat.twoStepInduction with
  | zero =>
    have hOne : (fun _ : V => (1 : ℂ)) = 1 := rfl
    simpa only [pow_zero, Matrix.mul_one, cheb, hOne, map_one] using hDD
  | one =>
    have h : D * U * Dᴴ = P := by rw [Matrix.mul_assoc, hd, ← Matrix.mul_assoc, hDRD]
    simpa [cheb] using h
  | more m h₀ h₁ =>
    rw [hstep, h₀, h₁, ← map_mul, ← map_smul, ← map_sub]
    congr 1
    funext i
    simp only [cheb, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring

private lemma cheb_period {z : ℂ} {p : ℕ}
    (h₀ : cheb z p = 1) (h₁ : cheb z (p + 1) = z) :
    Function.Periodic (cheb z) p := by
  intro t
  induction t using Nat.twoStepInduction with
  | zero => simpa [cheb] using h₀
  | one => simpa [cheb, Nat.add_comm] using h₁
  | more t ht ht' =>
    rw [show t + 2 + p = (t + p) + 2 by omega, cheb, cheb,
      show t + p + 1 = t + 1 + p by omega, ht, ht']

private lemma cheb_one (t : ℕ) : cheb (1 : ℂ) t = 1 := by
  induction t using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more t ht ht' => norm_num [cheb, ht, ht']

private lemma cheb_half_period : Function.Periodic (cheb (1 / 2 : ℂ)) 6 :=
  cheb_period (by norm_num [cheb]) (by norm_num [cheb])

private lemma cheb_zero_period : Function.Periodic (cheb (0 : ℂ)) 4 :=
  cheb_period (by norm_num [cheb]) (by norm_num [cheb])

private lemma cheb_negHalf_period : Function.Periodic (cheb (-1 / 2 : ℂ)) 3 :=
  cheb_period (by norm_num [cheb]) (by norm_num [cheb])

private lemma cheb_residue {t : ℕ}
    (hh : Complex.normSq (cheb (1 / 2 : ℂ) t) = 1)
    (hz : Complex.normSq (cheb (0 : ℂ) t) = 1) :
    t % 12 = 0 ∨ t % 12 = 6 := by
  rw [← cheb_half_period.map_mod_nat t] at hh
  rw [← cheb_zero_period.map_mod_nat t] at hz
  have h₆ : t % 6 = 0 ∨ t % 6 = 3 := by
    generalize h : t % 6 = r at hh ⊢
    have hr : r < 6 := h ▸ Nat.mod_lt t (by decide)
    interval_cases r
    all_goals first
      | decide
      | norm_num [cheb, Complex.normSq_apply, Complex.div_re, Complex.div_im,
          Complex.mul_re, Complex.mul_im] at hh
  have h₄ : t % 4 = 0 ∨ t % 4 = 2 := by
    generalize h : t % 4 = r at hz ⊢
    have hr : r < 4 := h ▸ Nat.mod_lt t (by decide)
    interval_cases r
    all_goals first
      | decide
      | norm_num [cheb, Complex.normSq_apply] at hz
  omega

private lemma cheb_sign {t : ℕ} {r : ℕ} (ht : t % 12 = r) (hr : r = 0 ∨ r = 6)
    {z : ℂ} (hz : z = 1 ∨ z = 1 / 2 ∨ z = 0 ∨ z = -1 / 2) :
    cheb z t = if r = 6 ∧ z = 0 then -1 else 1 := by
  have h₆ : t % 6 = r % 6 := by
    rw [← Nat.mod_mod_of_dvd t (by decide : 6 ∣ 12), ht]
  have h₄ : t % 4 = r % 4 := by
    rw [← Nat.mod_mod_of_dvd t (by decide : 4 ∣ 12), ht]
  have h₃ : t % 3 = r % 3 := by
    rw [← Nat.mod_mod_of_dvd t (by decide : 3 ∣ 12), ht]
  rcases hz with rfl | rfl | rfl | rfl
  · rw [cheb_one]
    norm_num
  · rw [← cheb_half_period.map_mod_nat t, h₆]
    rcases hr with rfl | rfl <;> norm_num [cheb]
  · rw [← cheb_zero_period.map_mod_nat t, h₄]
    rcases hr with rfl | rfl <;> norm_num [cheb]
  · rw [← cheb_negHalf_period.map_mod_nat t, h₃]
    rcases hr with rfl | rfl <;> norm_num [cheb]

omit [DecidableEq V] in
private lemma fixed_normalized_adjacency_constant {k : ℕ} (hk : (k : ℂ) ≠ 0)
    (hr : G.IsRegularOfDegree k) (hconn : G.Connected) (w : V → ℂ)
    (hw : ((k : ℂ)⁻¹ • G.adjMatrix ℂ) *ᵥ w = w) (i j : V) : w i = w j := by
  classical
  have h (v : V) : (G.adjMatrix ℂ *ᵥ w) v = (k : ℂ) * w v := by
    have he := congrFun hw v
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at he
    calc
      _ = (k : ℂ) * ((k : ℂ)⁻¹ * (G.adjMatrix ℂ *ᵥ w) v) := by
        rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
      _ = _ := by rw [he]
  have hre : G.lapMatrix ℝ *ᵥ (fun v => (w v).re) = 0 := by
    funext v
    rw [G.lapMatrix_mulVec_apply, hr.degree_eq]
    have hv := congrArg Complex.re (h v)
    simp only [G.adjMatrix_mulVec_apply, Complex.re_sum, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hv
    exact sub_eq_zero.mpr hv.symm
  have him : G.lapMatrix ℝ *ᵥ (fun v => (w v).im) = 0 := by
    funext v
    rw [G.lapMatrix_mulVec_apply, hr.degree_eq]
    have hv := congrArg Complex.im (h v)
    simp only [G.adjMatrix_mulVec_apply, Complex.im_sum, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero] at hv
    exact sub_eq_zero.mpr hv.symm
  apply Complex.ext
  · exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hre) i j (hconn i j)
  · exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp him) i j (hconn i j)

private lemma closed_three_walks (x : V) :
    ∃ q : ℕ, ((G.adjMatrix ℂ) ^ 3) x x = 2 * (q : ℂ) := by
  classical
  let H : SimpleGraph (G.neighborSet x) := G.induce (G.neighborSet x)
  refine ⟨H.edgeFinset.card, ?_⟩
  have hd (u : G.neighborSet x) :
      (H.degree u : ℂ) = ∑ v : G.neighborSet x, G.adjMatrix ℂ u.val v.val := by
    rw [H.degree_eq_sum_if_adj]
    all_goals
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : G.Adj u.val v.val <;> simp [H, h]
  have hsub (f : V → ℂ) :
      (∑ u : G.neighborSet x, f u.val) = ∑ u ∈ G.neighborFinset x, f u := by
    exact (Finset.sum_subtype (G.neighborFinset x)
      (fun u => by simp) f).symm
  calc
    _ = (G.adjMatrix ℂ * (G.adjMatrix ℂ * G.adjMatrix ℂ)) x x := by
      simp [pow_succ']
    _ = ∑ u ∈ G.neighborFinset x, ∑ v ∈ G.neighborFinset x, G.adjMatrix ℂ u v := by
      rw [G.adjMatrix_mul_apply]
      simp only [G.mul_adjMatrix_apply]
    _ = ∑ u : G.neighborSet x, (H.degree u : ℂ) := by
      simp_rw [hd, hsub (G.adjMatrix ℂ _)]
      exact (hsub (fun u => ∑ v ∈ G.neighborFinset x, G.adjMatrix ℂ u v)).symm
    _ = _ := by
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using
        congrArg (fun a : ℕ => (a : ℂ)) H.sum_degrees_eq_twice_card_edges

omit [DecidableEq V] in
private lemma projector_column_mass {E : Matrix V V ℂ}
    (hE : E.IsHermitian) (hEE : E * E = E) (j : V) :
    ∑ i, Complex.normSq (E i j) = (E j j).re := by
  have h := congrArg (fun M : Matrix V V ℂ => (M j j).re)
    (show Eᴴ * E = E by rw [hE.eq, hEE])
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re,
    ← Complex.normSq_eq_norm_sq] using h

omit [DecidableEq V] in
private lemma unit_value_of_projection (E : Matrix V V ℂ) (hE : E.IsHermitian)
    (hEE : E * E = E) (hne : E ≠ 0) (hdiag : ∀ i j, E i i = E j j)
    (x y : V) (c : ℂ) (hcol : ∀ i, c * E i x = E i y) :
    Complex.normSq c = 1 := by
  classical
  have hmass := projector_column_mass hE hEE x
  have hs : (E x x).re ≠ 0 := by
    intro hzero
    apply hne
    ext i j
    have hj := projector_column_mass hE hEE j
    rw [hdiag j x, hzero] at hj
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Complex.normSq_nonneg (E a j))).mp hj i (Finset.mem_univ i)
    simpa using Complex.normSq_eq_zero.mp hi
  have hpos : 0 < (E x x).re := by
    apply lt_of_le_of_ne _ hs.symm
    rw [← hmass]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (E i x)
  have h := congrArg (fun f : V → ℂ => ∑ i, Complex.normSq (f i)) (funext hcol)
  simp only [Complex.normSq_mul, ← Finset.mul_sum, hmass,
    projector_column_mass hE hEE y, hdiag y x] at h
  exact mul_right_cancel₀ hpos.ne' (h.trans (one_mul _).symm)

private lemma arithmetic_obstruction {n k q : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hdeg : (n : ℝ) * (8 - k) = 6 * k)
    (htri : 8 * (n : ℝ) * q = 3 * (k : ℝ) ^ 3) :
    k = 4 ∧ n = 6 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hbR : (k : ℝ) < 8 := by
    by_contra! hb
    have h := mul_nonpos_of_nonneg_of_nonpos hnR.le (sub_nonpos.mpr hb)
    linarith
  have hb : k < 8 := by exact_mod_cast hbR
  have hmul : (k : ℝ) * (16 * q - (k : ℝ) ^ 2 * (8 - k)) = 0 := by
    linear_combination ((8 - (k : ℝ)) / 3) * htri - ((8 * (q : ℝ)) / 3) * hdeg
  have hdivR : 16 * (q : ℝ) = (k : ℝ) ^ 2 * (8 - k) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hkR.ne')
  have hdiv : 16 * q = k ^ 2 * (8 - k) := by
    exact_mod_cast (show 16 * (q : ℝ) = (k : ℝ) ^ 2 * ((8 - k : ℕ) : ℝ) by
      rw [Nat.cast_sub hb.le, Nat.cast_ofNat]
      exact hdivR)
  have hmod := congrArg (fun a : ℕ => a % 16) hdiv
  change (16 * q) % 16 = (k ^ 2 * (8 - k)) % 16 at hmod
  have hz : (16 * q) % 16 = 0 := by simp
  rw [hz] at hmod
  have hk4 : k = 4 := by
    interval_cases k
    all_goals first
      | decide
      | norm_num at hmod
  refine ⟨hk4, ?_⟩
  subst k
  norm_num at hdeg
  exact_mod_cast (show (n : ℝ) = 6 by linarith)

/-- Negative answer to Question 6.4 for the source's arc-space transfer. -/
theorem result : ¬ claim.{u} := by
  rintro ⟨V, instF, instEq, G, instAdj, k, hconn, hr, hspec, x, y, t, γ, hxy,
    _ht, _hγnorm, htransfer⟩
  classical
  let : Nontrivial V := ⟨⟨x, y, hxy⟩⟩
  have hk : 0 < k := by
    rw [← hr.degree_eq x, G.degree_pos_iff_exists_adj]
    exact hconn.preconnected.exists_adj_of_nontrivial x
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨x⟩
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  let A := G.adjMatrix ℂ
  let P : Matrix V V ℂ := (k : ℂ)⁻¹ • A
  let J : Matrix V V ℂ := fun _ _ => (n : ℂ)⁻¹
  have hJentry (i j : V) : J i j = (n : ℂ)⁻¹ := rfl
  let hA : A.IsHermitian := G.isHermitian_adjMatrix ℂ
  let S := Unitary.conjStarAlgAut ℂ (Matrix V V ℂ) hA.eigenvectorUnitary
  let F : (V → ℂ) →ₐ[ℂ] Matrix V V ℂ := S.toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom ℂ)
  let eigenvalue (i : V) : ℂ := (hA.eigenvalues i : ℂ) / (k : ℂ)
  have hF (f : V → ℂ) : F f = S (diagonal f) := rfl
  have hFi : Function.Injective F := by
    intro f g h
    rw [hF, hF] at h
    exact Matrix.diagonal_injective (S.injective h)
  have hP : P = F eigenvalue := by
    have hA_diag : A = F (fun i => (hA.eigenvalues i : ℂ)) := hA.spectral_theorem
    calc
      P = (k : ℂ)⁻¹ • F (fun i => (hA.eigenvalues i : ℂ)) := congrArg ((k : ℂ)⁻¹ • ·) hA_diag
      _ = F eigenvalue := by
        rw [← map_smul]
        congr 1
        funext i
        simp [eigenvalue, div_eq_mul_inv, smul_eq_mul, mul_comm]
  change spectrum ℝ A = _ at hspec
  rw [hA.spectrum_real_eq_range_eigenvalues] at hspec
  have heigenvalue (i : V) : eigenvalue i = 1 ∨ eigenvalue i = 1 / 2 ∨ eigenvalue i = 0 ∨ eigenvalue i = -1 / 2 := by
    have hi : hA.eigenvalues i ∈ ({(k : ℝ), (k : ℝ) / 2, 0, -(k : ℝ) / 2} : Set ℝ) := by
      rw [← hspec]
      exact Set.mem_range_self i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with hi | hi | hi | hi
    · left
      simp [eigenvalue, hi, hkC]
    · right; left
      simp [eigenvalue, hi, Complex.ofReal_div] <;> field_simp [hkC] <;> ring
    · right; right; left
      simp [eigenvalue, hi]
    · right; right; right
      simp [eigenvalue, hi, Complex.ofReal_div] <;> field_simp [hkC] <;> ring
  have hocc (a : ℂ) (ha : a = 1 ∨ a = 1 / 2 ∨ a = 0 ∨ a = -1 / 2) :
      ∃ i, eigenvalue i = a := by
    have find (b : ℝ) (hb : b ∈ ({(k : ℝ), (k : ℝ)/2, 0, -(k : ℝ)/2} : Set ℝ)) :
        ∃ i, hA.eigenvalues i = b := by
      have hm : b ∈ Set.range hA.eigenvalues := by rw [hspec]; exact hb
      exact hm
    rcases ha with rfl | rfl | rfl | rfl
    · obtain ⟨i, hi⟩ := find (k : ℝ) (by simp)
      exact ⟨i, by simp [eigenvalue, hi, hkC]⟩
    · obtain ⟨i, hi⟩ := find ((k : ℝ) / 2) (by simp)
      exact ⟨i, by
        simp [eigenvalue, hi, Complex.ofReal_div] <;> field_simp [hkC] <;> ring⟩
    · obtain ⟨i, hi⟩ := find 0 (by simp)
      exact ⟨i, by simp [eigenvalue, hi]⟩
    · obtain ⟨i, hi⟩ := find (-(k : ℝ) / 2) (by simp)
      exact ⟨i, by
        simp [eigenvalue, hi, Complex.ofReal_div] <;> field_simp [hkC] <;> ring⟩
  let mask (a : ℂ) (i : V) : ℂ := if eigenvalue i = a then 1 else 0
  let E (a : ℂ) := F (mask a)
  have hE_idem (a : ℂ) : E a * E a = E a := by
    change F (mask a) * F (mask a) = _
    rw [← map_mul]
    congr 1
    funext i
    by_cases hi : eigenvalue i = a <;> simp [mask, hi]
  have hE_herm (a : ℂ) : (E a).IsHermitian := by
    change (F (mask a))ᴴ = F (mask a)
    rw [hF, ← Matrix.star_eq_conjTranspose, ← map_star]
    congr 1
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : eigenvalue i = a <;> simp [mask, hi]
    · simp [h, Ne.symm h]
  have hE_ne (a : ℂ) (ha : a = 1 ∨ a = 1 / 2 ∨ a = 0 ∨ a = -1 / 2) :
      E a ≠ 0 := by
    obtain ⟨i, hi⟩ := hocc a ha
    intro he
    have h := congrFun (hFi (he.trans (map_zero F).symm)) i
    simp [mask, hi] at h
  have hPE : P * E 1 = E 1 := by
    rw [hP]
    change F eigenvalue * F (mask 1) = F (mask 1)
    rw [← map_mul]
    congr 1
    funext i
    by_cases hi : eigenvalue i = 1 <;> simp [mask, hi]
  have hcols (i j l : V) : E 1 i l = E 1 j l := by
    apply fixed_normalized_adjacency_constant G hkC hr hconn (fun v => E 1 v l)
    funext v
    exact congrArg (fun M : Matrix V V ℂ => M v l) hPE
  have hJE : J * E 1 = E 1 := by
    ext i j
    simp only [Matrix.mul_apply]
    change (∑ z : V, (n : ℂ)⁻¹ * E 1 z j) = E 1 i j
    simp_rw [fun z => hcols z i j]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (n : ℂ) * ((n : ℂ)⁻¹ * E 1 i j) = E 1 i j
    rw [← mul_assoc, mul_inv_cancel₀ hnC, one_mul]
  have hJP : J * P = J := by
    ext i j
    change (J * ((k : ℂ)⁻¹ • G.adjMatrix ℂ)) i j = (n : ℂ)⁻¹
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, G.mul_adjMatrix_apply]
    change (k : ℂ)⁻¹ * (∑ _z ∈ G.neighborFinset j, (n : ℂ)⁻¹) = (n : ℂ)⁻¹
    simp [G.card_neighborFinset_eq_degree, hr.degree_eq, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hkC]
  have hcube : P ^ 3 - (1 / 4 : ℂ) • P = (3 / 4 : ℂ) • E 1 := by
    rw [hP]
    change (F eigenvalue) ^ 3 - (1 / 4 : ℂ) • F eigenvalue = (3 / 4 : ℂ) • F (mask 1)
    rw [← map_pow, ← map_smul, ← map_sub, ← map_smul]
    congr 1
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mask]
    rcases heigenvalue i with hi | hi | hi | hi <;> norm_num [hi]
  have hE1 : E 1 = J := by
    have hJpow (m : ℕ) : J * P ^ m = J := by
      induction m with
      | zero => simp
      | succ m hm => rw [pow_succ, ← mul_assoc, hm, hJP]
    have h := congrArg (fun M => J * M) hcube
    simp only [mul_sub, Matrix.mul_smul, hJE, hJpow, hJP] at h
    have hh : (3 / 4 : ℂ) • J = (3 / 4 : ℂ) • E 1 := by
      calc
        _ = ((1 : ℂ) - 1 / 4) • J := by congr 1 <;> norm_num
        _ = J - (1 / 4 : ℂ) • J := by rw [sub_smul, one_smul]
        _ = _ := h
    have hh' := congrArg ((3 / 4 : ℂ)⁻¹ • ·) hh
    simpa [smul_smul] using hh'.symm
  have hE0 : E 0 = 1 - (4 : ℂ) • P ^ 2 + (3 : ℂ) • J := by
    rw [← hE1, hP]
    change F (mask 0) = 1 - (4 : ℂ) • (F eigenvalue) ^ 2 + (3 : ℂ) • F (mask 1)
    rw [← map_pow, ← map_smul, ← map_smul, ← map_one F, ← map_sub, ← map_add]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, Pi.one_apply,
      smul_eq_mul, mask]
    rcases heigenvalue i with hi | hi | hi | hi <;> norm_num [hi]
  have hEplus : E (1 / 2) = (2 : ℂ) • P ^ 2 + P - (3 : ℂ) • J := by
    rw [← hE1, hP]
    change F (mask (1 / 2)) = (2 : ℂ) • (F eigenvalue) ^ 2 + F eigenvalue - (3 : ℂ) • F (mask 1)
    rw [← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_sub]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mask]
    rcases heigenvalue i with hi | hi | hi | hi <;> norm_num [hi]
  have hEminus : E (-1 / 2) = (2 : ℂ) • P ^ 2 - P - J := by
    rw [← hE1, hP]
    change F (mask (-1 / 2)) = (2 : ℂ) • (F eigenvalue) ^ 2 - F eigenvalue - F (mask 1)
    rw [← map_pow, ← map_smul, ← map_sub, ← map_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mask]
    rcases heigenvalue i with hi | hi | hi | hi <;> norm_num [hi]
  have hdP (i : V) : P i i = 0 := by simp [P, A]
  have hdP₂ (i : V) : (P ^ 2) i i = (k : ℂ)⁻¹ := by
    simp only [P, pow_two, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    change (k : ℂ)⁻¹ * ((k : ℂ)⁻¹ * (G.adjMatrix ℂ * G.adjMatrix ℂ) i i) = _
    rw [G.adjMatrix_mul_self_apply_self, hr.degree_eq, inv_mul_cancel₀ hkC, mul_one]
  have hdiag (a : ℂ) (ha : a = 1 ∨ a = 1 / 2 ∨ a = 0 ∨ a = -1 / 2) (i j : V) :
      E a i i = E a j j := by
    rcases ha with rfl | rfl | rfl | rfl
    · rw [hE1]
    · rw [hEplus]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hdP, hdP₂, hJentry]
    · rw [hE0]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, hdP₂, hJentry]
    · rw [hEminus]
      simp only [Matrix.sub_apply, Matrix.smul_apply, hdP, hdP₂, hJentry]
  let D := terminus G
  let T : Matrix V V ℂ := F (fun i => cheb (eigenvalue i) t)
  have hT : D * grover G ^ t * Dᴴ = T := by
    simpa only [T, ← cheb_eq_eval] using arc_compression G hk hr F eigenvalue hP t
  have hcompressed : T *ᵥ Pi.single x 1 = γ • Pi.single y 1 := by
    have hDD : D * Dᴴ = 1 := (arc_identities G hk hr).1
    calc
      _ = D *ᵥ (grover G ^ t *ᵥ vertexTypeState G x) := by
        rw [← hT]
        change (D * grover G ^ t * Dᴴ) *ᵥ Pi.single x 1 =
          D *ᵥ (grover G ^ t *ᵥ (Dᴴ *ᵥ Pi.single x 1))
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = D *ᵥ (γ • vertexTypeState G y) := congrArg (fun w => D *ᵥ w) htransfer
      _ = _ := by
        change D *ᵥ (γ • (Dᴴ *ᵥ Pi.single y 1)) = _
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hDD, Matrix.one_mulVec]
  have hET (a : ℂ) : E a * T = cheb a t • E a := by
    change F (mask a) * F (fun i => cheb (eigenvalue i) t) = cheb a t • F (mask a)
    rw [← map_mul, ← map_smul]
    congr 1
    funext i
    by_cases h : eigenvalue i = a <;> simp [mask, h, smul_eq_mul]
  have hpstCol (a : ℂ) (i : V) : cheb a t * E a i x = γ * E a i y := by
    have h := congrArg (fun w => E a *ᵥ w) hcompressed
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hET, Matrix.smul_mulVec] at h
    simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply,
      Pi.smul_apply, smul_eq_mul] using congrFun h i
  have hγ : γ = 1 := by
    have hh : (1 : ℂ) * (n : ℂ)⁻¹ = γ * (n : ℂ)⁻¹ := by
      simpa only [cheb_one, hE1, J] using hpstCol 1 x
    exact (mul_right_cancel₀ (inv_ne_zero hnC) hh).symm
  have hunit (a : ℂ) (ha : a = 1 ∨ a = 1 / 2 ∨ a = 0 ∨ a = -1 / 2) :
      Complex.normSq (cheb a t) = 1 := by
    apply unit_value_of_projection (E a) (hE_herm a) (hE_idem a) (hE_ne a ha)
      (hdiag a ha) x y
    intro i
    simpa [hγ] using hpstCol a i
  have hsign (r : ℕ) (ht : t % 12 = r) (hr' : r = 0 ∨ r = 6) :
      T = if r = 6 then 1 - (2 : ℂ) • E 0 else 1 := by
    rcases hr' with rfl | rfl
    · have hf : (fun i => cheb (eigenvalue i) t) = 1 := by
        funext i
        simpa using cheb_sign ht (Or.inl rfl) (heigenvalue i)
      simp [T, hf]
    · change F (fun i => cheb (eigenvalue i) t) = if (6 : ℕ) = 6 then 1 - (2 : ℂ) • F (mask 0) else 1
      rw [ite_eq_left rfl, ← map_one F, ← map_smul, ← map_sub]
      congr 1
      funext i
      rw [cheb_sign ht (Or.inr rfl) (heigenvalue i)]
      by_cases hi : eigenvalue i = 0 <;> norm_num [mask, hi]
  have hdiagX : E 0 x x = 1 / 2 := by
    have h := congrFun hcompressed x
    rcases cheb_residue (hunit (1 / 2) (Or.inr (Or.inl rfl)))
      (hunit 0 (Or.inr (Or.inr (Or.inl rfl)))) with h₀ | h₆
    · rw [hsign 0 h₀ (Or.inl rfl)] at h
      simp [hxy] at h
    · rw [hsign 6 h₆ (Or.inr rfl)] at h
      have hdiag : 1 - 2 * E 0 x x = 0 := by
        simpa [Matrix.mulVec_single_one, Matrix.col, Matrix.smul_apply, smul_eq_mul, hxy] using h
      linear_combination (-1 / 2 : ℂ) * hdiag
  have hdegC : (n : ℂ) * (8 - k) = 6 * k := by
    rw [hE0] at hdiagX
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, hdP₂, hJentry] at hdiagX
    linear_combination (-2 * (n : ℂ) * k) * hdiagX -
      (8 * (n : ℂ)) * (mul_inv_cancel₀ hkC) + (6 * (k : ℂ)) * (mul_inv_cancel₀ hnC)
  obtain ⟨q, hq⟩ := closed_three_walks G x
  have hAeq : A = (k : ℂ) • P := by
    simp [P, smul_smul, mul_inv_cancel₀ hkC]
  have hA3 : A ^ 3 = (k : ℂ) ^ 3 • P ^ 3 := by
    rw [hAeq, smul_pow]
  have htriC : 8 * (n : ℂ) * q = 3 * (k : ℂ) ^ 3 := by
    have h := congrArg (fun M : Matrix V V ℂ => M x x) hcube
    rw [hE1] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hdP, mul_zero,
      sub_zero, hJentry] at h
    change (A ^ 3) x x = 2 * (q : ℂ) at hq
    rw [hA3, Matrix.smul_apply, smul_eq_mul, h] at hq
    linear_combination (-4 * (n : ℂ)) * hq +
      (3 * (k : ℂ) ^ 3) * (mul_inv_cancel₀ hnC)
  have hdeg : (n : ℝ) * (8 - k) = 6 * k := by
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using hdegC)
  have htri : 8 * (n : ℝ) * q = 3 * (k : ℝ) ^ 3 := by
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using htriC)
  obtain ⟨hk4, hn6⟩ := arithmetic_obstruction hn hk hdeg htri
  apply hE_ne (1 / 2) (Or.inr (Or.inl rfl))
  ext i j
  have hd : (E (1 / 2)) j j = 0 := by
    rw [hEplus]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hdP₂, hdP, hJentry]
    norm_num [hk4, hn6]
  have hm := projector_column_mass (hE_herm (1 / 2)) (hE_idem (1 / 2)) j
  rw [hd, Complex.zero_re] at hm
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Complex.normSq_nonneg (E (1 / 2) a j))).mp hm i (Finset.mem_univ i)
  simpa using Complex.normSq_eq_zero.mp hz

end D5.S3.Quantum.Dynamics.GroverFourEigenvalueTransfer
